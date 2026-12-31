(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The sponge on the words of the C: the byte XORed into a lane, the byte read from a lane, and every state
   of a sponge kept below 2^64 in each lane. *)

Require Import VST.floyd.proofauto.
From P521SchnorrC Require Import SpecificationShake SpongeBytes Program KeccakValues KeccakSteps.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.

(* The byte XORed at a place, read as a lane of the state written again. *)
Lemma xor_byte_upd (lanes : list Z) (position : nat) (byte : Z) :
  Zlength lanes = 25 -> (position < 200)%nat ->
  xor_byte lanes position byte =
  upd_Znth (Z.of_nat (position / 8)) lanes
    (Z.lxor (Znth (Z.of_nat (position / 8)) lanes)
       (Z.shiftl (byte mod lane_modulus) (8 * Z.of_nat (position mod 8)) mod lane_modulus)).
Proof.
  intros has_length is_position. apply Znth_eq_ext.
  - unfold xor_byte. rewrite Zlength_map, Zlength_correct, length_seq, upd_Znth_Zlength; [lia |].
    pose proof (Nat.Div0.div_lt_upper_bound position 8 25). lia.
  - intros place is_place. unfold xor_byte in is_place.
    rewrite Zlength_map, Zlength_correct, length_seq in is_place. simpl Z.of_nat in is_place.
    unfold xor_byte. rewrite Znth_nth_lane by lia. rewrite nth_map_seq by lia.
    destruct (Z.eq_dec place (Z.of_nat (position / 8))) as [is_lane | is_other].
    + subst place. rewrite upd_Znth_same by (pose proof (Nat.Div0.div_lt_upper_bound position 8 25); lia).
      rewrite Nat2Z.id, Nat.eqb_refl, Znth_nth_lane by lia. rewrite Nat2Z.id. reflexivity.
    + rewrite upd_Znth_diff by (try pose proof (Nat.Div0.div_lt_upper_bound position 8 25); lia).
      replace (Nat.eqb (Z.to_nat place) (position / 8)) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite Znth_nth_lane by lia. reflexivity.
Qed.

Lemma xor_byte_fits (lanes : list Z) (position : nat) (byte : Z) :
  lanes_fit lanes -> lanes_fit (xor_byte lanes position byte).
Proof.
  intros [has_length all_fit]. split.
  - unfold xor_byte. now rewrite Zlength_map, Zlength_correct, length_seq.
  - unfold xor_byte. apply Forall_map, Forall_forall. intros place is_place. apply in_seq in is_place.
    unfold Basics.compose.
    assert (lane_fits : fits_lane (nth place lanes 0)).
    { apply Forall_nth; [exact all_fit | rewrite Zlength_correct in has_length; lia]. }
    destruct (Nat.eqb place (position / 8)); [| exact lane_fits].
    apply fits_lxor; [exact lane_fits |]. apply fits_lane_mod, Z.mod_mod. unfold lane_modulus. lia.
Qed.

Lemma xor_bytes_from_fits (lanes : list Z) (position : nat) (bytes : list Z) :
  lanes_fit lanes -> lanes_fit (xor_bytes_from lanes position bytes).
Proof.
  revert lanes position. induction bytes as [| byte rest are_kept]; intros lanes position are_lanes; simpl.
  - exact are_lanes.
  - apply are_kept, xor_byte_fits. exact are_lanes.
Qed.

Lemma xor_block_fits (lanes block : list Z) : lanes_fit lanes -> lanes_fit (xor_block lanes block).
Proof.
  unfold xor_block. generalize (seq 0 shake_rate_bytes). intros positions. revert lanes.
  induction positions as [| position rest are_kept]; intros lanes are_lanes; simpl.
  - exact are_lanes.
  - apply are_kept, xor_byte_fits. exact are_lanes.
Qed.

Lemma absorb_blocks_fits (lanes padded : list Z) : lanes_fit lanes -> lanes_fit (absorb_blocks lanes padded).
Proof.
  unfold absorb_blocks. generalize (pieces shake_rate_bytes padded (length padded / shake_rate_bytes)).
  intros blocks. revert lanes. induction blocks as [| block rest are_kept]; intros lanes are_lanes; simpl.
  - exact are_lanes.
  - apply are_kept, keccak_f_fits, xor_block_fits. exact are_lanes.
Qed.

Lemma zero_state_fits : lanes_fit zero_state.
Proof.
  split; [reflexivity |]. apply Forall_forall. intros lane is_lane. apply repeat_spec in is_lane. subst lane.
  unfold fits_lane, lane_modulus. lia.
Qed.

(* Every sponge keeps its lanes below 2^64, whatever it absorbed. *)
Lemma absorbed_state_fits (message : list Z) : lanes_fit (absorbed_state message).
Proof. unfold absorbed_state. apply xor_bytes_from_fits, absorb_blocks_fits, zero_state_fits. Qed.

Lemma shiftr_fits (lane shift : Z) : fits_lane lane -> 0 <= shift -> fits_lane (Z.shiftr lane shift).
Proof.
  unfold fits_lane. intros is_lane is_shift. rewrite Z.shiftr_div_pow2 by exact is_shift. split.
  - apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia].
  - apply Z.le_lt_trans with lane; [| lia]. apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia |].
    rewrite <- (Z.mul_1_l lane) at 1. apply Z.mul_le_mono_nonneg_r; [lia |].
    rewrite <- (Z.pow_0_r 2). apply Z.pow_le_mono_r; lia.
Qed.

(* Byte `position` of the state, read on its lane. *)
Lemma state_byte_Znth (lanes : list Z) (position : Z) :
  0 <= position < 200 ->
  state_byte lanes (Z.to_nat position) = Z.shiftr (Znth (position / 8) lanes) (8 * (position mod 8)) mod 2 ^ 8.
Proof.
  intros is_position. unfold state_byte.
  rewrite Nat2Z.inj_mod, Z2Nat.id by lia. change (Z.of_nat 8) with 8.
  rewrite Znth_nth_lane by (apply Z.div_pos; lia). rewrite Z2Nat.inj_div by lia. reflexivity.
Qed.

(* A number below 2^8 is its own zero extension. *)
Lemma zero_ext_byte (value : Z) : 0 <= value < 2 ^ 8 -> Int.zero_ext 8 (Int.repr value) = Int.repr value.
Proof.
  intros is_byte. rewrite Int.zero_ext_and by lia. change (two_p 8 - 1) with (Z.ones 8).
  rewrite and_repr, Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.
