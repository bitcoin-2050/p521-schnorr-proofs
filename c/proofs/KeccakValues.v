(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Keccak-f[1600] on the words of the C: the operations of CompCert on 64 bits read as those of the
   specification, the lanes of each step read one by one, and every lane kept below 2^64. *)

Require Import VST.floyd.proofauto.
From P521SchnorrC Require Import SpecificationShake SpongeBytes Program.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.

Definition fits_lane (lane : Z) : Prop := 0 <= lane < lane_modulus.

(* 25 lanes of 64 bits. *)
Definition lanes_fit (lanes : list Z) : Prop := Zlength lanes = 25 /\ Forall fits_lane lanes.

Lemma lane_modulus_is_modulus : lane_modulus = Int64.modulus.
Proof. reflexivity. Qed.

(* ---- The rests modulo 2^64 ---- *)

Lemma fits_lane_mod (lane : Z) : fits_lane lane <-> lane mod lane_modulus = lane.
Proof.
  unfold fits_lane. split.
  - intros is_lane. now apply Z.mod_small.
  - intros is_rest. rewrite <- is_rest. apply Z.mod_pos_bound. reflexivity.
Qed.

Lemma land_mod_lane (first second : Z) :
  Z.land first second mod lane_modulus = Z.land (first mod lane_modulus) (second mod lane_modulus).
Proof.
  unfold lane_modulus. apply Z.bits_inj'. intros bit is_bit.
  rewrite Z.land_spec, !Z.testbit_mod_pow2, Z.land_spec by lia.
  now destruct (bit <? 64).
Qed.

Lemma lor_mod_lane (first second : Z) :
  Z.lor first second mod lane_modulus = Z.lor (first mod lane_modulus) (second mod lane_modulus).
Proof.
  unfold lane_modulus. apply Z.bits_inj'. intros bit is_bit.
  rewrite Z.lor_spec, !Z.testbit_mod_pow2, Z.lor_spec by lia.
  now destruct (bit <? 64).
Qed.

Lemma shiftl_mod_lane (lane shift : Z) :
  0 <= shift -> Z.shiftl (lane mod lane_modulus) shift mod lane_modulus = Z.shiftl lane shift mod lane_modulus.
Proof.
  intros is_shift. unfold lane_modulus. apply Z.bits_inj'. intros bit is_bit.
  rewrite !Z.testbit_mod_pow2, !Z.shiftl_spec by lia.
  destruct (bit <? 64) eqn:is_low; [| reflexivity]. apply Z.ltb_lt in is_low. simpl.
  destruct (Z.lt_ge_cases (bit - shift) 0) as [is_below | is_above].
  - now rewrite !Z.testbit_neg_r by exact is_below.
  - rewrite Z.testbit_mod_pow2 by lia. replace (bit - shift <? 64) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
Qed.

Lemma repr64_mod (value : Z) : Int64.repr (value mod lane_modulus) = Int64.repr value.
Proof.
  rewrite <- (Int64.repr_unsigned (Int64.repr value)), Int64.unsigned_repr_eq. reflexivity.
Qed.

(* ---- The operations of CompCert on 64 bits ---- *)

Lemma xor64_repr (first second : Z) :
  Int64.xor (Int64.repr first) (Int64.repr second) = Int64.repr (Z.lxor first second).
Proof.
  unfold Int64.xor. rewrite !Int64.unsigned_repr_eq, <- lane_modulus_is_modulus, <- lxor_mod_lane.
  apply repr64_mod.
Qed.

Lemma and64_lanes (first second : Z) :
  Int64.and (Int64.repr first) (Int64.repr second) = Int64.repr (Z.land first second).
Proof.
  unfold Int64.and. rewrite !Int64.unsigned_repr_eq, <- lane_modulus_is_modulus, <- land_mod_lane.
  apply repr64_mod.
Qed.

Lemma or64_lanes (first second : Z) :
  Int64.or (Int64.repr first) (Int64.repr second) = Int64.repr (Z.lor first second).
Proof.
  unfold Int64.or. rewrite !Int64.unsigned_repr_eq, <- lane_modulus_is_modulus, <- lor_mod_lane.
  apply repr64_mod.
Qed.

Lemma not64_repr (lane : Z) : Int64.not (Int64.repr lane) = Int64.repr (lane_not lane).
Proof.
  unfold Int64.not, lane_not. change Int64.mone with (Int64.repr (-1)). rewrite xor64_repr.
  rewrite <- repr64_mod, lxor_mod_lane. symmetry. rewrite <- repr64_mod, lxor_mod_lane. reflexivity.
Qed.

Lemma shl64_lanes (lane shift : Z) :
  0 <= shift < 64 -> Int64.shl (Int64.repr lane) (Int64.repr shift) = Int64.repr (Z.shiftl lane shift).
Proof.
  intros is_shift. unfold Int64.shl.
  rewrite (Int64.unsigned_repr shift) by rep_lia.
  rewrite Int64.unsigned_repr_eq, <- lane_modulus_is_modulus.
  rewrite <- repr64_mod, shiftl_mod_lane by lia. apply repr64_mod.
Qed.

Lemma shru64_lanes (lane shift : Z) :
  fits_lane lane -> 0 <= shift < 64 -> Int64.shru (Int64.repr lane) (Int64.repr shift) = Int64.repr (Z.shiftr lane shift).
Proof.
  intros is_lane is_shift. unfold Int64.shru, fits_lane, lane_modulus in *.
  rewrite (Int64.unsigned_repr shift), (Int64.unsigned_repr lane) by rep_lia. reflexivity.
Qed.

(* ---- Lanes stay below 2^64 ---- *)

Lemma fits_lxor (first second : Z) : fits_lane first -> fits_lane second -> fits_lane (Z.lxor first second).
Proof.
  rewrite !fits_lane_mod. intros is_first is_second. now rewrite lxor_mod_lane, is_first, is_second.
Qed.

Lemma fits_land (first second : Z) : fits_lane first -> fits_lane second -> fits_lane (Z.land first second).
Proof.
  rewrite !fits_lane_mod. intros is_first is_second. now rewrite land_mod_lane, is_first, is_second.
Qed.

Lemma fits_lane_not (lane : Z) : fits_lane lane -> fits_lane (lane_not lane).
Proof. intros is_lane. apply fits_lxor; [exact is_lane | unfold fits_lane, lane_modulus; lia]. Qed.

Lemma fits_rotate_left (lane : Z) (bits : nat) : fits_lane lane -> fits_lane (rotate_left lane bits).
Proof.
  intros is_lane. unfold rotate_left. rewrite fits_lane_mod. rewrite lor_mod_lane, Z.mod_mod by (unfold lane_modulus; lia).
  f_equal. apply fits_lane_mod.
  assert (is_shift : 0 <= 64 - Z.of_nat (bits mod 64)) by (pose proof (Nat.mod_upper_bound bits 64); lia).
  unfold fits_lane in *. rewrite Z.shiftr_div_pow2 by exact is_shift. split.
  - apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia].
  - apply Z.le_lt_trans with lane; [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia |] | lia].
    rewrite <- (Z.mul_1_l lane) at 1. apply Z.mul_le_mono_nonneg_r; [lia |].
    rewrite <- (Z.pow_0_r 2). apply Z.pow_le_mono_r; lia.
Qed.

(* ---- The lanes of the steps, place by place ---- *)

Lemma Znth_nth_lane (lanes : list Z) (place : Z) : 0 <= place -> Znth place lanes = nth (Z.to_nat place) lanes 0.
Proof. intros is_place. unfold Znth. destruct (Z_lt_dec place 0); [lia | reflexivity]. Qed.

Lemma Znth_state_of_lanes (lane_of : nat -> nat -> Z) (place : Z) :
  0 <= place < 25 -> Znth place (state_of_lanes lane_of) = lane_of (Z.to_nat place mod 5)%nat (Z.to_nat place / 5)%nat.
Proof.
  intros is_place. rewrite Znth_nth_lane by lia. unfold state_of_lanes. rewrite nth_map_seq by lia. reflexivity.
Qed.

(* Lane (x, y) of 25 lanes, at place x + 5 y. *)
Lemma lane_at_Znth (lanes : list Z) (x y : nat) :
  lane_at lanes x y = Znth (Z.of_nat (x mod 5 + 5 * (y mod 5))) lanes.
Proof. unfold lane_at. rewrite Znth_nth_lane by lia. now rewrite Nat2Z.id. Qed.

Lemma lane_at_place (lanes : list Z) (place : Z) :
  0 <= place < 25 -> lane_at lanes (Z.to_nat place mod 5) (Z.to_nat place / 5) = Znth place lanes.
Proof.
  intros is_place. rewrite lane_at_Znth. f_equal.
  rewrite (Nat.mod_small (Z.to_nat place / 5)) by (apply Nat.Div0.div_lt_upper_bound; lia).
  rewrite Nat.mod_mod by lia. rewrite Nat.add_comm, <- Nat.div_mod_eq. lia.
Qed.

Lemma theta_Znth (lanes : list Z) (place : Z) :
  0 <= place < 25 ->
  Znth place (theta lanes) = Z.lxor (Znth place lanes) (theta_correction lanes (Z.to_nat place mod 5)).
Proof. intros is_place. unfold theta. rewrite Znth_state_of_lanes, lane_at_place by exact is_place. reflexivity. Qed.

Lemma chi_Znth (lanes : list Z) (place : Z) :
  0 <= place < 25 ->
  Znth place (chi lanes) = Z.lxor (Znth place lanes)
    (Z.land (lane_not (Znth (place / 5 * 5 + (place mod 5 + 1) mod 5) lanes))
      (Znth (place / 5 * 5 + (place mod 5 + 2) mod 5) lanes)).
Proof.
  intros is_place. unfold chi. rewrite Znth_state_of_lanes, lane_at_place by exact is_place.
  rewrite !lane_at_Znth. do 3 f_equal.
  - f_equal. rewrite (Nat.mod_small (Z.to_nat place / 5)) by (apply Nat.Div0.div_lt_upper_bound; lia).
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Nat2Z.inj_div, Nat2Z.inj_mod, Nat2Z.inj_add, Nat2Z.inj_mod, Z2Nat.id by lia.
    simpl. lia.
  - rewrite (Nat.mod_small (Z.to_nat place / 5)) by (apply Nat.Div0.div_lt_upper_bound; lia).
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Nat2Z.inj_div, Nat2Z.inj_mod, Nat2Z.inj_add, Nat2Z.inj_mod, Z2Nat.id by lia.
    simpl. lia.
Qed.

(* ---- The lanes of each step stay below 2^64 ---- *)

Lemma lane_at_fits (lanes : list Z) (x y : nat) : lanes_fit lanes -> fits_lane (lane_at lanes x y).
Proof.
  intros [has_length all_fit]. unfold lane_at.
  destruct (Nat.lt_ge_cases (x mod 5 + 5 * (y mod 5)) (length lanes)) as [is_inside | is_outside].
  - apply Forall_nth; [exact all_fit | exact is_inside].
  - rewrite nth_overflow by exact is_outside. unfold fits_lane, lane_modulus. lia.
Qed.

Lemma column_parity_fits (lanes : list Z) (x : nat) : lanes_fit lanes -> fits_lane (column_parity lanes x).
Proof.
  intros are_lanes. unfold column_parity.
  repeat apply fits_lxor; apply lane_at_fits; exact are_lanes.
Qed.

Lemma theta_correction_fits (lanes : list Z) (x : nat) : lanes_fit lanes -> fits_lane (theta_correction lanes x).
Proof.
  intros are_lanes. unfold theta_correction.
  apply fits_lxor; [| apply fits_rotate_left]; apply column_parity_fits; exact are_lanes.
Qed.

Lemma state_of_lanes_fit (lane_of : nat -> nat -> Z) :
  (forall x y, fits_lane (lane_of x y)) -> lanes_fit (state_of_lanes lane_of).
Proof.
  intros all_fit. unfold state_of_lanes. split.
  - now rewrite Zlength_map, Zlength_correct, length_seq.
  - apply Forall_map, Forall_forall. intros place _. apply all_fit.
Qed.

Lemma theta_fits (lanes : list Z) : lanes_fit lanes -> lanes_fit (theta lanes).
Proof.
  intros are_lanes. apply state_of_lanes_fit. intros x y.
  apply fits_lxor; [apply lane_at_fits | apply theta_correction_fits]; exact are_lanes.
Qed.

Lemma rho_fits (lanes : list Z) : lanes_fit lanes -> lanes_fit (rho lanes).
Proof.
  intros are_lanes. apply state_of_lanes_fit. intros x y. apply fits_rotate_left, lane_at_fits. exact are_lanes.
Qed.

Lemma pi_fits (lanes : list Z) : lanes_fit lanes -> lanes_fit (pi lanes).
Proof. intros are_lanes. apply state_of_lanes_fit. intros x y. apply lane_at_fits. exact are_lanes. Qed.

Lemma chi_fits (lanes : list Z) : lanes_fit lanes -> lanes_fit (chi lanes).
Proof.
  intros are_lanes. apply state_of_lanes_fit. intros x y.
  apply fits_lxor; [apply lane_at_fits; exact are_lanes |].
  apply fits_land; [apply fits_lane_not |]; apply lane_at_fits; exact are_lanes.
Qed.

Lemma round_constant_fits (round : nat) : fits_lane (round_constant round).
Proof. unfold round_constant. apply fits_lane_mod. apply Z.mod_mod. unfold lane_modulus. lia. Qed.

Lemma iota_fits (lanes : list Z) (round : nat) : lanes_fit lanes -> lanes_fit (iota lanes round).
Proof.
  intros are_lanes. apply state_of_lanes_fit. intros x y.
  destruct (Nat.eqb x 0 && Nat.eqb y 0)%bool.
  - apply fits_lxor; [apply lane_at_fits; exact are_lanes | apply round_constant_fits].
  - apply lane_at_fits. exact are_lanes.
Qed.

Lemma keccak_round_fits (lanes : list Z) (round : nat) : lanes_fit lanes -> lanes_fit (keccak_round lanes round).
Proof.
  intros are_lanes. unfold keccak_round.
  apply iota_fits, chi_fits, pi_fits, rho_fits, theta_fits. exact are_lanes.
Qed.

Lemma keccak_f_fits (lanes : list Z) : lanes_fit lanes -> lanes_fit (keccak_f lanes).
Proof.
  unfold keccak_f. generalize (seq 0 24). intros rounds. revert lanes.
  induction rounds as [| round rest are_kept]; intros lanes are_lanes; simpl.
  - exact are_lanes.
  - apply are_kept, keccak_round_fits. exact are_lanes.
Qed.
