(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The sponge of SHAKE256 read byte after byte. FIPS 202 absorbs whole blocks; the library XORs one byte
   at a time into the state and permutes it when a block is full, then XORs the padding as two bytes. Both
   ways give the same state and the same output. This file speaks of the specification only. *)

From Stdlib Require Import List ZArith Lia Bool.
From P521SchnorrC Require Import SpecificationShake.
Import ListNotations.
Local Open Scope Z_scope.

(* Bytes XORed one after the other into a state, from position on. *)
Fixpoint xor_bytes_from (state : list Z) (position : nat) (bytes : list Z) : list Z :=
  match bytes with
  | [] => state
  | byte :: rest => xor_bytes_from (xor_byte state position byte) (S position) rest
  end.

(* The bytes of a message that fill whole blocks. *)
Definition full_blocks_length (message : list Z) : nat :=
  (length message / shake_rate_bytes * shake_rate_bytes)%nat.

(* The state of a sponge that absorbed a message and was not padded yet. *)
Definition absorbed_state (message : list Z) : list Z :=
  xor_bytes_from (absorb_blocks zero_state (firstn (full_blocks_length message) message)) 0
    (skipn (full_blocks_length message) message).

Lemma xor_bytes_from_app (state : list Z) (position : nat) (first second : list Z) :
  xor_bytes_from state position (first ++ second) =
  xor_bytes_from (xor_bytes_from state position first) (position + length first) second.
Proof.
  revert state position.
  induction first as [| byte rest is_appended]; intros state position; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite is_appended. f_equal. lia.
Qed.

Lemma xor_bytes_from_single (state : list Z) (position : nat) (byte : Z) :
  xor_bytes_from state position [byte] = xor_byte state position byte.
Proof. reflexivity. Qed.

Lemma xor_byte_length (state : list Z) (position : nat) (byte : Z) : length (xor_byte state position byte) = 25%nat.
Proof. unfold xor_byte. now rewrite length_map, length_seq. Qed.

(* A list built place by place, read at a place. *)
Lemma nth_map_seq {B : Type} (build : nat -> B) (count place : nat) (default : B) :
  (place < count)%nat -> nth place (map build (seq 0 count)) default = build place.
Proof.
  intros is_inside.
  rewrite nth_indep with (d' := build 0%nat) by (rewrite length_map, length_seq; exact is_inside).
  rewrite map_nth, seq_nth by exact is_inside. reflexivity.
Qed.

(* A list of 25 lanes, read at every place. *)
Lemma map_nth_seq (state : list Z) : length state = 25%nat -> map (fun place => nth place state 0) (seq 0 25) = state.
Proof.
  intros has_length.
  apply nth_ext with (d := 0) (d' := 0).
  - now rewrite length_map, length_seq.
  - intros place is_inside. rewrite length_map, length_seq in is_inside.
    now rewrite nth_map_seq.
Qed.

(* XORing a zero byte changes nothing. *)
Lemma xor_byte_zero (state : list Z) (position : nat) : length state = 25%nat -> xor_byte state position 0 = state.
Proof.
  intros has_length. unfold xor_byte.
  transitivity (map (fun place => nth place state 0) (seq 0 25)); [| exact (map_nth_seq state has_length)].
  apply map_ext. intros place.
  destruct (Nat.eqb place (position / 8)); [| reflexivity].
  rewrite Zmod_0_l, Z.shiftl_0_l, Zmod_0_l, Z.lxor_0_r. reflexivity.
Qed.

(* The rest modulo 2^64 of a XOR is the XOR of the rests. *)
Lemma lxor_mod_lane (first second : Z) :
  Z.lxor first second mod lane_modulus = Z.lxor (first mod lane_modulus) (second mod lane_modulus).
Proof.
  unfold lane_modulus. apply Z.bits_inj'. intros bit is_bit.
  rewrite Z.lxor_spec, !Z.testbit_mod_pow2, Z.lxor_spec by lia.
  now destruct (bit <? 64).
Qed.

(* Two bytes XORed at the same place are their XOR. *)
Lemma xor_byte_xor_byte (state : list Z) (position : nat) (first second : Z) :
  xor_byte (xor_byte state position first) position second = xor_byte state position (Z.lxor first second).
Proof.
  apply nth_ext with (d := 0) (d' := 0).
  - now rewrite !xor_byte_length.
  - intros place is_inside. rewrite xor_byte_length in is_inside.
    unfold xor_byte at 1 3. rewrite !nth_map_seq by exact is_inside.
    destruct (Nat.eqb place (position / 8)) eqn:is_lane; [| unfold xor_byte; now rewrite nth_map_seq, is_lane].
    unfold xor_byte. rewrite nth_map_seq, is_lane by exact is_inside.
    rewrite Z.lxor_assoc. f_equal.
    rewrite lxor_mod_lane, Z.shiftl_lxor, lxor_mod_lane. reflexivity.
Qed.

(* Zero bytes change nothing. *)
Lemma xor_bytes_from_zeros (state : list Z) (position count : nat) :
  length state = 25%nat -> xor_bytes_from state position (repeat 0 count) = state.
Proof.
  revert state position. induction count as [| count is_unchanged]; intros state position has_length; simpl.
  - reflexivity.
  - rewrite xor_byte_zero by exact has_length. now apply is_unchanged.
Qed.

Lemma xor_bytes_from_length (state : list Z) (position : nat) (bytes : list Z) :
  length state = 25%nat -> length (xor_bytes_from state position bytes) = 25%nat.
Proof.
  revert state position. induction bytes as [| byte rest is_kept]; intros state position has_length; simpl.
  - exact has_length.
  - apply is_kept, xor_byte_length.
Qed.

(* xor_block reads the bytes of the block in order. *)
Lemma fold_xor_byte (block : list Z) (state : list Z) (start : nat) (rest : list Z) :
  (forall offset, (offset < length rest)%nat -> nth (start + offset) block 0 = nth offset rest 0) ->
  fold_left (fun state position => xor_byte state position (nth position block 0)) (seq start (length rest)) state =
  xor_bytes_from state start rest.
Proof.
  revert state start. induction rest as [| byte rest is_read]; intros state start is_rest; simpl.
  - reflexivity.
  - assert (is_first := is_rest 0%nat ltac:(simpl; lia)). rewrite Nat.add_0_r in is_first. simpl in is_first.
    rewrite is_first. apply is_read.
    intros offset is_inside. specialize (is_rest (S offset) ltac:(simpl; lia)).
    now rewrite <- Nat.add_succ_comm in is_rest.
Qed.

Lemma xor_block_eq (state block : list Z) :
  length block = shake_rate_bytes -> xor_block state block = xor_bytes_from state 0 block.
Proof.
  intros is_block. unfold xor_block. rewrite <- is_block.
  apply fold_xor_byte. intros offset _. reflexivity.
Qed.

(* Blocks *)

Lemma pieces_app {A : Type} (size : nat) (first second : list A) (count other_count : nat) :
  length first = (size * count)%nat ->
  pieces size (first ++ second) (count + other_count) = pieces size first count ++ pieces size second other_count.
Proof.
  revert first. induction count as [| count is_split]; intros first is_full.
  - rewrite Nat.mul_0_r in is_full. apply length_zero_iff_nil in is_full. now subst first.
  - simpl. assert (is_long : (size <= length first)%nat) by nia.
    rewrite firstn_app, skipn_app.
    replace (size - length first)%nat with 0%nat by lia. rewrite firstn_O, skipn_O, app_nil_r.
    rewrite (is_split (skipn size first)) by (rewrite length_skipn; nia).
    reflexivity.
Qed.

Lemma pieces_one {A : Type} (size : nat) (block : list A) : length block = size -> pieces size block 1 = [block].
Proof. intros is_block. simpl. rewrite <- is_block, firstn_all. reflexivity. Qed.

(* Absorbing whole blocks, then one block more. *)
Lemma absorb_blocks_app_block (state blocks block : list Z) :
  (length blocks mod shake_rate_bytes = 0)%nat -> length block = shake_rate_bytes ->
  absorb_blocks state (blocks ++ block) = keccak_f (xor_block (absorb_blocks state blocks) block).
Proof.
  intros is_whole is_block. unfold absorb_blocks.
  assert (is_full : length blocks = (shake_rate_bytes * (length blocks / shake_rate_bytes))%nat).
  { pose proof (Nat.div_mod (length blocks) shake_rate_bytes ltac:(discriminate)). lia. }
  assert (is_count : (length (blocks ++ block) / shake_rate_bytes = length blocks / shake_rate_bytes + 1)%nat).
  { rewrite length_app, is_block. rewrite is_full at 1. rewrite <- Nat.mul_succ_r, Nat.mul_comm.
    rewrite Nat.div_mul by discriminate. lia. }
  rewrite is_count, (pieces_app _ _ _ _ _ is_full), (pieces_one _ _ is_block), fold_left_app. reflexivity.
Qed.

(* Lengths *)

Lemma state_of_lanes_length (lane_of : nat -> nat -> Z) : length (state_of_lanes lane_of) = 25%nat.
Proof. unfold state_of_lanes. now rewrite length_map, length_seq. Qed.

Lemma keccak_f_length (state : list Z) : length (keccak_f state) = 25%nat.
Proof.
  unfold keccak_f. replace (seq 0 24) with (seq 0 23 ++ [23%nat]) by reflexivity.
  rewrite fold_left_app. cbn [fold_left]. unfold keccak_round, iota, state_of_lanes.
  now rewrite length_map, length_seq.
Qed.

Lemma absorb_blocks_length (state padded : list Z) : length state = 25%nat -> length (absorb_blocks state padded) = 25%nat.
Proof.
  unfold absorb_blocks. generalize (pieces shake_rate_bytes padded (length padded / shake_rate_bytes)).
  intros blocks. revert state. induction blocks as [| block rest is_kept]; intros state has_length; simpl.
  - exact has_length.
  - apply is_kept, keccak_f_length.
Qed.

Lemma absorbed_state_length (message : list Z) : length (absorbed_state message) = 25%nat.
Proof.
  unfold absorbed_state. apply xor_bytes_from_length, absorb_blocks_length. reflexivity.
Qed.

(* Absorbing one byte *)

Lemma full_blocks_length_le (message : list Z) : (full_blocks_length message <= length message)%nat.
Proof.
  unfold full_blocks_length. rewrite Nat.mul_comm. apply Nat.mul_div_le. discriminate.
Qed.

Lemma skipn_full_blocks_length (message : list Z) :
  length (skipn (full_blocks_length message) message) = (length message mod shake_rate_bytes)%nat.
Proof.
  rewrite length_skipn. unfold full_blocks_length.
  pose proof (Nat.div_mod (length message) shake_rate_bytes ltac:(discriminate)). lia.
Qed.

Lemma firstn_full_blocks_length (message : list Z) :
  (length (firstn (full_blocks_length message) message) mod shake_rate_bytes = 0)%nat.
Proof.
  rewrite length_firstn, Nat.min_l by apply full_blocks_length_le.
  unfold full_blocks_length. apply Nat.Div0.mod_mul.
Qed.

(* One more byte: XORed at its place, and the block permuted when it is full. *)
Lemma absorbed_state_app_byte (message : list Z) (byte : Z) :
  absorbed_state (message ++ [byte]) =
  if Nat.eqb (length message mod shake_rate_bytes + 1) shake_rate_bytes then
    keccak_f (xor_byte (absorbed_state message) (length message mod shake_rate_bytes) byte)
  else xor_byte (absorbed_state message) (length message mod shake_rate_bytes) byte.
Proof.
  pose proof (Nat.div_mod (length message) shake_rate_bytes ltac:(discriminate)) as is_split.
  pose proof (Nat.mod_upper_bound (length message) shake_rate_bytes ltac:(discriminate)) as is_rest.
  pose proof (skipn_full_blocks_length message) as tail_length.
  pose proof (firstn_full_blocks_length message) as is_whole.
  pose proof (full_blocks_length_le message) as is_below.
  destruct (Nat.eqb (length message mod shake_rate_bytes + 1) shake_rate_bytes) eqn:is_full.
  - apply Nat.eqb_eq in is_full.
    assert (is_longer : full_blocks_length (message ++ [byte]) = (length message + 1)%nat).
    { unfold full_blocks_length. rewrite length_app. simpl length.
      pose proof (Nat.div_mod (length message + 1) shake_rate_bytes ltac:(discriminate)).
      assert ((length message + 1) mod shake_rate_bytes = 0)%nat.
      { unfold shake_rate_bytes in *. rewrite Nat.Div0.add_mod, (Nat.mod_small 1) by lia.
        rewrite is_full. reflexivity. }
      lia. }
    assert (is_all : message ++ [byte] =
      firstn (full_blocks_length message) message ++ (skipn (full_blocks_length message) message ++ [byte])).
    { now rewrite app_assoc, firstn_skipn. }
    unfold absorbed_state at 1. rewrite is_longer.
    rewrite firstn_all2 by (rewrite length_app; simpl; lia).
    rewrite skipn_all2 by (rewrite length_app; simpl; lia). simpl xor_bytes_from.
    rewrite is_all, absorb_blocks_app_block by (exact is_whole || (rewrite length_app, tail_length; exact is_full)).
    rewrite xor_block_eq by (rewrite length_app, tail_length; exact is_full).
    rewrite xor_bytes_from_app, tail_length. reflexivity.
  - apply Nat.eqb_neq in is_full.
    assert (is_same : full_blocks_length (message ++ [byte]) = full_blocks_length message).
    { unfold full_blocks_length. rewrite length_app. simpl length. f_equal.
      symmetry. apply Nat.div_unique with (length message mod shake_rate_bytes + 1)%nat; lia. }
    unfold absorbed_state at 1. rewrite is_same.
    rewrite firstn_app, skipn_app.
    replace (full_blocks_length message - length message)%nat with 0%nat by lia.
    rewrite firstn_O, skipn_O, app_nil_r.
    rewrite xor_bytes_from_app, tail_length. reflexivity.
Qed.

(* The padding *)

(* The padding and the last permutation, as the library does them: 0x1F at the next place, 0x80 at the
   last place of the block. *)
Lemma absorb_blocks_padded (message : list Z) :
  absorb_blocks zero_state (message ++ shake_padding (length message)) =
  keccak_f (xor_byte (xor_byte (absorbed_state message) (length message mod shake_rate_bytes) 31)
    (shake_rate_bytes - 1) 128).
Proof.
  pose proof (skipn_full_blocks_length message) as tail_length.
  pose proof (Nat.mod_upper_bound (length message) shake_rate_bytes ltac:(discriminate)) as is_rest.
  assert (padding_length : length (shake_padding (length message)) = (shake_rate_bytes - length message mod shake_rate_bytes)%nat).
  { unfold shake_padding. cbv zeta.
    destruct (Nat.eqb (shake_rate_bytes - length message mod shake_rate_bytes) 1) eqn:is_last.
    - apply Nat.eqb_eq in is_last. rewrite is_last. reflexivity.
    - apply Nat.eqb_neq in is_last. rewrite !length_app, repeat_length. cbn [length]. lia. }
  assert (is_all : message ++ shake_padding (length message) = firstn (full_blocks_length message) message ++
    (skipn (full_blocks_length message) message ++ shake_padding (length message))).
  { now rewrite app_assoc, firstn_skipn. }
  assert (is_block : length (skipn (full_blocks_length message) message ++ shake_padding (length message)) = shake_rate_bytes).
  { rewrite length_app, tail_length, padding_length. lia. }
  rewrite is_all, absorb_blocks_app_block by (exact (firstn_full_blocks_length message) || exact is_block).
  rewrite xor_block_eq by exact is_block.
  rewrite xor_bytes_from_app, tail_length, Nat.add_0_l. fold (absorbed_state message).
  f_equal. unfold shake_padding. cbv zeta.
  destruct (Nat.eqb (shake_rate_bytes - length message mod shake_rate_bytes) 1) eqn:is_last.
  - apply Nat.eqb_eq in is_last.
    rewrite xor_bytes_from_single.
    replace (shake_rate_bytes - 1)%nat with (length message mod shake_rate_bytes)%nat by (unfold shake_rate_bytes in *; lia).
    rewrite xor_byte_xor_byte. reflexivity.
  - apply Nat.eqb_neq in is_last.
    rewrite !xor_bytes_from_app, !xor_bytes_from_single.
    rewrite xor_bytes_from_zeros by apply xor_byte_length.
    f_equal. rewrite repeat_length. cbn [length]. lia.
Qed.

(* Squeezing *)

Lemma squeeze_blocks_length (state : list Z) (count : nat) :
  length (squeeze_blocks state count) = (shake_rate_bytes * count)%nat.
Proof.
  revert state. induction count as [| count is_length]; intros state; cbn [squeeze_blocks].
  - cbn [length]. lia.
  - rewrite length_app, length_map, length_seq, is_length. lia.
Qed.

(* Byte position of the output: a byte of the state, permuted once per block before it. *)
Lemma squeeze_blocks_nth (state : list Z) (count position : nat) :
  (position < shake_rate_bytes * count)%nat ->
  nth position (squeeze_blocks state count) 0 =
  state_byte (Nat.iter (position / shake_rate_bytes) keccak_f state) (position mod shake_rate_bytes).
Proof.
  revert state position. induction count as [| count is_byte]; intros state position is_inside.
  - lia.
  - cbn [squeeze_blocks].
    destruct (Nat.lt_ge_cases position shake_rate_bytes) as [is_first_block | is_later].
    + rewrite app_nth1 by (rewrite length_map, length_seq; exact is_first_block).
      rewrite nth_map_seq by exact is_first_block.
      rewrite Nat.div_small, Nat.mod_small by exact is_first_block. reflexivity.
    + rewrite app_nth2 by (rewrite length_map, length_seq; exact is_later).
      rewrite length_map, length_seq, is_byte by lia.
      replace (position / shake_rate_bytes)%nat with (S ((position - shake_rate_bytes) / shake_rate_bytes)).
      2: { replace position with (position - shake_rate_bytes + 1 * shake_rate_bytes)%nat at 2 by lia.
           rewrite Nat.div_add by discriminate. lia. }
      rewrite Nat.iter_succ_r.
      replace (position mod shake_rate_bytes)%nat with ((position - shake_rate_bytes) mod shake_rate_bytes)%nat.
      * reflexivity.
      * replace position with (position - shake_rate_bytes + 1 * shake_rate_bytes)%nat at 2 by lia.
        now rewrite Nat.Div0.mod_add.
Qed.

Lemma shake256_length (message : list Z) (output_length : nat) :
  length (shake256 message output_length) = output_length.
Proof.
  unfold shake256. rewrite length_firstn, squeeze_blocks_length.
  pose proof (Nat.div_mod output_length shake_rate_bytes ltac:(discriminate)).
  pose proof (Nat.mod_upper_bound output_length shake_rate_bytes ltac:(discriminate)).
  lia.
Qed.

(* Byte position of SHAKE256. *)
Lemma shake256_nth (message : list Z) (output_length position : nat) :
  (position < output_length)%nat ->
  nth position (shake256 message output_length) 0 =
  state_byte (Nat.iter (position / shake_rate_bytes) keccak_f
    (absorb_blocks zero_state (message ++ shake_padding (length message)))) (position mod shake_rate_bytes).
Proof.
  intros is_inside. unfold shake256.
  rewrite nth_firstn, (proj2 (Nat.ltb_lt _ _) is_inside).
  apply squeeze_blocks_nth.
  pose proof (Nat.div_mod output_length shake_rate_bytes ltac:(discriminate)).
  pose proof (Nat.mod_upper_bound output_length shake_rate_bytes ltac:(discriminate)).
  lia.
Qed.
