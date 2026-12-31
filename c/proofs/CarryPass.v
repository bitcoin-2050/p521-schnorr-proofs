(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The carry pass of the field, on whole numbers: the lemmas of
   `rust/P521SchnorrRust/CarryPass.lean`, for the proof of the C. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification.
Import ListNotations.
Local Open Scope Z_scope.

(* Bits that the top limb keeps: 521 - 8 * 58. *)
Definition top_limb_bits : Z := 57.

Definition sum_at (sums : list Z) (place : Z) : Z := nth (Z.to_nat place) sums 0.

(* The limb that the carry pass writes at each place. *)
Definition carried_limb (sums : list Z) (place : Z) : Z :=
  if place =? 0 then sum_at sums 0 mod 2 ^ limb_bits + sum_at sums 8 / 2 ^ top_limb_bits
  else if place =? 8 then sum_at sums 8 mod 2 ^ top_limb_bits + sum_at sums 7 / 2 ^ limb_bits
  else sum_at sums place mod 2 ^ limb_bits + sum_at sums (place - 1) / 2 ^ limb_bits.

(* The nine limbs that the carry pass writes. *)
Definition carried_limbs (sums : list Z) : list Z :=
  map (carried_limb sums) [0; 1; 2; 3; 4; 5; 6; 7; 8].

Lemma nine_numbers : forall numbers : list Z,
  Z.of_nat (length numbers) = limb_count ->
  exists n0 n1 n2 n3 n4 n5 n6 n7 n8, numbers = [n0; n1; n2; n3; n4; n5; n6; n7; n8].
Proof.
  intros numbers has_nine. unfold limb_count in has_nine.
  destruct numbers as [|n0 [|n1 [|n2 [|n3 [|n4 [|n5 [|n6 [|n7 [|n8 [|n9 others]]]]]]]]]];
    cbn [length] in has_nine; try lia.
  now exists n0, n1, n2, n3, n4, n5, n6, n7, n8.
Qed.

(* 2^521 is p + 1, written with the weights of the limbs. *)
Lemma weight_of_bit_521 : field_prime = (2 ^ limb_bits) ^ 8 * 2 ^ top_limb_bits - 1.
Proof. vm_compute. reflexivity. Qed.

(* Each sum is `quotient * 2^58 + rest` (2^57 for the top one). Moving every quotient to the next limb,
   and the top one to the lowest limb, takes away the top quotient times p. *)
Lemma moved_quotients_value : forall radix top_radix prime
    r0 r1 r2 r3 r4 r5 r6 r7 r8 q0 q1 q2 q3 q4 q5 q6 q7 q8,
  prime = radix ^ 8 * top_radix - 1 ->
  r0 + q8 + radix * (r1 + q0 + radix * (r2 + q1 + radix * (r3 + q2 + radix * (r4 + q3 + radix *
    (r5 + q4 + radix * (r6 + q5 + radix * (r7 + q6 + radix * (r8 + q7 + radix * 0)))))))) + q8 * prime
  = radix * q0 + r0 + radix * (radix * q1 + r1 + radix * (radix * q2 + r2 + radix *
    (radix * q3 + r3 + radix * (radix * q4 + r4 + radix * (radix * q5 + r5 + radix *
    (radix * q6 + r6 + radix * (radix * q7 + r7 + radix * (top_radix * q8 + r8 + radix * 0)))))))).
Proof. intros. subst prime. ring. Qed.

(* The carry pass takes away a multiple of p, and nothing else. *)
Theorem limbs_value_carried_limbs : forall sums,
  Z.of_nat (length sums) = limb_count ->
  limbs_value (carried_limbs sums) + sum_at sums 8 / 2 ^ top_limb_bits * field_prime
    = limbs_value sums.
Proof.
  intros sums has_nine.
  destruct (nine_numbers sums has_nine) as (s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & s8 & ->).
  assert (radix_is_not_zero : 2 ^ limb_bits <> 0) by discriminate.
  assert (top_radix_is_not_zero : 2 ^ top_limb_bits <> 0) by discriminate.
  pose proof (moved_quotients_value _ _ _
    (s0 mod 2 ^ limb_bits) (s1 mod 2 ^ limb_bits) (s2 mod 2 ^ limb_bits) (s3 mod 2 ^ limb_bits)
    (s4 mod 2 ^ limb_bits) (s5 mod 2 ^ limb_bits) (s6 mod 2 ^ limb_bits) (s7 mod 2 ^ limb_bits)
    (s8 mod 2 ^ top_limb_bits)
    (s0 / 2 ^ limb_bits) (s1 / 2 ^ limb_bits) (s2 / 2 ^ limb_bits) (s3 / 2 ^ limb_bits)
    (s4 / 2 ^ limb_bits) (s5 / 2 ^ limb_bits) (s6 / 2 ^ limb_bits) (s7 / 2 ^ limb_bits)
    (s8 / 2 ^ top_limb_bits) weight_of_bit_521) as moved.
  rewrite <- !Z.div_mod in moved by assumption.
  exact moved.
Qed.

(* What a limb keeps, and what the limb below gives it. *)
Lemma rest_and_carry_fit : forall kept given kept_bits given_bits,
  0 <= given < 2 ^ 64 -> 57 <= kept_bits -> 57 <= given_bits ->
  0 <= kept mod 2 ^ kept_bits + given / 2 ^ given_bits < 2 ^ kept_bits + 2 ^ 7.
Proof.
  intros kept given kept_bits given_bits given_fits kept_is_wide given_is_wide.
  assert (0 < 2 ^ kept_bits) by (apply Z.pow_pos_nonneg; lia).
  assert (0 < 2 ^ given_bits) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.mod_pos_bound kept (2 ^ kept_bits) ltac:(lia)).
  assert (0 <= given / 2 ^ given_bits) by (apply Z.div_pos; lia).
  assert (given / 2 ^ given_bits < 2 ^ 7).
  { apply Z.div_lt_upper_bound; [lia|].
    assert (2 ^ 57 <= 2 ^ given_bits) by (apply Z.pow_le_mono_r; lia).
    change (2 ^ 64) with (2 ^ 57 * 2 ^ 7) in given_fits. lia. }
  lia.
Qed.

(* Each limb is within its bound. *)
Lemma carried_limb_fits : forall sums place,
  (forall i, 0 <= i < limb_count -> 0 <= sum_at sums i < 2 ^ 64) ->
  0 <= place < limb_count ->
  0 <= carried_limb sums place < tight_bound place.
Proof.
  intros sums place sums_fit is_place. unfold limb_count in *.
  unfold carried_limb, tight_bound, limb_count.
  change (9 - 1) with 8.
  assert (limb_fits : 2 ^ limb_bits + 2 ^ 7 < 2 ^ 59) by reflexivity.
  assert (top_fits : 2 ^ top_limb_bits + 2 ^ 7 < 2 ^ 58) by reflexivity.
  destruct (Z.eqb_spec place 0) as [->|is_not_lowest].
  - pose proof (rest_and_carry_fit (sum_at sums 0) (sum_at sums 8) limb_bits top_limb_bits
      (sums_fit 8 ltac:(lia)) ltac:(discriminate) ltac:(discriminate)).
    change (0 =? 8) with false. cbv iota. lia.
  - destruct (Z.eqb_spec place 8) as [->|is_not_top].
    + pose proof (rest_and_carry_fit (sum_at sums 8) (sum_at sums 7) top_limb_bits limb_bits
        (sums_fit 7 ltac:(lia)) ltac:(discriminate) ltac:(discriminate)).
      lia.
    + pose proof (rest_and_carry_fit (sum_at sums place) (sum_at sums (place - 1)) limb_bits limb_bits
        (sums_fit (place - 1) ltac:(lia)) ltac:(discriminate) ltac:(discriminate)).
      lia.
Qed.

(* The limb of the carry pass at a place is the one of its list. *)
Lemma nth_carried_limbs : forall sums place,
  0 <= place < limb_count ->
  nth (Z.to_nat place) (carried_limbs sums) 0 = carried_limb sums place.
Proof.
  intros sums place is_place. unfold limb_count in is_place.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
          place = 7 \/ place = 8) as cases by lia.
  destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

(* The limbs are tight, whatever the 64-bit sums. *)
Theorem carried_limbs_tight : forall sums,
  (forall place, 0 <= place < limb_count -> 0 <= sum_at sums place < 2 ^ 64) ->
  is_tight (carried_limbs sums).
Proof.
  intros sums sums_fit. split; [reflexivity|].
  intros place is_place. rewrite nth_carried_limbs by assumption.
  now apply carried_limb_fits.
Qed.

(* The number is the same modulo p. *)
Theorem carried_limbs_congruent : forall sums,
  Z.of_nat (length sums) = limb_count ->
  is_congruent field_prime (limbs_value (carried_limbs sums)) (limbs_value sums).
Proof.
  intros sums has_nine. unfold is_congruent.
  rewrite <- (limbs_value_carried_limbs sums has_nine).
  symmetry. apply Z.mod_add. discriminate.
Qed.
