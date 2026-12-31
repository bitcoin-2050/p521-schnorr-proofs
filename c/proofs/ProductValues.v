(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The nine columns of a product, on whole numbers: the lemmas of
   `rust/P521SchnorrRust/ProductColumns.lean`, for the proof of the C. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification CarryPass ColumnCarry.
Import ListNotations.
Local Open Scope Z_scope.

(* The limbs of the right operand that fold are taken twice. *)
Definition product_columns (left right : list Z) : list Z :=
  match left, right with
  | [l0; l1; l2; l3; l4; l5; l6; l7; l8], [r0; r1; r2; r3; r4; r5; r6; r7; r8] =>
    [ l0 * r0 + l1 * (2 * r8) + l2 * (2 * r7) + l3 * (2 * r6) + l4 * (2 * r5) + l5 * (2 * r4)
        + l6 * (2 * r3) + l7 * (2 * r2) + l8 * (2 * r1);
      l0 * r1 + l1 * r0 + l2 * (2 * r8) + l3 * (2 * r7) + l4 * (2 * r6) + l5 * (2 * r5)
        + l6 * (2 * r4) + l7 * (2 * r3) + l8 * (2 * r2);
      l0 * r2 + l1 * r1 + l2 * r0 + l3 * (2 * r8) + l4 * (2 * r7) + l5 * (2 * r6)
        + l6 * (2 * r5) + l7 * (2 * r4) + l8 * (2 * r3);
      l0 * r3 + l1 * r2 + l2 * r1 + l3 * r0 + l4 * (2 * r8) + l5 * (2 * r7)
        + l6 * (2 * r6) + l7 * (2 * r5) + l8 * (2 * r4);
      l0 * r4 + l1 * r3 + l2 * r2 + l3 * r1 + l4 * r0 + l5 * (2 * r8)
        + l6 * (2 * r7) + l7 * (2 * r6) + l8 * (2 * r5);
      l0 * r5 + l1 * r4 + l2 * r3 + l3 * r2 + l4 * r1 + l5 * r0
        + l6 * (2 * r8) + l7 * (2 * r7) + l8 * (2 * r6);
      l0 * r6 + l1 * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * r1
        + l6 * r0 + l7 * (2 * r8) + l8 * (2 * r7);
      l0 * r7 + l1 * r6 + l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2
        + l6 * r1 + l7 * r0 + l8 * (2 * r8);
      l0 * r8 + l1 * r7 + l2 * r6 + l3 * r5 + l4 * r4 + l5 * r3
        + l6 * r2 + l7 * r1 + l8 * r0 ]
  | _, _ => []
  end.

(* What weighs 2^522 and more in the product, counted in 2p. *)
Definition folded_part (left right : list Z) : Z :=
  match left, right with
  | [_; l1; l2; l3; l4; l5; l6; l7; l8], [_; r1; r2; r3; r4; r5; r6; r7; r8] =>
    limbs_value
      [ l1 * r8 + l2 * r7 + l3 * r6 + l4 * r5 + l5 * r4 + l6 * r3 + l7 * r2 + l8 * r1;
        l2 * r8 + l3 * r7 + l4 * r6 + l5 * r5 + l6 * r4 + l7 * r3 + l8 * r2;
        l3 * r8 + l4 * r7 + l5 * r6 + l6 * r5 + l7 * r4 + l8 * r3;
        l4 * r8 + l5 * r7 + l6 * r6 + l7 * r5 + l8 * r4;
        l5 * r8 + l6 * r7 + l7 * r6 + l8 * r5;
        l6 * r8 + l7 * r7 + l8 * r6;
        l7 * r8 + l8 * r7;
        l8 * r8 ]
  | _, _ => 0
  end.

(* The weight of a tenth limb is 2 modulo p. *)
Lemma weight_of_tenth_limb : (2 ^ limb_bits) ^ 9 = 2 * field_prime + 2.
Proof. vm_compute. reflexivity. Qed.

(* The columns and the product differ by a multiple of p. *)
Theorem limbs_value_product_columns : forall left right,
  Z.of_nat (length left) = limb_count -> Z.of_nat (length right) = limb_count ->
  limbs_value (product_columns left right) + 2 * folded_part left right * field_prime
    = limbs_value left * limbs_value right.
Proof.
  intros left right left_nine right_nine.
  destruct (nine_numbers left left_nine) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
  destruct (nine_numbers right right_nine) as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & ->).
  assert (twice_prime : 2 * field_prime = (2 ^ limb_bits) ^ 9 - 2)
    by (rewrite weight_of_tenth_limb; ring).
  match goal with
  | |- _ + 2 * ?part * _ = _ => replace (2 * part * field_prime) with (part * (2 * field_prime)) by ring
  end.
  rewrite twice_prime. unfold product_columns, folded_part. cbn [limbs_value].
  generalize (2 ^ limb_bits). intros radix. ring.
Qed.

(* The bound of the limbs of a tight element, the same at every place. *)
Definition limb_fits (limb : Z) : Prop := 0 <= limb < 2 ^ 59.

(* A product of a column stays below 2^119: nine of them are below 2^123. *)
Lemma single_product_fits : forall left right,
  limb_fits left -> limb_fits right -> 0 <= left * right < 2 ^ 118.
Proof. unfold limb_fits. intros left right left_fits right_fits. change (2 ^ 118) with (2 ^ 59 * 2 ^ 59). nia. Qed.

Lemma double_product_fits : forall left right,
  limb_fits left -> limb_fits right -> 0 <= left * (2 * right) < 2 ^ 119.
Proof.
  intros left right left_fits right_fits.
  pose proof (single_product_fits left right left_fits right_fits).
  replace (left * (2 * right)) with (2 * (left * right)) by ring. lia.
Qed.

(* Each column stays within the bound that its carry needs. *)
Theorem product_columns_fit : forall left right,
  Z.of_nat (length left) = limb_count -> Z.of_nat (length right) = limb_count ->
  Forall limb_fits left -> Forall limb_fits right -> columns_fit (product_columns left right).
Proof.
  intros left right left_nine right_nine left_fit right_fit.
  destruct (nine_numbers left left_nine) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
  destruct (nine_numbers right right_nine) as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & ->).
  repeat match goal with fit : Forall limb_fits (_ :: _) |- _ => inversion_clear fit end.
  assert (sums_fit : Forall (fun column => 0 <= column < column_bound)
    (product_columns [l0; l1; l2; l3; l4; l5; l6; l7; l8] [r0; r1; r2; r3; r4; r5; r6; r7; r8])).
  { unfold product_columns, column_bound.
    repeat constructor; repeat match goal with
    | |- context [?left * (2 * ?right)] =>
        let fits := fresh in pose proof (double_product_fits left right ltac:(assumption) ltac:(assumption)) as fits;
        generalize dependent (left * (2 * right)); intros
    | |- context [?left * ?right] =>
        let fits := fresh in pose proof (single_product_fits left right ltac:(assumption) ltac:(assumption)) as fits;
        generalize dependent (left * right); intros
    end; lia. }
  intros place. destruct (Nat.lt_ge_cases place 9) as [is_place | is_above].
  - rewrite Forall_forall in sums_fit. apply sums_fit, nth_In. exact is_place.
  - rewrite nth_overflow by exact is_above. unfold column_bound. lia.
Qed.
