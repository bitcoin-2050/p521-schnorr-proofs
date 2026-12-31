(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The carry of the nine columns of a product, on whole numbers: the lemmas of
   `rust/P521SchnorrRust/ColumnCarry.lean` and `ProductColumns.lean`, for the proof of the C. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification CarryPass.
Import ListNotations.
Local Open Scope Z_scope.

(* What the columns below `place` carry into it. *)
Fixpoint column_carry (columns : list Z) (place : nat) : Z :=
  match place with
  | O => 0
  | S below => (nth below columns 0 + column_carry columns below) / 2 ^ limb_bits
  end.

(* A column, once it has received its carry. *)
Definition full_column (columns : list Z) (place : nat) : Z :=
  nth place columns 0 + column_carry columns place.

(* The low bits that a column keeps. *)
Definition column_rest (columns : list Z) (place : nat) : Z :=
  full_column columns place mod 2 ^ limb_bits.

(* What goes back to the lowest limb, with this limb: the top column from its bit 57 on. *)
Definition wrapped_column (columns : list Z) : Z :=
  full_column columns 8 / 2 ^ top_limb_bits + column_rest columns 0.

(* The nine limbs that the carry of the columns writes. *)
Definition reduced_columns (columns : list Z) : list Z :=
  [ wrapped_column columns mod 2 ^ limb_bits;
    column_rest columns 1 + wrapped_column columns / 2 ^ limb_bits;
    column_rest columns 2; column_rest columns 3; column_rest columns 4; column_rest columns 5;
    column_rest columns 6; column_rest columns 7; full_column columns 8 mod 2 ^ top_limb_bits ].

(* A column with its carry is the carry of the next one and what it keeps. *)
Lemma column_split : forall columns place,
  nth place columns 0 + column_carry columns place
    = 2 ^ limb_bits * column_carry columns (S place) + column_rest columns place.
Proof.
  intros columns place. unfold column_rest, full_column. cbn [column_carry].
  apply Z.div_mod. discriminate.
Qed.

(* Nine columns, each written as the carry of the next one and its rest, stand for the number of the
   rests, once the top quotient has gone back to the lowest limb. *)
Lemma telescoped_columns : forall radix top_radix prime
    c0 c1 c2 c3 c4 c5 c6 c7 c8 k1 k2 k3 k4 k5 k6 k7 k8 r0 r1 r2 r3 r4 r5 r6 r7 r8 q h w,
  prime = radix ^ 8 * top_radix - 1 ->
  c0 = radix * k1 + r0 -> c1 = radix * k2 + r1 - k1 -> c2 = radix * k3 + r2 - k2 ->
  c3 = radix * k4 + r3 - k3 -> c4 = radix * k5 + r4 - k4 -> c5 = radix * k6 + r5 - k5 ->
  c6 = radix * k7 + r6 - k6 -> c7 = radix * k8 + r7 - k7 -> c8 = top_radix * q + r8 - k8 ->
  q = radix * h + w - r0 ->
  w + radix * (r1 + h + radix * (r2 + radix * (r3 + radix * (r4 + radix * (r5 + radix * (r6 + radix *
    (r7 + radix * (r8 + radix * 0)))))))) + q * prime
  = c0 + radix * (c1 + radix * (c2 + radix * (c3 + radix * (c4 + radix * (c5 + radix * (c6 + radix *
    (c7 + radix * (c8 + radix * 0)))))))).
Proof. intros. subst. ring. Qed.

(* The carry of the columns takes away a multiple of p, and nothing else. *)
Theorem limbs_value_reduced_columns : forall columns,
  Z.of_nat (length columns) = limb_count ->
  limbs_value (reduced_columns columns) + full_column columns 8 / 2 ^ top_limb_bits * field_prime
    = limbs_value columns.
Proof.
  intros columns has_nine.
  pose proof (column_split columns 0) as split0. pose proof (column_split columns 1) as split1.
  pose proof (column_split columns 2) as split2. pose proof (column_split columns 3) as split3.
  pose proof (column_split columns 4) as split4. pose proof (column_split columns 5) as split5.
  pose proof (column_split columns 6) as split6. pose proof (column_split columns 7) as split7.
  assert (split_top : nth 8 columns 0 + column_carry columns 8
    = 2 ^ top_limb_bits * (full_column columns 8 / 2 ^ top_limb_bits)
      + full_column columns 8 mod 2 ^ top_limb_bits) by (apply Z.div_mod; discriminate).
  assert (split_wrapped : full_column columns 8 / 2 ^ top_limb_bits + column_rest columns 0
    = 2 ^ limb_bits * (wrapped_column columns / 2 ^ limb_bits)
      + wrapped_column columns mod 2 ^ limb_bits) by (apply Z.div_mod; discriminate).
  assert (no_carry_below : column_carry columns 0 = 0) by reflexivity.
  assert (value : limbs_value columns = limbs_value
    [nth 0 columns 0; nth 1 columns 0; nth 2 columns 0; nth 3 columns 0; nth 4 columns 0;
     nth 5 columns 0; nth 6 columns 0; nth 7 columns 0; nth 8 columns 0]).
  { destruct (nine_numbers columns has_nine) as (c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & ->).
    reflexivity. }
  rewrite value. unfold reduced_columns. cbn [limbs_value].
  apply (telescoped_columns _ (2 ^ top_limb_bits) _ _ _ _ _ _ _ _ _ _
    (column_carry columns 1) (column_carry columns 2) (column_carry columns 3) (column_carry columns 4)
    (column_carry columns 5) (column_carry columns 6) (column_carry columns 7) (column_carry columns 8)
    (column_rest columns 0));
    [exact weight_of_bit_521 | lia ..].
Qed.

(* The number is the same modulo p. *)
Theorem reduced_columns_congruent : forall columns,
  Z.of_nat (length columns) = limb_count ->
  is_congruent field_prime (limbs_value (reduced_columns columns)) (limbs_value columns).
Proof.
  intros columns has_nine. unfold is_congruent.
  rewrite <- (limbs_value_reduced_columns columns has_nine).
  symmetry. apply Z.mod_add. discriminate.
Qed.

(* ---- Bounds ---- *)

(* The bound of a column of a product of tight elements. *)
Definition column_bound : Z := 2 ^ 123.

Definition columns_fit (columns : list Z) : Prop :=
  forall place, 0 <= nth place columns 0 < column_bound.

(* A carry stays far below a 128-bit word. *)
Lemma column_carry_fits : forall columns, columns_fit columns ->
  forall place, 0 <= column_carry columns place < 2 ^ 66.
Proof.
  intros columns fit place. induction place as [|below carry_fits]; cbn [column_carry]; [lia|].
  specialize (fit below). unfold column_bound in fit. change (2 ^ limb_bits) with (2 ^ 58).
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma full_column_fits : forall columns, columns_fit columns ->
  forall place, 0 <= full_column columns place < 2 ^ 124.
Proof.
  intros columns fit place. pose proof (column_carry_fits columns fit place) as carry_fits.
  specialize (fit place). unfold column_bound in fit. unfold full_column. lia.
Qed.

Lemma column_rest_fits : forall columns place, 0 <= column_rest columns place < 2 ^ 58.
Proof. intros. apply Z.mod_pos_bound. reflexivity. Qed.

(* What comes back to the lowest limb. *)
Lemma wrapped_column_fits : forall columns, columns_fit columns ->
  0 <= wrapped_column columns < 2 ^ 68.
Proof.
  intros columns fit. pose proof (full_column_fits columns fit 8) as top_fits.
  pose proof (column_rest_fits columns 0). unfold wrapped_column.
  change (2 ^ top_limb_bits) with (2 ^ 57).
  assert (0 <= full_column columns 8 / 2 ^ 57 < 2 ^ 67).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  lia.
Qed.

(* The limbs are tight. *)
Theorem reduced_columns_tight : forall columns, columns_fit columns ->
  is_tight (reduced_columns columns).
Proof.
  intros columns fit. pose proof (wrapped_column_fits columns fit) as wrapped_fits.
  assert (carry_fits : 0 <= wrapped_column columns / 2 ^ limb_bits < 2 ^ 10).
  { change (2 ^ limb_bits) with (2 ^ 58).
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (lowest_fits : 0 <= wrapped_column columns mod 2 ^ limb_bits < 2 ^ 58)
    by (apply Z.mod_pos_bound; reflexivity).
  assert (top_fits : 0 <= full_column columns 8 mod 2 ^ top_limb_bits < 2 ^ 57)
    by (apply Z.mod_pos_bound; reflexivity).
  split; [reflexivity|]. intros place is_place. unfold limb_count in is_place.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
          place = 7 \/ place = 8) as cases by lia.
  destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]].
  - change (0 <= wrapped_column columns mod 2 ^ limb_bits < 2 ^ 59). lia.
  - change (0 <= column_rest columns 1 + wrapped_column columns / 2 ^ limb_bits < 2 ^ 59).
    pose proof (column_rest_fits columns 1). lia.
  - change (0 <= column_rest columns 2 < 2 ^ 59). pose proof (column_rest_fits columns 2). lia.
  - change (0 <= column_rest columns 3 < 2 ^ 59). pose proof (column_rest_fits columns 3). lia.
  - change (0 <= column_rest columns 4 < 2 ^ 59). pose proof (column_rest_fits columns 4). lia.
  - change (0 <= column_rest columns 5 < 2 ^ 59). pose proof (column_rest_fits columns 5). lia.
  - change (0 <= column_rest columns 6 < 2 ^ 59). pose proof (column_rest_fits columns 6). lia.
  - change (0 <= column_rest columns 7 < 2 ^ 59). pose proof (column_rest_fits columns 7). lia.
  - change (0 <= full_column columns 8 mod 2 ^ top_limb_bits < 2 ^ 58). lia.
Qed.
