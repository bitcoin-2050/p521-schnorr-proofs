(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The steps of a product and of a square in C: a column is summed product by product in a number of 128
   bits, then it goes into the carry, which gives a limb and keeps the rest for the next column. Here are
   `p521_take_limb` of src/field.h, and what `FieldMul.v` and `FieldSquare.v` call for each line of the code. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks ColumnCarry Program Specs Int128.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments column_carry : simpl never.

Lemma body_take_limb : semax_body Vprog Gprog f_p521_take_limb take_limb_spec.
Proof.
  start_function.
  forward_call (carry, sh, value).
  forward.
  forward_call (carry, sh, value, limb_bits).
  forward.
  entailer!. now rewrite <- and64_repr, low_bits by lia.
Qed.

(* A left shift by one bit doubles, and by two bits multiplies by four. *)
Lemma double_word : forall word,
  Int64.shl (Int64.repr word) (Int64.repr (Int.unsigned (Int.repr 1))) = Int64.repr (2 * word).
Proof.
  intros word. change (Int.unsigned (Int.repr 1)) with 1.
  rewrite shl_is_product by lia. f_equal. lia.
Qed.

Lemma four_times_word : forall word,
  Int64.shl (Int64.repr word) (Int64.repr (Int.unsigned (Int.repr 2))) = Int64.repr (4 * word).
Proof.
  intros word. change (Int.unsigned (Int.repr 2)) with 2.
  rewrite shl_is_product by lia. f_equal. lia.
Qed.

(* A column that has received the carry of the ones below. *)
Lemma carry_and_column : forall numbers place,
  column_carry numbers place + nth place numbers 0 = full_column numbers place.
Proof. intros numbers place. apply Z.add_comm. Qed.

(* What `take_limb` gives of a column, and what it keeps, by their names. *)
Lemma limb_of_column : forall numbers place,
  full_column numbers place mod 2 ^ 58 = column_rest numbers place.
Proof. reflexivity. Qed.

Lemma carry_of_column : forall numbers place,
  full_column numbers place / 2 ^ 58 = column_carry numbers (S place).
Proof. reflexivity. Qed.

Lemma top_goes_back : forall numbers,
  full_column numbers 8 / 2 ^ 57 + column_rest numbers 0 = wrapped_column numbers.
Proof. reflexivity. Qed.

Lemma column_is_natural : forall numbers place, columns_fit numbers -> 0 <= nth place numbers 0 < 2 ^ 128.
Proof. intros numbers place fit. specialize (fit place). unfold column_bound in fit. lia. Qed.

(* The conditions of a call: the sum so far is not negative, and the two factors fit in a word. *)
Ltac product_conditions :=
  unfold fits_word; repeat split; try lia;
  repeat (apply Z.add_nonneg_nonneg || apply Z.mul_nonneg_nonneg); lia.

Ltac call_conditions := match goal with |- semax _ _ _ _ => idtac | |- _ => product_conditions end.

(* The column starts again at zero. *)
Ltac clear_column column := forward_call (column, Tsh, 0); call_conditions.

(* Adds one product to the column, whatever it holds already. *)
Ltac add_product column left right :=
  match goal with
  | |- context [data_at Tsh uint128_type (uint128 ?value) column] =>
      forward_call (column, Tsh, value, left, right)
  end; call_conditions.

(* The column is summed: it goes into the carry. `are_whole` says of each place that the sum there is the column. It
   is kept under its quantifier, and each bound is dropped once it has served: the calls look at the whole context. *)
Ltac carry_column carry column numbers fit place are_whole :=
  let is_whole := fresh "is_whole" in
  let carry_fits := fresh "carry_fits" in
  let column_fits := fresh "column_fits" in
  pose proof (are_whole place) as is_whole; cbn [nth] in is_whole; rewrite is_whole; clear is_whole;
  pose proof (column_carry_fits numbers fit place) as carry_fits;
  pose proof (column_is_natural numbers place fit) as column_fits;
  forward_call (carry, column, Tsh, Tsh, column_carry numbers place, nth place numbers 0);
  clear carry_fits column_fits;
  rewrite carry_and_column.

(* Takes a limb out of the carry. The call and the assignment of its result are two steps: in one, Rocq compares the
   names of the results, `result_0`, `result_1` and so on, in a way that never ends. *)
Ltac take_limb carry value limb_bits :=
  rewrite <- seq_assoc;
  forward_call (carry, Tsh, value, limb_bits);
  try lia;
  forward.

(* A column goes into the carry, a limb comes out, and what is left is the carry of the next column. *)
Ltac take_column carry column numbers fit place are_whole :=
  carry_column carry column numbers fit place are_whole;
  let full_fits := fresh "full_fits" in
  pose proof (full_column_fits numbers fit place) as full_fits;
  take_limb carry (full_column numbers place) 58;
  clear full_fits;
  rewrite limb_of_column, carry_of_column;
  deadvars!.

(* The last column gives a limb of 57 bits. What is above goes back to the lowest limb, and what this one cannot
   hold goes to the second one. *)
Ltac finish_carry carry column numbers fit are_whole :=
  carry_column carry column numbers fit 8%nat are_whole;
  pose proof (full_column_fits numbers fit 8);
  take_limb carry (full_column numbers 8) 57;
  pose proof (column_rest_fits numbers 0);
  pose proof (wrapped_column_fits numbers fit);
  assert (0 <= full_column numbers 8 / 2 ^ 57) by (apply Z.div_pos; lia);
  forward_call (carry, Tsh, full_column numbers 8 / 2 ^ 57, column_rest numbers 0);
  try (unfold fits_word; lia);
  rewrite top_goes_back;
  take_limb carry (wrapped_column numbers) 58;
  forward_call (carry, Tsh, wrapped_column numbers / 2 ^ 58);
  forward; rewrite ?add64_repr.
