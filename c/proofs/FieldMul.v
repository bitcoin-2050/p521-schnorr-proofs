(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The product of the field in C, `p521_field_mul` of src/field.h, against the statement
   `is_field_product`. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass ColumnCarry ProductValues Program Operands Specs Int128
  Columns.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.
(* A carry stays a carry: opened, it would bring back every column below it. *)
Local Opaque column_carry full_column column_rest wrapped_column.

(* ---- Whole numbers ---- *)

Lemma tight_limbs_all_fit : forall limbs, is_tight limbs -> Forall limb_fits limbs.
Proof.
  intros limbs is_tight_element. destruct (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  apply Forall_Znth. intros place is_place. apply limbs_fit. lia.
Qed.

(* The function computes the product of the statement. *)
Theorem reduced_columns_are_the_product : forall left right, is_tight left -> is_tight right ->
  is_field_product left right (reduced_columns (product_columns left right)).
Proof.
  intros left right left_is_tight right_is_tight.
  pose proof (proj1 left_is_tight) as left_nine. pose proof (proj1 right_is_tight) as right_nine.
  assert (columns_nine : Z.of_nat (length (product_columns left right)) = limb_count).
  { destruct (nine_numbers left left_nine) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
    destruct (nine_numbers right right_nine) as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & ->).
    reflexivity. }
  split.
  - apply reduced_columns_tight, product_columns_fit; auto using tight_limbs_all_fit.
  - unfold is_congruent. rewrite (reduced_columns_congruent _ columns_nine).
    rewrite <- (limbs_value_product_columns left right left_nine right_nine).
    symmetry. apply Z.mod_add. discriminate.
Qed.

(* ---- The code ---- *)

(* The nine sums, as the calls leave them. *)
Lemma sums_are_columns : forall l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 place,
  nth place
    [ 0 + l0 * r0 + l1 * (2 * r8) + l2 * (2 * r7) + l3 * (2 * r6) + l4 * (2 * r5) + l5 * (2 * r4) + l6 * (2 * r3) + l7 * (2 * r2) + l8 * (2 * r1);
      0 + l0 * r1 + l1 * r0 + l2 * (2 * r8) + l3 * (2 * r7) + l4 * (2 * r6) + l5 * (2 * r5) + l6 * (2 * r4) + l7 * (2 * r3) + l8 * (2 * r2);
      0 + l0 * r2 + l1 * r1 + l2 * r0 + l3 * (2 * r8) + l4 * (2 * r7) + l5 * (2 * r6) + l6 * (2 * r5) + l7 * (2 * r4) + l8 * (2 * r3);
      0 + l0 * r3 + l1 * r2 + l2 * r1 + l3 * r0 + l4 * (2 * r8) + l5 * (2 * r7) + l6 * (2 * r6) + l7 * (2 * r5) + l8 * (2 * r4);
      0 + l0 * r4 + l1 * r3 + l2 * r2 + l3 * r1 + l4 * r0 + l5 * (2 * r8) + l6 * (2 * r7) + l7 * (2 * r6) + l8 * (2 * r5);
      0 + l0 * r5 + l1 * r4 + l2 * r3 + l3 * r2 + l4 * r1 + l5 * r0 + l6 * (2 * r8) + l7 * (2 * r7) + l8 * (2 * r6);
      0 + l0 * r6 + l1 * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * r1 + l6 * r0 + l7 * (2 * r8) + l8 * (2 * r7);
      0 + l0 * r7 + l1 * r6 + l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2 + l6 * r1 + l7 * r0 + l8 * (2 * r8);
      0 + l0 * r8 + l1 * r7 + l2 * r6 + l3 * r5 + l4 * r4 + l5 * r3 + l6 * r2 + l7 * r1 + l8 * r0 ] 0
  = nth place (product_columns [l0; l1; l2; l3; l4; l5; l6; l7; l8] [r0; r1; r2; r3; r4; r5; r6; r7; r8]) 0.
Proof. reflexivity. Qed.

(* 81 products, line by line as the code writes them. This proof takes a few minutes: each line is a call. *)
Lemma body_field_mul : semax_body Vprog Gprog f_p521_field_mul field_mul_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into left_is_tight. rename H1 into right_is_tight.
  pose proof (reduced_columns_are_the_product left_limbs right_limbs left_is_tight right_is_tight) as is_product.
  assert (fit : columns_fit (product_columns left_limbs right_limbs)).
  { apply product_columns_fit; auto using tight_limbs_all_fit; [exact (proj1 left_is_tight) | exact (proj1 right_is_tight)]. }
  destruct (tight_limbs_fit left_limbs left_is_tight) as [_ left_fits].
  destruct (tight_limbs_fit right_limbs right_is_tight) as [_ right_fits].
  destruct (reading_shares_are_readable _ product_share _ _ _ _ _ ltac:(assumption) is_placed)
    as [left_is_readable right_is_readable].
  rewrite operands_can_be_read by exact is_placed. Intros.
  set (left_share := reading_share_of_left layout product_share) in *.
  set (right_share := reading_share_of_right layout product_share) in *.
  destruct (nine_numbers left_limbs (proj1 left_is_tight)) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
  destruct (nine_numbers right_limbs (proj1 right_is_tight)) as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & ->).
  assert (l0_fits : 0 <= l0 < 2 ^ 59) by exact (left_fits 0 ltac:(lia)).
  assert (l1_fits : 0 <= l1 < 2 ^ 59) by exact (left_fits 1 ltac:(lia)).
  assert (l2_fits : 0 <= l2 < 2 ^ 59) by exact (left_fits 2 ltac:(lia)).
  assert (l3_fits : 0 <= l3 < 2 ^ 59) by exact (left_fits 3 ltac:(lia)).
  assert (l4_fits : 0 <= l4 < 2 ^ 59) by exact (left_fits 4 ltac:(lia)).
  assert (l5_fits : 0 <= l5 < 2 ^ 59) by exact (left_fits 5 ltac:(lia)).
  assert (l6_fits : 0 <= l6 < 2 ^ 59) by exact (left_fits 6 ltac:(lia)).
  assert (l7_fits : 0 <= l7 < 2 ^ 59) by exact (left_fits 7 ltac:(lia)).
  assert (l8_fits : 0 <= l8 < 2 ^ 59) by exact (left_fits 8 ltac:(lia)).
  assert (r0_fits : 0 <= r0 < 2 ^ 59) by exact (right_fits 0 ltac:(lia)).
  assert (r1_fits : 0 <= r1 < 2 ^ 59) by exact (right_fits 1 ltac:(lia)).
  assert (r2_fits : 0 <= r2 < 2 ^ 59) by exact (right_fits 2 ltac:(lia)).
  assert (r3_fits : 0 <= r3 < 2 ^ 59) by exact (right_fits 3 ltac:(lia)).
  assert (r4_fits : 0 <= r4 < 2 ^ 59) by exact (right_fits 4 ltac:(lia)).
  assert (r5_fits : 0 <= r5 < 2 ^ 59) by exact (right_fits 5 ltac:(lia)).
  assert (r6_fits : 0 <= r6 < 2 ^ 59) by exact (right_fits 6 ltac:(lia)).
  assert (r7_fits : 0 <= r7 < 2 ^ 59) by exact (right_fits 7 ltac:(lia)).
  assert (r8_fits : 0 <= r8 < 2 ^ 59) by exact (right_fits 8 ltac:(lia)).
  clear left_fits right_fits.
  pose proof (sums_are_columns l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8) as are_whole.
  do 18 forward.
  subst left_share right_share.
  sep_apply (result_can_be_written layout product_share product left right
    [l0; l1; l2; l3; l4; l5; l6; l7; l8] [r0; r1; r2; r3; r4; r5; r6; r7; r8] is_placed). Intros.
  remember (product_columns [l0; l1; l2; l3; l4; l5; l6; l7; l8] [r0; r1; r2; r3; r4; r5; r6; r7; r8]) as numbers
    eqn:are_columns. clear are_columns.
  do 8 forward. rewrite !double_word. deadvars!.
  clear_column v_carry.
  change (uint128 0) with (uint128 (column_carry numbers 0)).
  clear_column v_column.
  add_product v_column l0 r0.
  add_product v_column l1 (2 * r8).
  add_product v_column l2 (2 * r7).
  add_product v_column l3 (2 * r6).
  add_product v_column l4 (2 * r5).
  add_product v_column l5 (2 * r4).
  add_product v_column l6 (2 * r3).
  add_product v_column l7 (2 * r2).
  add_product v_column l8 (2 * r1).
  take_column v_carry v_column numbers fit 0%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r1.
  add_product v_column l1 r0.
  add_product v_column l2 (2 * r8).
  add_product v_column l3 (2 * r7).
  add_product v_column l4 (2 * r6).
  add_product v_column l5 (2 * r5).
  add_product v_column l6 (2 * r4).
  add_product v_column l7 (2 * r3).
  add_product v_column l8 (2 * r2).
  take_column v_carry v_column numbers fit 1%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r2.
  add_product v_column l1 r1.
  add_product v_column l2 r0.
  add_product v_column l3 (2 * r8).
  add_product v_column l4 (2 * r7).
  add_product v_column l5 (2 * r6).
  add_product v_column l6 (2 * r5).
  add_product v_column l7 (2 * r4).
  add_product v_column l8 (2 * r3).
  take_column v_carry v_column numbers fit 2%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r3.
  add_product v_column l1 r2.
  add_product v_column l2 r1.
  add_product v_column l3 r0.
  add_product v_column l4 (2 * r8).
  add_product v_column l5 (2 * r7).
  add_product v_column l6 (2 * r6).
  add_product v_column l7 (2 * r5).
  add_product v_column l8 (2 * r4).
  take_column v_carry v_column numbers fit 3%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r4.
  add_product v_column l1 r3.
  add_product v_column l2 r2.
  add_product v_column l3 r1.
  add_product v_column l4 r0.
  add_product v_column l5 (2 * r8).
  add_product v_column l6 (2 * r7).
  add_product v_column l7 (2 * r6).
  add_product v_column l8 (2 * r5).
  take_column v_carry v_column numbers fit 4%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r5.
  add_product v_column l1 r4.
  add_product v_column l2 r3.
  add_product v_column l3 r2.
  add_product v_column l4 r1.
  add_product v_column l5 r0.
  add_product v_column l6 (2 * r8).
  add_product v_column l7 (2 * r7).
  add_product v_column l8 (2 * r6).
  take_column v_carry v_column numbers fit 5%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r6.
  add_product v_column l1 r5.
  add_product v_column l2 r4.
  add_product v_column l3 r3.
  add_product v_column l4 r2.
  add_product v_column l5 r1.
  add_product v_column l6 r0.
  add_product v_column l7 (2 * r8).
  add_product v_column l8 (2 * r7).
  take_column v_carry v_column numbers fit 6%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r7.
  add_product v_column l1 r6.
  add_product v_column l2 r5.
  add_product v_column l3 r4.
  add_product v_column l4 r3.
  add_product v_column l5 r2.
  add_product v_column l6 r1.
  add_product v_column l7 r0.
  add_product v_column l8 (2 * r8).
  take_column v_carry v_column numbers fit 7%nat are_whole.
  clear_column v_column.
  add_product v_column l0 r8.
  add_product v_column l1 r7.
  add_product v_column l2 r6.
  add_product v_column l3 r5.
  add_product v_column l4 r4.
  add_product v_column l5 r3.
  add_product v_column l6 r2.
  add_product v_column l7 r1.
  add_product v_column l8 r0.
  finish_carry v_carry v_column numbers fit are_whole.
  do 9 forward.
  Exists (reduced_columns numbers).
  entailer!.
Qed.
