(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The square of the field in C, and the square repeated, from src/field.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass ColumnCarry ProductValues SquareValues Program Operands Specs
  Int128 Columns FieldMul.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.
(* A carry stays a carry: opened, it would bring back every column below it. *)
Local Opaque column_carry full_column column_rest wrapped_column.

Lemma tight_limbs_are_words : forall limbs, is_tight limbs -> nine_words limbs.
Proof.
  intros limbs is_tight_element. destruct (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  split; [assumption|]. intros place is_place. specialize (limbs_fit place is_place). lia.
Qed.

Lemma product_is_square : forall limbs result,
  is_field_product limbs limbs result -> is_field_power 2 limbs result.
Proof.
  intros limbs result [is_tight_result is_product]. split; [assumption|].
  unfold is_congruent in *. now rewrite Z.pow_2_r.
Qed.

(* The nine sums, as the calls leave them. *)
Lemma sums_are_square_columns : forall l0 l1 l2 l3 l4 l5 l6 l7 l8 place,
  nth place
    [ 0 + l0 * l0 + 4 * l1 * l8 + 4 * l2 * l7 + 4 * l3 * l6 + 4 * l4 * l5;
      0 + 2 * l0 * l1 + 4 * l2 * l8 + 4 * l3 * l7 + 4 * l4 * l6 + 2 * l5 * l5;
      0 + 2 * l0 * l2 + l1 * l1 + 4 * l3 * l8 + 4 * l4 * l7 + 4 * l5 * l6;
      0 + 2 * l0 * l3 + 2 * l1 * l2 + 4 * l4 * l8 + 4 * l5 * l7 + 2 * l6 * l6;
      0 + 2 * l0 * l4 + 2 * l1 * l3 + l2 * l2 + 4 * l5 * l8 + 4 * l6 * l7;
      0 + 2 * l0 * l5 + 2 * l1 * l4 + 2 * l2 * l3 + 4 * l6 * l8 + 2 * l7 * l7;
      0 + 2 * l0 * l6 + 2 * l1 * l5 + 2 * l2 * l4 + l3 * l3 + 4 * l7 * l8;
      0 + 2 * l0 * l7 + 2 * l1 * l6 + 2 * l2 * l5 + 2 * l3 * l4 + 2 * l8 * l8;
      0 + 2 * l0 * l8 + 2 * l1 * l7 + 2 * l2 * l6 + 2 * l3 * l5 + l4 * l4 ] 0
  = nth place (square_columns [l0; l1; l2; l3; l4; l5; l6; l7; l8]) 0.
Proof. reflexivity. Qed.

(* 45 products, line by line as the code writes them. This proof takes a few minutes: each line is a call. *)
Lemma body_field_square_inlined :
  semax_body Vprog Gprog f_p521_field_square_inlined field_square_inlined_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into is_tight_element.
  pose proof (proj1 is_tight_element) as has_nine.
  assert (is_square : is_field_power 2 limbs (reduced_columns (square_columns limbs))).
  { rewrite square_columns_are_product_columns by assumption.
    now apply product_is_square, reduced_columns_are_the_product. }
  assert (fit : columns_fit (square_columns limbs)).
  { rewrite square_columns_are_product_columns by assumption.
    apply product_columns_fit; auto using tight_limbs_all_fit. }
  destruct (tight_limbs_fit limbs is_tight_element) as [_ limbs_fit].
  pose proof (reading_share_alone_is_readable _ square_share _ _ ltac:(assumption) is_placed) as is_readable.
  rewrite operand_can_be_read by exact is_placed. Intros.
  set (element_share := reading_share_alone layout square_share) in *.
  destruct (nine_numbers limbs has_nine) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
  assert (l0_fits : 0 <= l0 < 2 ^ 59) by exact (limbs_fit 0 ltac:(lia)).
  assert (l1_fits : 0 <= l1 < 2 ^ 59) by exact (limbs_fit 1 ltac:(lia)).
  assert (l2_fits : 0 <= l2 < 2 ^ 59) by exact (limbs_fit 2 ltac:(lia)).
  assert (l3_fits : 0 <= l3 < 2 ^ 59) by exact (limbs_fit 3 ltac:(lia)).
  assert (l4_fits : 0 <= l4 < 2 ^ 59) by exact (limbs_fit 4 ltac:(lia)).
  assert (l5_fits : 0 <= l5 < 2 ^ 59) by exact (limbs_fit 5 ltac:(lia)).
  assert (l6_fits : 0 <= l6 < 2 ^ 59) by exact (limbs_fit 6 ltac:(lia)).
  assert (l7_fits : 0 <= l7 < 2 ^ 59) by exact (limbs_fit 7 ltac:(lia)).
  assert (l8_fits : 0 <= l8 < 2 ^ 59) by exact (limbs_fit 8 ltac:(lia)).
  clear limbs_fit.
  pose proof (sums_are_square_columns l0 l1 l2 l3 l4 l5 l6 l7 l8) as are_whole.
  do 9 forward.
  subst element_share.
  sep_apply (result_alone_can_be_written layout square_share square element
    [l0; l1; l2; l3; l4; l5; l6; l7; l8] is_placed). Intros.
  remember (square_columns [l0; l1; l2; l3; l4; l5; l6; l7; l8]) as numbers eqn:are_columns. clear are_columns.
  do 15 forward. rewrite !double_word, !four_times_word. deadvars!.
  clear_column v_carry.
  change (uint128 0) with (uint128 (column_carry numbers 0)).
  clear_column v_column.
  add_product v_column l0 l0.
  add_product v_column (4 * l1) l8.
  add_product v_column (4 * l2) l7.
  add_product v_column (4 * l3) l6.
  add_product v_column (4 * l4) l5.
  take_column v_carry v_column numbers fit 0%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l1.
  add_product v_column (4 * l2) l8.
  add_product v_column (4 * l3) l7.
  add_product v_column (4 * l4) l6.
  add_product v_column (2 * l5) l5.
  take_column v_carry v_column numbers fit 1%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l2.
  add_product v_column l1 l1.
  add_product v_column (4 * l3) l8.
  add_product v_column (4 * l4) l7.
  add_product v_column (4 * l5) l6.
  take_column v_carry v_column numbers fit 2%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l3.
  add_product v_column (2 * l1) l2.
  add_product v_column (4 * l4) l8.
  add_product v_column (4 * l5) l7.
  add_product v_column (2 * l6) l6.
  take_column v_carry v_column numbers fit 3%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l4.
  add_product v_column (2 * l1) l3.
  add_product v_column l2 l2.
  add_product v_column (4 * l5) l8.
  add_product v_column (4 * l6) l7.
  take_column v_carry v_column numbers fit 4%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l5.
  add_product v_column (2 * l1) l4.
  add_product v_column (2 * l2) l3.
  add_product v_column (4 * l6) l8.
  add_product v_column (2 * l7) l7.
  take_column v_carry v_column numbers fit 5%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l6.
  add_product v_column (2 * l1) l5.
  add_product v_column (2 * l2) l4.
  add_product v_column l3 l3.
  add_product v_column (4 * l7) l8.
  take_column v_carry v_column numbers fit 6%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l7.
  add_product v_column (2 * l1) l6.
  add_product v_column (2 * l2) l5.
  add_product v_column (2 * l3) l4.
  add_product v_column (2 * l8) l8.
  take_column v_carry v_column numbers fit 7%nat are_whole.
  clear_column v_column.
  add_product v_column (2 * l0) l8.
  add_product v_column (2 * l1) l7.
  add_product v_column (2 * l2) l6.
  add_product v_column (2 * l3) l5.
  add_product v_column l4 l4.
  finish_carry v_carry v_column numbers fit are_whole.
  do 9 forward.
  Exists (reduced_columns numbers).
  entailer!.
Qed.

Lemma body_field_square : semax_body Vprog Gprog f_p521_field_square field_square_spec.
Proof.
  start_function.
  forward_call (layout, square, element, square_share, limbs).
  Intros result_limbs. Exists result_limbs. entailer!.
Qed.

(* Squaring a power doubles its exponent. *)
Lemma square_of_power : forall value power square exponent, 0 <= exponent ->
  is_congruent field_prime power (value ^ exponent) -> is_congruent field_prime square (power ^ 2) ->
  is_congruent field_prime square (value ^ (2 * exponent)).
Proof.
  unfold is_congruent. intros value power square exponent is_natural is_power is_square.
  rewrite is_square, !Z.pow_2_r, Z.mul_mod, is_power, <- Z.mul_mod by discriminate.
  rewrite <- Z.pow_add_r by lia. f_equal. f_equal. lia.
Qed.

Lemma body_field_square_repeatedly :
  semax_body Vprog Gprog f_p521_field_square_repeatedly field_square_repeatedly_spec.
Proof.
  start_function.
  rename H into is_tight_element. rename H0 into count_fits.
  forward_call (operand_apart element_share, v_running, element, Tsh, limbs); cbn [memory_before_alone kept_operand].
  { cancel. }
  { now apply tight_limbs_are_words. }
  forward_for_simple_bound count (EX squarings : Z,
    PROP ()
    LOCAL (temp _result result; temp _element element; temp _count (Vint (Int.repr count));
           lvar _running field_element_type v_running)
    SEP (EX running : list Z,
           !! is_field_power (2 ^ squarings) limbs running &&
           data_at Tsh field_element_type (words running) v_running;
         data_at_ result_share field_element_type result;
         data_at element_share field_element_type (words limbs) element))%assert.
  - Exists limbs. entailer!. split; [assumption|]. unfold is_congruent. now rewrite Z.pow_1_r.
  - Intros running. destruct H0 as [is_tight_running is_power].
    forward_call (in_place, v_running, v_running, Tsh, running).
    Intros squared. Exists squared. entailer!.
    destruct H0 as [is_tight_squared is_square]. split; [assumption|].
    rewrite Z.pow_add_r, Z.pow_1_r, Z.mul_comm by lia.
    apply (square_of_power _ (limbs_value running)); auto. apply Z.pow_nonneg. lia.
  - Intros running. destruct H as [is_tight_running is_power].
    forward_call (operand_apart Tsh, result, v_running, result_share, running); cbn [memory_before_alone kept_operand].
    { cancel. }
    { split; [cbn [placed_alone]; auto | now apply tight_limbs_are_words]. }
    assert_PROP (field_compatible field_element_type [] v_running) as running_is_compatible by entailer!.
    sep_apply (data_at_memory_block Tsh field_element_type (words running) v_running).
    forward_call (v_running, Tsh, sizeof field_element_type).
    sep_apply (data_at_memory_block Tsh (tarray tuchar (sizeof field_element_type))
      (Zrepeat (Vint Int.zero) (sizeof field_element_type)) v_running).
    change (sizeof (tarray tuchar (sizeof field_element_type))) with (sizeof field_element_type).
    rewrite memory_block_data_at_ by assumption.
    Exists running. entailer!. exact (conj is_tight_running is_power).
Qed.
