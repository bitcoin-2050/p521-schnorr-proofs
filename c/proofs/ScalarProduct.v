(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The reduction of a wide number modulo n, the reading of bytes modulo n and the product of two scalars, from
   src/scalar.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program MemoryValues Operands PointMemory Specs CanonicalForm FieldBytes
  ScalarSpecs ScalarReading ScalarArithmeticSpecs ScalarArithmetic ArrayParts WideValues WideProducts WideColumns.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.
Local Opaque limbs_of_number.

(* ---- The three folds ---- *)

Definition folded_times (count value : Z) : Z := Nat.iter (Z.to_nat count) folded value.

Lemma folded_once_more : forall count value, 0 <= count ->
  folded (folded_times count value) = folded_times (count + 1) value.
Proof. intros. unfold folded_times. rewrite Z2Nat.inj_add, Nat.add_1_r by lia. reflexivity. Qed.

Lemma folded_times_fits : forall count value, 0 <= value < wide_bound -> 0 <= folded_times count value < wide_bound.
Proof.
  intros count value is_wide. unfold folded_times.
  induction (Z.to_nat count) as [|smaller IH]; [exact is_wide | exact (folded_fits _ IH)].
Qed.

Lemma three_folds_value : forall value, 0 <= value < wide_bound ->
  0 <= folded_times 3 value < 2 * group_order /\ folded_times 3 value mod group_order = value mod group_order.
Proof.
  intros value is_wide. change (folded_times 3 value) with (folded (folded (folded value))).
  split; [now apply three_folds_fit | now rewrite !folded_is_congruent].
Qed.

(* A number below 2 n fits in its nine first limbs. *)
Lemma eighteen_limbs_of_short : forall value, 0 <= value < 2 ^ 522 ->
  words (limbs_of_number 18 value) = words (limbs_of_number 9 value) ++ Zrepeat (Vlong Int64.zero) 9.
Proof.
  intros value is_short. unfold words.
  replace (Zrepeat (Vlong Int64.zero) 9) with (map (fun number => Vlong (Int64.repr number)) (Zrepeat 0 9))
    by reflexivity.
  rewrite <- map_app. f_equal.
  apply Znth_eq_ext; [rewrite Zlength_app, !Zlength_limbs_of_number, Zlength_Zrepeat; lia|].
  rewrite Zlength_limbs_of_number by lia. intros place is_place. rewrite Znth_limbs_of_number by lia.
  destruct (Z_lt_dec place 9).
  - rewrite app_Znth1 by (rewrite Zlength_limbs_of_number; lia). now rewrite Znth_limbs_of_number by lia.
  - rewrite app_Znth2, Zlength_limbs_of_number by (rewrite ?Zlength_limbs_of_number; lia).
    rewrite Znth_Zrepeat by lia.
    assert (2 ^ 522 <= 2 ^ (limb_bits * place)) by (apply Z.pow_le_mono_r; unfold limb_bits; lia).
    now rewrite Z.div_small by lia.
Qed.

Lemma body_scalar_reduce_wide :
  semax_body Vprog Gprog f_p521_scalar_reduce_wide scalar_reduce_wide_spec.
Proof.
  start_function. rename H into is_wide.
  assert_PROP (field_compatible scalar_type [] scalar /\ field_compatible (tarray tulong 18) [] wide) as are_compatible
    by entailer!.
  destruct are_compatible as [scalar_is_compatible wide_is_compatible].
  forward_for_simple_bound 3 (EX count : Z,
    PROP ()
    LOCAL (temp _scalar scalar; temp _wide wide; gvars gv)
    SEP (data_at_ scalar_share scalar_type scalar; wide_at wide_share (folded_times count value) wide; order_limbs gv;
         complement_limbs gv))%assert.
  { entailer!. }
  { forward_call (wide, wide_share, folded_times i value, gv).
    { now apply folded_times_fits. }
    rewrite folded_once_more by lia. entailer!. }
  destruct (three_folds_value value is_wide) as [is_short is_congruent].
  pose proof order_is_short.
  rewrite eighteen_limbs_of_short by lia.
  assert (nine_words : Zlength (words (limbs_of_number 9 (folded_times 3 value))) = 9)
    by (unfold words; rewrite Zlength_map; apply nine_limbs_of).
  rewrite (split2_data_at_Tarray_app 9 18 wide_share tulong _ _ wide nine_words) by reflexivity.
  rewrite empty_scalar_is_empty_limbs by assumption.
  Intros.
  forward_call (operand_apart wide_share, scalar, wide, scalar_share, limbs_of_number 9 (folded_times 3 value), 9);
    close_scalar_call; cbn [kept_value].
  forward_call (scalar, scalar_share, folded_times 3 value, gv).
  rewrite is_congruent.
  gather_SEP (data_at wide_share (tarray tulong 9) _ wide) (data_at wide_share (tarray tulong (18 - 9)) _ _).
  rewrite <- (split2_data_at_Tarray_app 9 18 wide_share tulong _ _ wide nine_words) by reflexivity.
  wipe_shared_array wide_share (tarray tulong 18) wide
    (words (limbs_of_number 9 (folded_times 3 value)) ++ Zrepeat (Vlong Int64.zero) 9).
  rewrite <- (scalar_is_its_limbs scalar_share) by assumption. entailer!.
Qed.

(* ---- Bytes modulo n ---- *)

Lemma body_scalar_from_bytes_reduced :
  semax_body Vprog Gprog f_p521_scalar_from_bytes_reduced scalar_from_bytes_reduced_spec.
Proof.
  start_function. rename H into is_short. rename H0 into are_bytes.
  assert (is_wide : 0 <= big_endian_value bytes < wide_bound).
  { pose proof (big_endian_value_fits bytes are_bytes). pose proof (Zlength_nonneg bytes).
    assert (2 ^ (8 * Zlength bytes) <= wide_bound) by (apply Z.pow_le_mono_r; lia). lia. }
  forward_call (v_wide, address, Tsh, bytes_share, 18, bytes).
  forward_call (scalar, v_wide, scalar_share, Tsh, big_endian_value bytes, gv).
  entailer!.
Qed.

(* ---- The product ---- *)

Definition no_columns : list Z := Zrepeat 0 18.

Lemma no_columns_length : Zlength no_columns = 18.
Proof. reflexivity. Qed.

Lemma Znth_no_columns : forall place, 0 <= place < 18 -> Znth place no_columns = 0.
Proof. intros. now apply Znth_Zrepeat. Qed.

Lemma columns_of_product_start : forall left right, columns_so_far 0 left right 0 0 no_columns.
Proof.
  intros. apply columns_at_start; [reflexivity | reflexivity |].
  apply Forall_Znth. rewrite no_columns_length. intros place is_place. rewrite Znth_no_columns by lia. lia.
Qed.

(* A product of two scalars fits in the wide number. *)
Lemma product_is_wide : forall left right, is_scalar left -> is_scalar right -> 0 <= left * right < wide_bound.
Proof. intros left right is_left is_right. unfold is_scalar, wide_bound in *. pose proof order_is_short. nia. Qed.

(* One turn of the inner loop, once the placement is known: two limbs are read, and their product goes to its column. *)
Ltac one_product_of_the_scalars left_value right_value row place numbers v_columns has_all numbers_so_far :=
  Intros; do 2 (forward; rewrite scalar_word by lia; [entailer!|]);
  sep_apply (one_column_apart Tsh numbers (row + place) v_columns has_all ltac:(lia)); Intros;
  forward_call (column_at (row + place) v_columns, Tsh, Znth (row + place) numbers,
    Znth row (limbs_of_number 9 left_value), Znth place (limbs_of_number 9 right_value));
  [ pose proof (column_is_natural _ _ _ _ _ numbers (row + place) numbers_so_far ltac:(lia)); unfold fits_word; lia |];
  sep_apply (one_column_back Tsh numbers (row + place)
    (Znth (row + place) numbers + Znth row (limbs_of_number 9 left_value) * Znth place (limbs_of_number 9 right_value))
    v_columns has_all ltac:(lia));
  Exists (upd_Znth (row + place) numbers
    (Znth (row + place) numbers
     + Znth row (limbs_of_number 9 left_value) * Znth place (limbs_of_number 9 right_value)));
  entailer!; apply columns_with_product; try assumption; lia.

(* Once the operands are read, the place of the result may be written, even over one of them. *)
Lemma result_may_be_written : forall layout product_share product left right left_value right_value,
  values_before scalar_type layout product_share product left right (scalar_words left_value) (scalar_words right_value)
  |-- data_at_ product_share scalar_type product *
      kept_values scalar_type layout left right (scalar_words left_value) (scalar_words right_value).
Proof. intros. destruct layout; cbn [values_before kept_values]; cancel. Qed.

Lemma body_scalar_mul : semax_body Vprog Gprog f_p521_scalar_mul scalar_mul_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into is_left. rename H1 into is_right.
  pose proof (nine_limbs_of left_value) as left_length. pose proof (nine_limbs_of right_value) as right_length.
  assert (left_fits : are_limbs (limbs_of_number 9 left_value))
    by exact (proj2 (limbs_of_number_fit 9 left_value ltac:(lia))).
  assert (right_fits : are_limbs (limbs_of_number 9 right_value))
    by exact (proj2 (limbs_of_number_fit 9 right_value ltac:(lia))).
  forward_for_simple_bound 18 (EX place : Z,
    PROP ()
    LOCAL (temp _product product; temp _left left; temp _right right; lvar _wide (tarray tulong 18) v_wide;
           lvar _columns (tarray uint128_type 18) v_columns; gvars gv)
    SEP (set_columns_at Tsh no_columns place v_columns; data_at_ Tsh (tarray tulong 18) v_wide;
         values_before scalar_type layout product_share product left right (scalar_words left_value)
           (scalar_words right_value);
         order_limbs gv; complement_limbs gv))%assert.
  { rewrite <- no_column_set. entailer!. }
  { rename i into place. rename H into is_place.
    assert_PROP (field_compatible (tarray uint128_type 18) [] v_columns) as is_compatible
      by (sep_apply set_columns_are_compatible; entailer!).
    sep_apply (empty_column_apart Tsh no_columns place v_columns is_place). Intros.
    forward_call (column_at place v_columns, Tsh, 0).
    { unfold fits_word. lia. }
    rewrite <- (Znth_no_columns place is_place) at 1.
    sep_apply (set_column_back Tsh no_columns place v_columns no_columns_length is_place). entailer!. }
  rewrite every_column_set by apply no_columns_length.
  assert_PROP (field_compatible (tarray uint128_type 18) [] v_columns) as is_compatible
    by (sep_apply columns_are_compatible; entailer!).
  forward_for_simple_bound 9 (EX row : Z, EX numbers : list Z,
    PROP (columns_so_far 0 (limbs_of_number 9 left_value) (limbs_of_number 9 right_value) row 0 numbers)
    LOCAL (temp _product product; temp _left left; temp _right right; lvar _wide (tarray tulong 18) v_wide;
           lvar _columns (tarray uint128_type 18) v_columns; gvars gv)
    SEP (columns_at Tsh numbers v_columns; data_at_ Tsh (tarray tulong 18) v_wide;
         values_before scalar_type layout product_share product left right (scalar_words left_value)
           (scalar_words right_value);
         order_limbs gv; complement_limbs gv))%assert.
  { Exists no_columns. entailer!. apply columns_of_product_start. }
  { rename i into row. rename H into is_row. Intros. rename H into numbers_so_far.
    forward_for_simple_bound 9 (EX place : Z, EX numbers : list Z,
      PROP (columns_so_far 0 (limbs_of_number 9 left_value) (limbs_of_number 9 right_value) row place numbers)
      LOCAL (temp _i__1 (Vlong (Int64.repr row)); temp _product product; temp _left left; temp _right right;
             lvar _wide (tarray tulong 18) v_wide; lvar _columns (tarray uint128_type 18) v_columns; gvars gv)
      SEP (columns_at Tsh numbers v_columns; data_at_ Tsh (tarray tulong 18) v_wide;
           values_before scalar_type layout product_share product left right (scalar_words left_value)
             (scalar_words right_value);
           order_limbs gv; complement_limbs gv))%assert.
    { Exists numbers. entailer!. }
    { rename i into place. rename H into is_place. clear numbers numbers_so_far. rename numbers0 into numbers.
      Intros. rename H into numbers_so_far. pose proof numbers_so_far as (has_all & _ & _).
      pose proof (limb_of_limbs _ row left_fits ltac:(lia)) as left_limb_fits.
      pose proof (limb_of_limbs _ place right_fits ltac:(lia)) as right_limb_fits.
      destruct layout as [left_share right_share | operand_share | right_share | left_share |];
        cbn [placed_values values_before] in *.
      { destruct is_placed as [left_readable right_readable].
        one_product_of_the_scalars left_value right_value row place numbers v_columns has_all numbers_so_far. }
      { destruct is_placed as (operand_readable & same_address & same_value). subst right right_value.
        one_product_of_the_scalars left_value left_value row place numbers v_columns has_all numbers_so_far. }
      { destruct is_placed as [right_readable same_address]. subst left.
        one_product_of_the_scalars left_value right_value row place numbers v_columns has_all numbers_so_far. }
      { destruct is_placed as [left_readable same_address]. subst right.
        one_product_of_the_scalars left_value right_value row place numbers v_columns has_all numbers_so_far. }
      { destruct is_placed as (same_left & same_right & same_value). subst left right right_value.
        one_product_of_the_scalars left_value left_value row place numbers v_columns has_all numbers_so_far. } }
    Intros numbers_after_row. Exists numbers_after_row. entailer!. apply columns_with_row.
    { rewrite left_length. lia. }
    { rewrite right_length. assumption. } }
  Intros numbers. rename H into numbers_so_far.
  destruct (columns_at_end 0 (limbs_of_number 9 left_value) (limbs_of_number 9 right_value) numbers)
    as (has_all & is_value & all_fit).
  { rewrite left_length, right_length. lia. }
  { rewrite left_length. exact numbers_so_far. }
  rewrite !scalar_limbs_value, Z.add_0_l in is_value by assumption.
  forward_call (v_wide, v_columns, Tsh, Tsh, numbers). rewrite is_value.
  pose proof (product_is_wide left_value right_value is_left is_right) as is_wide.
  sep_apply result_may_be_written. Intros.
  forward_call (product, v_wide, product_share, Tsh, left_value * right_value, gv).
  entailer!.
Qed.
