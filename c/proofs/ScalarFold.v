(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* One fold of a wide number at bit 521, `p521_bits_from_521` and `p521_fold_at_bit_521` of src/scalar.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks Program Operands PointMemory Specs Int128 CanonicalForm
  FieldBytes KeccakValues ScalarSpecs ScalarReading ScalarArithmeticSpecs ScalarArithmetic ArrayParts WideValues
  WideProducts WideColumns.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.
Local Opaque limbs_of_number.

(* ---- The bits from 521 up ---- *)

(* The limb at a place of a number, whatever the place. *)
Definition limb_at (value place : Z) : Z := value / 2 ^ (limb_bits * place) mod 2 ^ limb_bits.

Lemma limb_at_fits : forall value place, 0 <= limb_at value place < 2 ^ 58.
Proof. intros. apply Z.mod_pos_bound. reflexivity. Qed.

Lemma lor_bit_and_double : forall bit doubled, 0 <= bit < 2 -> 0 <= doubled ->
  Z.lor bit (2 * doubled) = bit + 2 * doubled.
Proof.
  intros bit doubled is_bit is_natural. assert (bit = 0 \/ bit = 1) as [-> | ->] by lia.
  - apply Z.lor_0_l.
  - destruct doubled as [|positive|negative]; [reflexivity | reflexivity | lia].
Qed.

(* Bit 57 of a limb, and the 57 low bits of the next, make one limb of the high part. *)
Lemma limb_from_521 : forall value place, 0 <= value -> 0 <= place ->
  limb_at (value / 2 ^ 521) place
  = limb_at value (8 + place) / 2 ^ 57 + 2 * (limb_at value (9 + place) mod 2 ^ 57).
Proof.
  intros value place is_natural is_place. unfold limb_at, limb_bits.
  rewrite Z.div_div by (try apply Z.pow_pos_nonneg; try apply Z.pow_nonzero; lia).
  rewrite <- Z.pow_add_r by lia.
  replace (521 + 58 * place) with (58 * (8 + place) + 57) by lia.
  replace (58 * (9 + place)) with (58 * (8 + place) + 58) by lia.
  rewrite !Z.pow_add_r by lia. rewrite <- !Z.div_div by (try apply Z.pow_pos_nonneg; try apply Z.pow_nonzero; lia).
  set (rest := value / 2 ^ (58 * (8 + place))).
  assert (0 <= rest) by (apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]). clearbody rest.
  Z.to_euclidean_division_equations. lia.
Qed.

Lemma wide_word : forall value place, 0 <= place < 18 ->
  Znth place (words (limbs_of_number 18 value)) = Vlong (Int64.repr (limb_at value place)).
Proof.
  intros value place is_place. rewrite Znth_words by (rewrite Zlength_limbs_of_number; lia).
  now rewrite Znth_limbs_of_number by lia.
Qed.

Lemma word_from_521 : forall value place, 0 <= value -> 0 <= place ->
  Int64.or (Int64.shru (Int64.repr (limb_at value (8 + place))) (Int64.repr 57))
    (Int64.shl (Int64.and (Int64.repr (limb_at value (9 + place)))
                  (Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 57)) (Int64.repr 1))) (Int64.repr 1))
  = Int64.repr (limb_at (value / 2 ^ 521) place).
Proof.
  intros value place is_natural is_place.
  pose proof (limb_at_fits value (8 + place)). pose proof (limb_at_fits value (9 + place)).
  rewrite shift_right_word, top_mask, low_bits by (unfold top_limb_bits; lia).
  rewrite shl_is_product, or64_lanes by lia. rewrite limb_from_521 by lia. f_equal.
  change (2 ^ top_limb_bits) with (2 ^ 57). change (2 ^ 1) with 2. rewrite (Z.mul_comm _ 2).
  apply lor_bit_and_double.
  - split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
  - apply Z.mod_pos_bound. lia.
Qed.

Lemma body_bits_from_521 : semax_body Vprog Gprog f_p521_bits_from_521 bits_from_521_spec.
Proof.
  start_function. rename H into is_wide.
  forward_for_simple_bound 10 (EX place : Z,
    PROP ()
    LOCAL (temp _high high; temp _wide wide)
    SEP (data_at high_share (tarray tulong 10) (filled_up_to (limbs_of_number 10 (value / 2 ^ 521)) 10 place) high;
         wide_at wide_share value wide))%assert.
  - entailer!.
  - rename i into place. rename H into is_place.
    do 2 forward.
    change (Int64.repr (Int.unsigned (Int.sub (Int.repr 9) (Int.repr 1)))) with (Int64.repr 8).
    change (Int64.repr (Int.unsigned (Int.repr 1))) with (Int64.repr 1). rewrite !add64_repr.
    replace (8 + place + 1) with (9 + place) by lia.
    forward_if (
      PROP ()
      LOCAL (temp _t'1 (Vlong (Int64.repr (limb_at value (9 + place))));
             temp _lower_index (Vlong (Int64.repr (8 + place)));
             temp _i (Vlong (Int64.repr place)); temp _high high; temp _wide wide)
      SEP (data_at high_share (tarray tulong 10)
             (filled_up_to (limbs_of_number 10 (value / 2 ^ 521)) 10 place) high; wide_at wide_share value wide)).
    + change (Int.unsigned (Int.mul (Int.repr 2) (Int.repr 9))) with 18 in H.
      forward; [entailer!; rewrite wide_word by lia; exact I|]. rewrite wide_word by lia.
      forward. entailer!.
    + change (Int.unsigned (Int.mul (Int.repr 2) (Int.repr 9))) with 18 in H.
      forward. entailer!. do 2 f_equal. assert (place = 9) as -> by lia. unfold limb_at.
      rewrite Z.div_small by (change (2 ^ (limb_bits * (9 + 9))) with wide_bound; lia). reflexivity.
    + forward.
      forward; [entailer!; rewrite wide_word by lia; exact I|]. rewrite wide_word by lia.
      forward.
      match goal with |- context [upd_Znth place _ (Vlong ?word)] =>
        replace word with (Int64.repr (limb_at (value / 2 ^ 521) place)) by (symmetry; apply word_from_521; lia) end.
      replace (limb_at (value / 2 ^ 521) place) with (Znth place (limbs_of_number 10 (value / 2 ^ 521)))
        by (rewrite Znth_limbs_of_number by lia; reflexivity).
      rewrite filled_step by (rewrite ?Zlength_limbs_of_number; lia). entailer!.
  - rewrite filled_all by (rewrite Zlength_limbs_of_number; lia). entailer!.
Qed.

(* ---- The columns before the products ---- *)

(* The low bits of a wide number, limb by limb: the limbs below a place, and zero above. *)
Lemma low_limbs : forall value kept place, 0 <= value -> 0 <= place -> 0 <= kept ->
  limb_at (value mod 2 ^ (limb_bits * kept)) place = if place <? kept then limb_at value place else 0.
Proof.
  intros value kept place is_natural is_place is_kept. unfold limb_at.
  pose proof (unit_positive place is_place). pose proof (unit_positive kept is_kept). pose proof radix_positive.
  destruct (Z.ltb_spec place kept) as [is_below | is_above].
  - replace (limb_bits * kept) with (limb_bits * place + (limb_bits + limb_bits * (kept - place - 1)))
      by (unfold limb_bits; lia).
    rewrite Z.pow_add_r by (unfold limb_bits; lia).
    assert (rest_positive : 0 < 2 ^ (limb_bits + limb_bits * (kept - place - 1)))
      by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
    rewrite Z.rem_mul_r by lia.
    rewrite Z.add_comm, (Z.mul_comm (2 ^ (limb_bits * place))).
    rewrite Z.div_add_l by lia. rewrite (Z.div_small (value mod _)) by (apply Z.mod_pos_bound; lia). rewrite Z.add_0_r.
    rewrite Z.pow_add_r by (unfold limb_bits; lia).
    assert (0 < 2 ^ (limb_bits * (kept - place - 1))) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
    rewrite Z.rem_mul_r by lia. rewrite (Z.mul_comm (2 ^ limb_bits)), Z.mod_add by lia. apply Z.mod_mod. lia.
  - rewrite Z.div_small; [apply Z.mod_0_l; lia|].
    pose proof (Z.mod_pos_bound value (2 ^ (limb_bits * kept)) ltac:(lia)).
    assert (2 ^ (limb_bits * kept) <= 2 ^ (limb_bits * place)) by (apply Z.pow_le_mono_r; unfold limb_bits in *; lia).
    lia.
Qed.

(* The first loop sets the eight whole limbs below bit 521, and zero elsewhere. *)
Definition eight_limbs (value : Z) : list Z := limbs_of_number 18 (value mod 2 ^ (limb_bits * 8)).

Lemma eight_limbs_length : forall value, Zlength (eight_limbs value) = 18.
Proof. intros. apply Zlength_limbs_of_number. lia. Qed.

Lemma Znth_eight_limbs : forall value place, 0 <= value -> 0 <= place < 18 ->
  Znth place (eight_limbs value) = if place <? 8 then limb_at value place else 0.
Proof.
  intros value place is_natural is_place. unfold eight_limbs. rewrite Znth_limbs_of_number by lia.
  apply low_limbs; lia.
Qed.

(* Then column 8 takes the low bits of limb 8: the columns stand for the bits below 521. *)
Definition low_columns (value : Z) : list Z := upd_Znth 8 (eight_limbs value) (limb_at value 8 mod 2 ^ 57).

Lemma low_columns_length : forall value, Zlength (low_columns value) = 18.
Proof. intros. unfold low_columns. rewrite upd_Znth_Zlength; rewrite eight_limbs_length; lia. Qed.

Lemma low_columns_value : forall value, 0 <= value -> limbs_value (low_columns value) = value mod 2 ^ 521.
Proof.
  intros value is_natural. unfold low_columns.
  replace (limb_at value 8 mod 2 ^ 57) with (Znth 8 (eight_limbs value) + limb_at value 8 mod 2 ^ 57)
    by (rewrite Znth_eight_limbs by lia; reflexivity).
  rewrite value_with_more by (rewrite eight_limbs_length; lia). unfold eight_limbs.
  assert (unit_fits : 0 <= value mod 2 ^ (limb_bits * 8) < 2 ^ (limb_bits * 8)) by (apply Z.mod_pos_bound; reflexivity).
  rewrite limbs_of_number_value by lia.
  assert (2 ^ (limb_bits * 8) < 2 ^ (limb_bits * 18)) by reflexivity. rewrite Z.mod_small by lia.
  unfold limb_at. change (2 ^ limb_bits) with (2 ^ 57 * 2). rewrite Z.rem_mul_r by lia.
  rewrite (Z.mul_comm (2 ^ 57)), Z.mod_add, Z.mod_mod by lia.
  change (2 ^ 521) with (2 ^ (limb_bits * 8) * 2 ^ 57). now rewrite Z.rem_mul_r by lia.
Qed.

Lemma low_columns_fit : forall value, 0 <= value -> are_limbs (low_columns value).
Proof.
  intros value is_natural. apply Forall_Znth. rewrite low_columns_length. intros place is_place. unfold low_columns.
  destruct (Z.eq_dec place 8) as [->|not_eight].
  - rewrite upd_Znth_same by (rewrite eight_limbs_length; lia).
    pose proof (Z.mod_pos_bound (limb_at value 8) (2 ^ 57) ltac:(lia)). lia.
  - rewrite upd_Znth_diff by (rewrite ?eight_limbs_length; lia). rewrite Znth_eight_limbs by lia.
    pose proof (limb_at_fits value place). destruct (place <? 8); lia.
Qed.

(* ---- The products ---- *)

Lemma limbs_are_limbs : forall count value, 0 <= count -> are_limbs (limbs_of_number count value).
Proof.
  intros count value is_natural. apply Forall_Znth. rewrite Zlength_limbs_of_number by lia. intros place is_place.
  rewrite Znth_limbs_of_number by lia. apply limb_at_fits.
Qed.

Lemma high_limbs_value : forall value, 0 <= value < wide_bound ->
  limbs_value (limbs_of_number 10 (value / 2 ^ 521)) = value / 2 ^ 521.
Proof.
  intros value is_wide. unfold wide_bound in is_wide.
  assert (0 <= value / 2 ^ 521 < 2 ^ 523) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite limbs_of_number_value by lia. apply Z.mod_small.
  assert (2 ^ 523 < 2 ^ (limb_bits * 10)) by reflexivity. lia.
Qed.

Lemma complement_limbs_value : limbs_value (limbs_of_number 5 order_complement) = order_complement.
Proof.
  pose proof complement_bounds. rewrite limbs_of_number_value by lia. apply Z.mod_small.
  assert (2 ^ 259 < 2 ^ (limb_bits * 5)) by reflexivity. lia.
Qed.

(* The two factors, limb by limb. *)
Definition high_limbs (value : Z) : list Z := limbs_of_number 10 (value / 2 ^ 521).
Definition complement_numbers : list Z := limbs_of_number 5 order_complement.

Lemma high_limbs_length : forall value, Zlength (high_limbs value) = 10.
Proof. intros. apply Zlength_limbs_of_number. lia. Qed.

Lemma high_limbs_fit : forall value, are_limbs (high_limbs value).
Proof. intros. apply limbs_are_limbs. lia. Qed.

Lemma complement_length : Zlength complement_numbers = 5.
Proof. apply Zlength_limbs_of_number. lia. Qed.

Lemma complement_fits : are_limbs complement_numbers.
Proof. apply limbs_are_limbs. lia. Qed.

Local Opaque high_limbs complement_numbers.

Lemma body_fold_at_bit_521 : semax_body Vprog Gprog f_p521_fold_at_bit_521 fold_at_bit_521_spec.
Proof.
  start_function. rename H into is_wide. pose proof is_wide as [is_natural is_below].
  forward_call (v_high, wide, Tsh, sh, value).
  change (limbs_of_number 10 (value / 2 ^ 521)) with (high_limbs value).
  unfold complement_limbs. change (limbs_of_number 5 order_complement) with complement_numbers.
  forward_for_simple_bound 18 (EX place : Z,
    PROP ()
    LOCAL (temp _wide wide; lvar _high (tarray tulong 10) v_high; lvar _columns (tarray uint128_type 18) v_columns;
           gvars gv)
    SEP (set_columns_at Tsh (eight_limbs value) place v_columns;
         data_at Tsh (tarray tulong 10) (words (high_limbs value)) v_high; wide_at sh value wide;
         data_at Ers (tarray tulong 5) (words complement_numbers) (gv _P521_ORDER_COMPLEMENT_LIMBS)))%assert.
  { rewrite <- no_column_set. entailer!. }
  { rename i into place. rename H into is_place.
    forward_if (
      PROP ()
      LOCAL (temp _t'1 (Vlong (Int64.repr (Znth place (eight_limbs value)))); temp _i (Vlong (Int64.repr place));
             temp _wide wide; lvar _high (tarray tulong 10) v_high; lvar _columns (tarray uint128_type 18) v_columns;
             gvars gv)
      SEP (set_columns_at Tsh (eight_limbs value) place v_columns;
           data_at Tsh (tarray tulong 10) (words (high_limbs value)) v_high; wide_at sh value wide;
           data_at Ers (tarray tulong 5) (words complement_numbers) (gv _P521_ORDER_COMPLEMENT_LIMBS))).
    { change (Int.unsigned (Int.sub (Int.repr 9) (Int.repr 1))) with 8 in H.
      forward; rewrite wide_word by lia; [entailer!|].
      forward. entailer!. rewrite Znth_eight_limbs by lia. destruct (Z.ltb_spec place 8); [reflexivity | lia]. }
    { change (Int.unsigned (Int.sub (Int.repr 9) (Int.repr 1))) with 8 in H.
      forward. entailer!. rewrite Znth_eight_limbs by lia. destruct (Z.ltb_spec place 8); [lia | reflexivity]. }
    assert_PROP (field_compatible (tarray uint128_type 18) [] v_columns) as is_compatible
      by (sep_apply set_columns_are_compatible; entailer!).
    sep_apply (empty_column_apart Tsh (eight_limbs value) place v_columns is_place). Intros.
    assert (limb_fits : 0 <= Znth place (eight_limbs value) < 2 ^ 58)
      by (apply (limb_of_limbs (eight_limbs value) place);
          [apply limbs_are_limbs; lia | rewrite eight_limbs_length; lia]).
    forward_call (column_at place v_columns, Tsh, Znth place (eight_limbs value)).
    { unfold fits_word. lia. }
    sep_apply (set_column_back Tsh (eight_limbs value) place v_columns (eight_limbs_length value) is_place).
    entailer!. }
  rewrite every_column_set by apply eight_limbs_length.
  forward.
  change (9 - 1) with 8. rewrite wide_word by lia.
  assert_PROP (field_compatible (tarray uint128_type 18) [] v_columns) as is_compatible
    by (sep_apply columns_are_compatible; entailer!).
  sep_apply (one_column_apart Tsh (eight_limbs value) 8 v_columns (eight_limbs_length value) ltac:(lia)). Intros.
  pose proof (Z.mod_pos_bound (limb_at value 8) (2 ^ 57) ltac:(lia)) as low_part_fits.
  forward_call (column_at 8 v_columns, Tsh, limb_at value 8 mod 2 ^ 57).
  { rewrite field_compatible_field_address by auto with field_compatible. entailer!.
    rewrite top_mask, low_bits by (unfold top_limb_bits; lia). reflexivity. }
  { unfold fits_word. lia. }
  sep_apply (one_column_back Tsh (eight_limbs value) 8 (limb_at value 8 mod 2 ^ 57) v_columns
    (eight_limbs_length value) ltac:(lia)).
  change (upd_Znth 8 (eight_limbs value) (limb_at value 8 mod 2 ^ 57)) with (low_columns value).
  forward_for_simple_bound 10 (EX row : Z, EX numbers : list Z,
    PROP (columns_so_far (value mod 2 ^ 521) (high_limbs value) complement_numbers row 0 numbers)
    LOCAL (temp _wide wide; lvar _high (tarray tulong 10) v_high; lvar _columns (tarray uint128_type 18) v_columns;
           gvars gv)
    SEP (columns_at Tsh numbers v_columns; data_at Tsh (tarray tulong 10) (words (high_limbs value)) v_high;
         wide_at sh value wide;
         data_at Ers (tarray tulong 5) (words complement_numbers) (gv _P521_ORDER_COMPLEMENT_LIMBS)))%assert.
  { Exists (low_columns value). entailer!. apply columns_at_start;
      [apply low_columns_length | now apply low_columns_value | now apply low_columns_fit]. }
  { rename i into row. rename H into is_row. Intros. rename H into numbers_so_far.
    forward_for_simple_bound 5 (EX place : Z, EX numbers : list Z,
      PROP (columns_so_far (value mod 2 ^ 521) (high_limbs value) complement_numbers row place numbers)
      LOCAL (temp _i__1 (Vlong (Int64.repr row)); temp _wide wide; lvar _high (tarray tulong 10) v_high;
             lvar _columns (tarray uint128_type 18) v_columns; gvars gv)
      SEP (columns_at Tsh numbers v_columns; data_at Tsh (tarray tulong 10) (words (high_limbs value)) v_high;
           wide_at sh value wide;
           data_at Ers (tarray tulong 5) (words complement_numbers) (gv _P521_ORDER_COMPLEMENT_LIMBS)))%assert.
    { Exists numbers. entailer!. }
    { rename i into place. rename H into is_place. clear numbers numbers_so_far. rename numbers0 into numbers.
      Intros. rename H into numbers_so_far. pose proof numbers_so_far as (has_all & _ & _).
      pose proof (high_limbs_length value) as high_length. pose proof complement_length as complement_length.
      pose proof (limb_of_limbs (high_limbs value) row (high_limbs_fit value) ltac:(lia)) as high_limb_fits.
      pose proof (limb_of_limbs complement_numbers place complement_fits ltac:(lia)) as complement_limb_fits.
      do 2 (forward; rewrite Znth_words by lia; [entailer!|]).
      sep_apply (one_column_apart Tsh numbers (row + place) v_columns has_all ltac:(lia)). Intros.
      forward_call (column_at (row + place) v_columns, Tsh, Znth (row + place) numbers, Znth row (high_limbs value),
        Znth place complement_numbers).
      { pose proof (column_is_natural _ _ _ _ _ numbers (row + place) numbers_so_far ltac:(lia)).
        unfold fits_word. lia. }
      sep_apply (one_column_back Tsh numbers (row + place)
        (Znth (row + place) numbers + Znth row (high_limbs value) * Znth place complement_numbers) v_columns
        has_all ltac:(lia)).
      Exists (upd_Znth (row + place) numbers
        (Znth (row + place) numbers + Znth row (high_limbs value) * Znth place complement_numbers)).
      entailer!. apply columns_with_product; try assumption; try lia; [apply high_limbs_fit | apply complement_fits]. }
    Intros numbers_after_row. Exists numbers_after_row. entailer!. apply columns_with_row.
    { rewrite high_limbs_length. lia. }
    { rewrite complement_length. assumption. } }
  Intros numbers. rename H into numbers_so_far.
  destruct (columns_at_end (value mod 2 ^ 521) (high_limbs value) complement_numbers numbers)
    as (has_all & is_value & all_fit).
  { rewrite high_limbs_length, complement_length. lia. }
  { rewrite high_limbs_length. exact numbers_so_far. }
  rewrite (high_limbs_value value is_wide : limbs_value (high_limbs value) = _),
    (complement_limbs_value : limbs_value complement_numbers = _) in is_value.
  forward_call (wide, v_columns, sh, Tsh, numbers).
  wipe_array (tarray tulong 10) v_high (words (high_limbs value)).
  rewrite is_value. change (value mod 2 ^ 521 + value / 2 ^ 521 * order_complement) with (folded value).
  unfold complement_limbs. change (limbs_of_number 5 order_complement) with complement_numbers. entailer!.
Qed.
