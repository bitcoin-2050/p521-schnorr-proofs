(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The eighteen columns of 128 bits of a wide number, and their carries, `p521_carry_wide_columns` of src/scalar.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Masks Program Operands PointMemory Specs Int128 CanonicalForm FieldBytes
  ScalarSpecs ScalarReading ScalarArithmeticSpecs ScalarArithmetic ArrayParts WideValues.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.
Local Opaque limbs_of_number.

(* ---- An array that a loop fills ---- *)

(* The first words are written, the others hold anything. *)
Definition filled_up_to (numbers : list Z) (count place : Z) : list val :=
  words (sublist 0 place numbers) ++ Zrepeat Vundef (count - place).

Lemma filled_step : forall numbers count place, Zlength numbers = count -> 0 <= place < count ->
  upd_Znth place (filled_up_to numbers count place) (Vlong (Int64.repr (Znth place numbers)))
  = filled_up_to numbers count (place + 1).
Proof. intros. unfold filled_up_to, words. list_solve. Qed.

Lemma filled_all : forall numbers count, Zlength numbers = count -> filled_up_to numbers count count = words numbers.
Proof. intros. unfold filled_up_to, words. list_solve. Qed.

(* ---- The columns of a wide number ---- *)

(* The address of a column, and the seventeen others. *)
Notation column_at place columns := (field_address (tarray uint128_type 18) (SUB place) columns).
Definition other_columns (sh : share) (numbers : list Z) (place : Z) (columns : val) : mpred :=
  other_elements sh uint128_type 18 place (map uint128 numbers) columns.

Lemma columns_are_compatible : forall sh numbers columns,
  columns_at sh numbers columns |-- !!field_compatible (tarray uint128_type 18) [] columns.
Proof. intros. unfold columns_at, array_at. entailer!. Qed.

Lemma columns_memory : forall sh numbers columns,
  columns_at sh numbers columns |-- memory_block sh (sizeof wide_columns_type) columns.
Proof. intros. apply array_memory. Qed.

Lemma one_column_apart : forall sh numbers place columns, Zlength numbers = 18 -> 0 <= place < 18 ->
  columns_at sh numbers columns
  |-- data_at sh uint128_type (uint128 (Znth place numbers)) (column_at place columns) *
      other_columns sh numbers place columns.
Proof. intros. now apply (number_apart sh uint128_type 18 uint128). Qed.

Lemma one_column_back : forall sh numbers place number columns, Zlength numbers = 18 -> 0 <= place < 18 ->
  data_at sh uint128_type (uint128 number) (column_at place columns) * other_columns sh numbers place columns
  |-- columns_at sh (upd_Znth place numbers number) columns.
Proof. intros. exact (number_back sh uint128_type 18 uint128 numbers place number columns). Qed.

(* Two columns that follow one another, for the carry from one to the next, and the sixteen others. *)
Definition other_than_both_columns (sh : share) (numbers : list Z) (place : Z) (columns : val) : mpred :=
  other_than_neighbours sh uint128_type 18 place (map uint128 numbers) columns.

Lemma two_columns_apart : forall sh numbers place columns, Zlength numbers = 18 -> 0 <= place < 17 ->
  columns_at sh numbers columns
  |-- data_at sh uint128_type (uint128 (Znth place numbers)) (column_at place columns) *
      data_at sh uint128_type (uint128 (Znth (place + 1) numbers)) (column_at (place + 1) columns) *
      other_than_both_columns sh numbers place columns.
Proof. intros. apply (two_numbers_apart sh uint128_type 18 uint128); lia. Qed.

Lemma two_columns_back : forall sh numbers place first second columns, Zlength numbers = 18 -> 0 <= place < 17 ->
  data_at sh uint128_type (uint128 first) (column_at place columns) *
  data_at sh uint128_type (uint128 second) (column_at (place + 1) columns) *
  other_than_both_columns sh numbers place columns
  |-- columns_at sh (upd_Znth (place + 1) (upd_Znth place numbers first) second) columns.
Proof. intros. apply (two_numbers_back sh uint128_type 18 uint128 numbers place first second columns); lia. Qed.

(* During the loop: the columns already read are shifted, the one of the turn has the carry, the others are as
   they were. *)
Definition column_in_loop (numbers : list Z) (turn place : Z) : Z :=
  if place <? turn then carry_up_to numbers (place + 1)
  else if place =? turn then Znth place numbers + carry_up_to numbers turn
  else Znth place numbers.
Definition columns_in_loop (numbers : list Z) (turn : Z) : list Z := map (column_in_loop numbers turn) (upto 18).

Lemma columns_in_loop_length : forall numbers turn, Zlength (columns_in_loop numbers turn) = 18.
Proof. reflexivity. Qed.

Lemma Znth_columns_in_loop : forall numbers turn place, 0 <= place < 18 ->
  Znth place (columns_in_loop numbers turn) = column_in_loop numbers turn place.
Proof.
  intros. unfold columns_in_loop. rewrite Znth_map by (rewrite Zlength_upto; lia).
  now rewrite Znth_upto by lia.
Qed.

Lemma columns_in_loop_start : forall numbers, Zlength numbers = 18 -> columns_in_loop numbers 0 = numbers.
Proof.
  intros numbers has_all. apply Znth_eq_ext; [now rewrite columns_in_loop_length|].
  rewrite columns_in_loop_length. intros place is_place. rewrite Znth_columns_in_loop by lia. unfold column_in_loop.
  destruct (Z.ltb_spec place 0); [lia|]. destruct (Z.eqb_spec place 0) as [->|]; [|reflexivity].
  unfold carry_up_to. rewrite sublist_nil. cbn [limbs_value]. rewrite Z.div_0_l by (apply Z.pow_nonzero; lia). ring.
Qed.

(* The two changes of one turn: the column is shifted, and what is left goes into the next one. *)
Lemma columns_after_shift : forall numbers turn, 0 <= turn < 17 ->
  upd_Znth (turn + 1) (upd_Znth turn (columns_in_loop numbers turn) (carry_up_to numbers (turn + 1)))
    (Znth (turn + 1) numbers + carry_up_to numbers (turn + 1))
  = columns_in_loop numbers (turn + 1).
Proof.
  intros numbers turn is_turn.
  assert (shifted_length : Zlength (upd_Znth turn (columns_in_loop numbers turn) (carry_up_to numbers (turn + 1))) = 18)
    by (rewrite upd_Znth_Zlength; rewrite columns_in_loop_length; lia).
  apply Znth_eq_ext; [rewrite upd_Znth_Zlength; rewrite shifted_length, ?columns_in_loop_length; lia|].
  rewrite upd_Znth_Zlength, shifted_length by (rewrite shifted_length; lia).
  intros place is_place. rewrite (Znth_columns_in_loop numbers (turn + 1)) by lia.
  destruct (Z.eq_dec place (turn + 1)) as [->|not_next].
  - rewrite upd_Znth_same by (rewrite shifted_length; lia).
    unfold column_in_loop. destruct (Z.ltb_spec (turn + 1) (turn + 1)); [lia|]. now rewrite Z.eqb_refl.
  - rewrite upd_Znth_diff by (rewrite ?shifted_length; lia).
    destruct (Z.eq_dec place turn) as [->|not_turn].
    + rewrite upd_Znth_same by (rewrite columns_in_loop_length; lia).
      unfold column_in_loop. destruct (Z.ltb_spec turn (turn + 1)); [reflexivity | lia].
    + rewrite upd_Znth_diff, Znth_columns_in_loop by (rewrite ?columns_in_loop_length; lia).
      unfold column_in_loop. destruct (Z.ltb_spec place turn), (Z.ltb_spec place (turn + 1)); try lia; try reflexivity.
      destruct (Z.eqb_spec place turn), (Z.eqb_spec place (turn + 1)); try lia; reflexivity.
Qed.

Lemma columns_after_last : forall numbers,
  upd_Znth 17 (columns_in_loop numbers 17) (carry_up_to numbers 18) = columns_in_loop numbers 18.
Proof.
  intros numbers. apply Znth_eq_ext; [rewrite upd_Znth_Zlength; rewrite !columns_in_loop_length; lia|].
  rewrite upd_Znth_Zlength, columns_in_loop_length by (rewrite columns_in_loop_length; lia).
  intros place is_place.
  destruct (Z.eq_dec place 17) as [->|not_last].
  - rewrite upd_Znth_same by (rewrite columns_in_loop_length; lia).
    rewrite Znth_columns_in_loop by lia. reflexivity.
  - rewrite upd_Znth_diff, !Znth_columns_in_loop by (rewrite ?columns_in_loop_length; lia).
    unfold column_in_loop. destruct (Z.ltb_spec place 17), (Z.ltb_spec place 18); lia.
Qed.


Lemma body_carry_wide_columns :
  semax_body Vprog Gprog f_p521_carry_wide_columns carry_wide_columns_spec.
Proof.
  start_function. rename H into has_all. rename H0 into all_fit.
  forward_for_simple_bound 18 (EX turn : Z,
    PROP ()
    LOCAL (temp _limbs limbs; temp _columns columns)
    SEP (data_at limbs_share (tarray tulong 18)
           (filled_up_to (limbs_of_number 18 (limbs_value numbers)) 18 turn) limbs;
         columns_at columns_share (columns_in_loop numbers turn) columns))%assert.
  - entailer!. rewrite columns_in_loop_start by assumption. apply derives_refl.
  - pose proof (proj1 (Forall_Znth _ _) all_fit i ltac:(lia)) as column_fits. cbv beta in column_fits.
    pose proof (carry_up_to_fits numbers i all_fit ltac:(lia)) as carry_fits.
    assert_PROP (field_compatible (tarray uint128_type 18) [] columns) as is_compatible
      by (sep_apply columns_are_compatible; entailer!).
    sep_apply (one_column_apart columns_share (columns_in_loop numbers i) i columns). Intros.
    rewrite Znth_columns_in_loop by lia.
    replace (column_in_loop numbers i i) with (Znth i numbers + carry_up_to numbers i)
      by (unfold column_in_loop; rewrite Z.ltb_irrefl, Z.eqb_refl; reflexivity).
    forward_call (column_at i columns, columns_share, Znth i numbers + carry_up_to numbers i).
    forward.
    forward_call (column_at i columns, columns_share, Znth i numbers + carry_up_to numbers i, 58).
    change (2 ^ 58) with (2 ^ limb_bits). rewrite <- carry_up_to_next by lia.
    match goal with |- context [Int64.and (Int64.repr ?value) ?mask] =>
      change mask with (Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 58)) (Int64.repr 1)) end.
    rewrite low_mask, low_bits by (unfold limb_bits; lia).
    rewrite <- limb_after_carry, <- (Znth_limbs_of_number 18) by lia.
    rewrite filled_step by (rewrite ?Zlength_limbs_of_number; lia).
    sep_apply (one_column_back columns_share (columns_in_loop numbers i) i (carry_up_to numbers (i + 1)) columns).
    forward_if.
    all: rewrite add64_repr, Int64.unsigned_repr in H0 by rep_lia.
    all: change (Int64.unsigned (Int64.repr (Int.unsigned (Int.repr (2 * 9))))) with 18 in H0.
    + set (shifted := upd_Znth i (columns_in_loop numbers i) (carry_up_to numbers (i + 1))).
      assert (shifted_length : Zlength shifted = 18)
        by (unfold shifted; rewrite upd_Znth_Zlength; rewrite columns_in_loop_length; lia).
      sep_apply (two_columns_apart columns_share shifted i columns shifted_length ltac:(lia)). Intros.
      replace (Znth i shifted) with (carry_up_to numbers (i + 1))
        by (unfold shifted; rewrite upd_Znth_same by (rewrite columns_in_loop_length; lia); reflexivity).
      replace (Znth (i + 1) shifted) with (Znth (i + 1) numbers).
      2: { unfold shifted. rewrite upd_Znth_diff, Znth_columns_in_loop by (rewrite ?columns_in_loop_length; lia).
        unfold column_in_loop. destruct (Z.ltb_spec (i + 1) i); [lia|].
        destruct (Z.eqb_spec (i + 1) i); [lia | reflexivity]. }
      pose proof (proj1 (Forall_Znth _ _) all_fit (i + 1) ltac:(lia)) as next_fits. cbv beta in next_fits.
      pose proof (carry_up_to_fits numbers (i + 1) all_fit ltac:(lia)) as next_carry_fits.
      forward_call (column_at (i + 1) columns, column_at i columns, columns_share, columns_share,
        Znth (i + 1) numbers, carry_up_to numbers (i + 1)).
      sep_apply (two_columns_back columns_share shifted i (carry_up_to numbers (i + 1))
        (Znth (i + 1) numbers + carry_up_to numbers (i + 1)) columns shifted_length ltac:(lia)).
      unfold shifted. rewrite upd_Znth_twice by (rewrite columns_in_loop_length; lia).
      rewrite columns_after_shift by lia. entailer!.
    + forward. entailer!. assert (i = 17) as -> by lia. rewrite columns_after_last. apply derives_refl.
  - rewrite filled_all by (rewrite Zlength_limbs_of_number; lia).
    assert_PROP (field_compatible wide_columns_type [] columns) as is_compatible
      by (sep_apply columns_are_compatible; entailer!).
    sep_apply columns_memory. forward_call (columns, columns_share, sizeof wide_columns_type); [simpl; rep_lia|].
    sep_apply (data_at_memory_block columns_share (tarray tuchar (sizeof wide_columns_type))).
    change (sizeof (tarray tuchar (sizeof wide_columns_type))) with (sizeof wide_columns_type).
    rewrite memory_block_data_at_ by exact is_compatible. entailer!.
Qed.

(* ---- The columns that a loop sets ---- *)

(* The first columns are set, the others hold anything. *)
Definition set_columns_at (sh : share) (numbers : list Z) (place : Z) (columns : val) : mpred :=
  filled_array_at sh uint128_type 18 uint128 numbers place columns.
Definition columns_to_set (sh : share) (numbers : list Z) (place : Z) (columns : val) : mpred :=
  array_to_fill sh uint128_type 18 uint128 numbers place columns.

Lemma no_column_set : forall sh numbers columns,
  data_at_ sh (tarray uint128_type 18) columns = set_columns_at sh numbers 0 columns.
Proof. intros. exact (nothing_filled sh uint128_type 18 uint128 numbers columns). Qed.

Lemma every_column_set : forall sh numbers columns, Zlength numbers = 18 ->
  set_columns_at sh numbers 18 columns = columns_at sh numbers columns.
Proof. intros. now apply (everything_filled sh uint128_type 18 uint128). Qed.

Lemma empty_column_apart : forall sh numbers place columns, 0 <= place < 18 ->
  set_columns_at sh numbers place columns
  |-- data_at_ sh uint128_type (column_at place columns) * columns_to_set sh numbers place columns.
Proof. intros. now apply (empty_element_apart sh uint128_type 18 uint128). Qed.

Lemma set_column_back : forall sh numbers place columns, Zlength numbers = 18 -> 0 <= place < 18 ->
  data_at sh uint128_type (uint128 (Znth place numbers)) (column_at place columns) *
  columns_to_set sh numbers place columns
  |-- set_columns_at sh numbers (place + 1) columns.
Proof. intros. now apply (filled_element_back sh uint128_type 18 uint128). Qed.

Lemma set_columns_are_compatible : forall sh numbers place columns,
  set_columns_at sh numbers place columns |-- !!field_compatible (tarray uint128_type 18) [] columns.
Proof. intros. unfold set_columns_at, filled_array_at, array_at. entailer!. Qed.
