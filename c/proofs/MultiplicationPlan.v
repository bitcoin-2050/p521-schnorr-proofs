(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What a multiplication prepares in C: the digits of the two scalars, chunk by chunk for the one of G, and the odd
   multiples of -P. From src/verify_multiply.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs SignedDigits
  ScalarSpecs DigitFacts MultiplicationFormulas MultiplicationSpecs Entries MultiplicationMemory.
Local Open Scope Z_scope.

(* 257 digits: the tactics of VST must not compute them. *)
Local Opaque signed_digits.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Lemma chunk_fits : forall scalar chunk, 0 <= chunk_of scalar chunk < 2 ^ 256.
Proof. intros. apply Z.mod_pos_bound. reflexivity. Qed.

(* The window of a chunk: the test of the C, on each of the three chunks. *)
Ltac by_chunk chunk test :=
  assert (chunk = 0 \/ chunk = 1 \/ chunk = 2) as [-> | [-> | ->]] by lia;
  first [reflexivity | exfalso; vm_compute in test; discriminate test | exfalso; apply test; reflexivity].

Lemma body_plan_chunk : semax_body Vprog Gprog f_p521_plan_chunk plan_chunk_spec.
Proof.
  start_function. rename H into value_fits. rename H0 into is_chunk. rename H1 into has_rows.
  fold public_number_type.
  forward.
  forward_if (temp _t'1 (Vint (Int.repr (chunk_window chunk)))).
  { forward. entailer!. by_chunk chunk H. }
  { forward. entailer!. by_chunk chunk H. }
  forward.
  forward_call (v_chunk, scalar, Tsh, scalar_share, value, chunk * 4, 4).
  replace (value / 2 ^ (64 * (chunk * 4)) mod 2 ^ (64 * 4)) with (chunk_of value chunk)
    by (unfold chunk_of, chunk_bits; do 3 f_equal; lia).
  assert_PROP (field_compatible plan_type (DOT _chunk_digits) plan) as rows_are_there
    by (rewrite rows_at_is; entailer!).
  rewrite (rows_are_row_and_others plan_share chunk rows plan) by assumption. Intros.
  assert_PROP (field_compatible digits_type [] (row_address chunk plan)) as row_is_there by entailer!.
  forward_call (row_address chunk plan, v_chunk, plan_share, Tsh, chunk_of value chunk, 256, chunk_window chunk).
  { entailer!. rewrite entry_address_is by exact (entry_is_there _ _ _ _ _ row_is_there).
    rewrite field_compatible_field_address by exact rows_are_there. rewrite offset_offset_val.
    change (nested_field_offset plan_type (DOT _chunk_digits)) with 2242. change (17951 / 16 * 16 / 8) with 2242.
    destruct plan; try (destruct rows_are_there; contradiction). reflexivity. }
  { split; [apply chunk_fits |]. unfold chunk_window. destruct (chunk =? 2); lia. }
  Intros digit_count. forward. Exists digit_count.
  rewrite (rows_are_row_and_others plan_share chunk) by (rewrite ?Zlength_upd_Znth; assumption).
  rewrite other_rows_after_writing, upd_Znth_same by lia. entailer!.
Qed.

(* ---- The whole plan ---- *)

(* More places than needed end the digits too. *)
Lemma ends_at_more : forall fewer more digits, 0 <= fewer <= more -> Zlength digits = digit_places ->
  ends_at fewer digits -> ends_at more digits.
Proof.
  intros fewer more digits is_more has_length ends. unfold ends_at in *.
  destruct (Z_le_dec more digit_places) as [is_inside |].
  - replace (sublist more digit_places digits) with (sublist (more - fewer) (digit_places - fewer) (sublist fewer digit_places digits))
      by (rewrite sublist_sublist by lia; f_equal; lia).
    now apply Forall_sublist.
  - rewrite sublist_nil_gen by lia. constructor.
Qed.

Lemma Zlength_signed_digits : forall window value, Zlength (signed_digits window value 256) = 257.
Proof. intros. rewrite Zlength_correct, length_signed_digits. reflexivity. Qed.

Lemma Zlength_chunk_digits : forall value chunk, Zlength (chunk_digits value chunk) = digit_places.
Proof. intros. apply Zlength_signed_digits. Qed.

(* The digits of the first chunks are written, and no more than `digit_count` places are needed. *)
Definition chunks_so_far (value chunk digit_count : Z) (rows : list (list val)) : Prop :=
  Zlength rows = 3 /\
  forall earlier, 0 <= earlier < chunk ->
    Znth earlier rows = digit_values (chunk_digits value earlier) /\ ends_at digit_count (chunk_digits value earlier).

Lemma one_chunk_more : forall value chunk digit_count more rows, 0 <= chunk < 3 -> 0 <= digit_count <= more ->
  chunks_so_far value chunk digit_count rows -> ends_at more (chunk_digits value chunk) ->
  chunks_so_far value (chunk + 1) more (upd_Znth chunk rows (digit_values (chunk_digits value chunk))).
Proof.
  intros value chunk digit_count more rows is_chunk is_more [has_length are_written] ends.
  split; [now rewrite Zlength_upd_Znth |]. intros earlier is_earlier.
  destruct (Z.eq_dec earlier chunk) as [-> | is_other].
  - split; [apply upd_Znth_same; lia | exact ends].
  - rewrite upd_Znth_diff by lia. destruct (are_written earlier ltac:(lia)) as [is_written ends_before].
    split; [exact is_written |]. apply (ends_at_more digit_count); [lia | apply Zlength_chunk_digits | exact ends_before].
Qed.

Lemma every_chunk : forall value digit_count rows, chunks_so_far value 3 digit_count rows ->
  rows = chunk_digit_values (map (chunk_digits value) [0; 1; 2]) /\
  Forall (ends_at digit_count) (map (chunk_digits value) [0; 1; 2]).
Proof.
  intros value digit_count rows [has_length are_written].
  assert (has_three : length rows = 3%nat) by (rewrite Zlength_correct in has_length; lia).
  destruct rows as [| first [| second [| third [| fourth others]]]]; try discriminate has_three.
  pose proof (are_written 0 ltac:(lia)) as [is_first first_ends]. pose proof (are_written 1 ltac:(lia)) as [is_second second_ends].
  pose proof (are_written 2 ltac:(lia)) as [is_third third_ends].
  change (first = digit_values (chunk_digits value 0)) in is_first.
  change (second = digit_values (chunk_digits value 1)) in is_second.
  change (third = digit_values (chunk_digits value 2)) in is_third. subst.
  split; [reflexivity | repeat constructor; assumption].
Qed.

Lemma body_plan_init : semax_body Vprog Gprog f_p521_plan_init plan_init_spec.
Proof.
  start_function. rename H into generator_fits. rename H0 into point_fits. rename H1 into point_holds.
  fold affine_type. rewrite empty_plan, plan_is_its_parts. unfold point_constants. Intros.
  assert_PROP (field_compatible plan_type (DOT _point_digits) plan) as digits_are_there by entailer!.
  forward_call (digits_address plan, point_scalar, plan_share, scalar_share, point_value, 256, 5).
  Intros first_count. rename H into count_fits. rename H0 into digits_end.
  forward.
  forward_for_simple_bound 3 (EX i : Z, EX rows : list (list val), EX digit_count : Z,
    PROP (0 <= digit_count <= digit_places; ends_at digit_count (point_digits point_value);
          chunks_so_far generator_value i digit_count rows)
    LOCAL (lvar _negated_point affine_type v_negated_point; gvars gv; temp _plan plan;
           temp _generator_scalar generator_scalar; temp _point point)
    SEP (field_at plan_share plan_type (DOT _digit_count) (Vlong (Int64.repr digit_count)) plan;
         rows_at plan_share rows plan;
         data_at plan_share digits_type (digit_values (point_digits point_value)) (digits_address plan);
         data_at plan_share multiples_type (table_so_far []) (multiples_address plan);
         data_at scalar_share public_number_type (words (public_words point_value)) point_scalar;
         data_at_ Tsh affine_type v_negated_point;
         data_at generator_share public_number_type (words (public_words generator_value)) generator_scalar;
         affine_at point_share limbs point;
         field_constant gv _P521_FIELD_ONE one_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs))%assert.
  - Exists (Zrepeat empty_row 3) first_count. entailer!. split; [reflexivity |]. intros. lia.
  - Intros. rename H0 into still_fits. rename H1 into digits_still_end. rename H2 into are_written.
    pose proof (proj1 are_written) as has_rows.
    rewrite <- seq_assoc.
    forward_call (plan, generator_scalar, plan_share, generator_share, generator_value, i, rows).
    Intros chunk_count. rename H0 into chunk_count_fits. rename H1 into chunk_ends.
    forward. forward.
    set (written := upd_Znth i rows (digit_values (chunk_digits generator_value i))) in *.
    forward_if (EX digit_count : Z,
      PROP (0 <= digit_count <= digit_places; ends_at digit_count (point_digits point_value);
            chunks_so_far generator_value (i + 1) digit_count written)
      LOCAL (temp _chunk_index (Vlong (Int64.repr i)); lvar _negated_point affine_type v_negated_point; gvars gv; temp _plan plan;
             temp _generator_scalar generator_scalar; temp _point point)
      SEP (field_at plan_share plan_type (DOT _digit_count) (Vlong (Int64.repr digit_count)) plan;
           rows_at plan_share written plan;
           data_at plan_share digits_type (digit_values (point_digits point_value)) (digits_address plan);
           data_at plan_share multiples_type (table_so_far []) (multiples_address plan);
           data_at scalar_share public_number_type (words (public_words point_value)) point_scalar;
           data_at_ Tsh affine_type v_negated_point;
           data_at generator_share public_number_type (words (public_words generator_value)) generator_scalar;
           affine_at point_share limbs point;
           field_constant gv _P521_FIELD_ONE one_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs))%assert.
    + forward. Exists chunk_count. unfold digit_places in *. apply ltu_repr64 in H0; [| rep_lia | rep_lia].
      entailer!. split.
      * apply (ends_at_more digit_count); [lia | apply Zlength_signed_digits | exact digits_still_end].
      * apply (one_chunk_more _ _ digit_count); [lia | lia | exact are_written | exact chunk_ends].
    + forward. Exists digit_count. unfold digit_places in *. apply ltu_repr_false64 in H0; [| rep_lia | rep_lia].
      entailer!. apply (one_chunk_more _ _ digit_count); [lia | lia | exact are_written |].
      apply (ends_at_more chunk_count); [lia | apply Zlength_chunk_digits | exact chunk_ends].
    + Intros new_count. Exists written new_count. entailer!.
  - Intros rows digit_count. rename H into still_fits. rename H0 into digits_still_end. rename H1 into are_written.
    destruct (every_chunk _ _ _ are_written) as [rows_are chunks_end]. subst rows.
    forward_call (operand_apart point_share, v_negated_point, point, Tsh, limbs, numbers, gv).
    { cbn [value_before]. cancel. }
    Intros negated_limbs. rename H into negated_holds. cbn [kept_value].
    assert_PROP (field_compatible plan_type (DOT _point_table) plan) as multiples_are_there by entailer!.
    forward_call (multiples_address plan, v_negated_point, plan_share, Tsh, negated_limbs, affine_opposite numbers, gv).
    { entailer!. rewrite field_compatible_field_address by exact multiples_are_there. reflexivity. }
    Intros multiples. rename H into multiples_hold. Exists multiples digit_count.
    unfold plan_words. rewrite plan_is_its_parts. unfold point_constants. entailer!.
Qed.
