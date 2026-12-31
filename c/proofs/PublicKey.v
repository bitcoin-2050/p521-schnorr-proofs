(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Reading a public key in C: `p521_schnorr_public_key_parse` of src/p521_schnorr.c and what it calls. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs ElementMemory FieldBytes PointFormulas PointMemory
  PointSpecs PointSteps EncodingSpecs PublicKeySpecs.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Lemma body_zero_bytes : semax_body Vprog Gprog f_p521_zero_bytes zero_bytes_spec.
Proof.
  start_function.
  forward_for_simple_bound count (EX written : Z,
    PROP ()
    LOCAL (temp _bytes address; temp _length_bytes (Vlong (Int64.repr count)))
    SEP (data_at sh (tarray tuchar count) (byte_values (Zrepeat 0 written) ++ Zrepeat Vundef (count - written))
           address))%assert.
  - entailer!. rewrite data_at__tarray. apply derives_refl.
  - forward. entailer!. apply derives_refl'. f_equal. unfold byte_values. list_solve.
  - entailer!. apply derives_refl'. f_equal. unfold byte_values. list_solve.
Qed.

Lemma body_start_detail : semax_body Vprog Gprog f_p521_start_detail start_detail_spec.
Proof.
  start_function. unfold room_of_detail, used_detail, used_detail_share, unused_detail.
  destruct (eq_dec detail nullval) as [is_null | is_given].
  - subst detail. forward_if (temp _t'1 own_detail).
    { discriminate. }
    { forward. entailer!. }
    forward. forward. forward. forward. forward. forward.
  - forward_if (temp _t'1 detail).
    { forward. entailer!. }
    { contradiction. }
    forward. forward. forward. forward. forward. forward.
    unfold used_detail, used_detail_share, unused_detail. rewrite !if_false by assumption. entailer!.
Qed.

Lemma body_public_key_status : semax_body Vprog Gprog f_p521_public_key_status public_key_status_spec.
Proof.
  start_function. unfold error_code.
  destruct error; [forward_if True | forward_if False ..]; try solve [exfalso; congruence | exfalso; lia];
    forward; entailer!.
Qed.

(* ---- A key in the memory: three arrays, and the bytes that the compiler leaves at the end ---- *)

Notation unused_end sh key := (spacer sh 210 216 key).

Lemma key_is_three_arrays : forall sh (x_words y_words encoding : list val) key,
  data_at sh key_type (x_words, (y_words, encoding)) key
  = (data_at sh (tarray tulong 9) x_words (field_address key_type (DOT _internal_x_words) key) *
     (data_at sh (tarray tulong 9) y_words (field_address key_type (DOT _internal_y_words) key) *
      (data_at sh (tarray tuchar 66) encoding (field_address key_type (DOT _internal_encoding) key) *
       unused_end sh key)))%logic.
Proof.
  intros sh x_words y_words encoding key. unfold_data_at (data_at sh key_type _ key).
  rewrite !field_at_data_at. simpl nested_field_type. reflexivity.
Qed.

Lemma empty_key_is_three_arrays : forall sh key,
  data_at_ sh key_type key
  = (data_at_ sh (tarray tulong 9) (field_address key_type (DOT _internal_x_words) key) *
     (data_at_ sh (tarray tulong 9) (field_address key_type (DOT _internal_y_words) key) *
      (data_at_ sh (tarray tuchar 66) (field_address key_type (DOT _internal_encoding) key) *
       unused_end sh key)))%logic.
Proof.
  intros sh key. exact (key_is_three_arrays sh (Zrepeat Vundef 9) (Zrepeat Vundef 9) (Zrepeat Vundef 66) key).
Qed.

(* The arrays of a key are where the C looks for them. *)
Ltac arrays_are_there key :=
  let are_there := fresh "are_there" in
  assert_PROP (field_compatible key_type (DOT _internal_x_words) key /\
               field_compatible key_type (DOT _internal_y_words) key /\
               field_compatible key_type (DOT _internal_encoding) key) as are_there by entailer!;
  destruct are_there as (? & ? & ?).

Lemma body_public_key_zero : semax_body Vprog Gprog f_p521_public_key_zero public_key_zero_spec.
Proof.
  start_function. rewrite empty_key_is_three_arrays. arrays_are_there public_key. Intros.
  forward_call (field_address key_type (DOT _internal_x_words) public_key, sh, 9); finish_call.
  forward_call (field_address key_type (DOT _internal_y_words) public_key, sh, 9); finish_call.
  forward_call (field_address key_type (DOT _internal_encoding) public_key, sh, 66); finish_call.
  unfold key_values. rewrite key_is_three_arrays. cbn [fst snd]. entailer!.
Qed.

(* The limbs of an element of a point are where the C looks for them: a field of a field. *)
Ltac limbs_address :=
  entailer!; simpl; unfold field_address; rewrite !if_true by assumption; rewrite ?offset_offset_val; reflexivity.

Lemma body_public_key_set : semax_body Vprog Gprog f_p521_public_key_set public_key_set_spec.
Proof.
  start_function. rename H into limbs_hold. pose proof limbs_hold as [x_held y_held].
  rewrite empty_key_is_three_arrays, affine_is_its_elements.
  arrays_are_there public_key. elements_are_there affine_type point.
  assert_PROP (field_compatible field_element_type [] (affine_x_of point) /\
               field_compatible field_element_type [] (affine_y_of point)) as are_elements by entailer!.
  destruct are_elements as [x_is_element y_is_element].
  rewrite (element_is_its_limbs point_share _ (affine_x_of point)) by assumption.
  rewrite (element_is_its_limbs point_share _ (affine_y_of point)) by assumption. Intros.
  forward_call (operand_apart point_share, field_address key_type (DOT _internal_x_words) public_key, affine_x_of point,
                key_share, fst limbs, 9); cbn [value_before kept_value]; finish_call.
  { limbs_address. }
  forward_call (operand_apart point_share, field_address key_type (DOT _internal_y_words) public_key, affine_y_of point,
                key_share, snd limbs, 9); cbn [value_before kept_value]; finish_call.
  rewrite <- (element_is_its_limbs point_share _ (affine_x_of point)) by assumption.
  rewrite <- (element_is_its_limbs point_share _ (affine_y_of point)) by assumption.
  sep_apply (elements_make_an_affine point_share (fst limbs) (snd limbs) point).
  rewrite <- surjective_pairing.
  forward_call (field_address key_type (DOT _internal_encoding) public_key, point, key_share, point_share, limbs,
                numbers); finish_call.
  unfold key_values. rewrite key_is_three_arrays. entailer!.
Qed.

Lemma body_public_key_serialize :
  semax_body Vprog Gprog f_p521_schnorr_public_key_serialize public_key_serialize_spec.
Proof.
  start_function. unfold key_values. rewrite key_is_three_arrays. arrays_are_there public_key. Intros.
  forward_call (address, field_address key_type (DOT _internal_encoding) public_key, bytes_share, key_share,
                point_encoding numbers, 66); finish_call.
  { unfold point_encoding. apply bytes_of_number_fit. lia. }
  unfold key_values. rewrite key_is_three_arrays. entailer!.
Qed.

(* ---- The detail, back to the caller ---- *)

Lemma detail_goes_back : forall sh detail own_detail values,
  (data_at (used_detail_share sh detail) detail_type values (used_detail detail own_detail) *
   unused_detail detail own_detail
  |-- detail_given sh detail values * data_at_ Tsh detail_type own_detail)%logic.
Proof.
  intros. unfold used_detail_share, used_detail, unused_detail, detail_given. destruct (eq_dec detail nullval); cancel.
Qed.

Lemma used_share_is_writable : forall sh detail, writable_share sh -> writable_share (used_detail_share sh detail).
Proof. intros. unfold used_detail_share. destruct (eq_dec detail nullval); auto. Qed.

(* A point is read exactly when there is no error. *)
Lemma point_or_error : forall bytes,
  match decoded_point bytes with
  | (point_is_read, Some _) => True
  | (point_is_read, None) => False
  | (_, Some _) => False
  | (_, None) => True
  end.
Proof.
  intros bytes. unfold decoded_point. destruct (coordinate_error bytes); try exact I.
  destruct (y_of_parity _ _); exact I.
Qed.

(* The error behind its number. *)
Lemma reserved_by_its_code : forall error, error_code error = Vint (Int.repr 1) -> error = reserved_bits_set.
Proof. intros [] same; first [reflexivity | vm_compute in same; discriminate same]. Qed.

Lemma read_by_its_code : forall error, error_code error = Vint (Int.repr 0) -> error = point_is_read.
Proof. intros [] same; first [reflexivity | vm_compute in same; discriminate same]. Qed.

(* The first byte is written as a byte: it is one. *)
Lemma detail_of_refusal : forall error first, fits_byte first ->
  Vint (Int.zero_ext 8 (Int.repr match error with reserved_bits_set => first | _ => 0 end))
  = Vint (Int.repr match error with reserved_bits_set => first | _ => 0 end).
Proof.
  intros error first is_byte. unfold fits_byte in is_byte. f_equal. apply zero_ext_inrange.
  change (two_p 8 - 1) with 255. destruct error; rewrite Int.unsigned_repr by rep_lia; lia.
Qed.

Lemma body_public_key_parse : semax_body Vprog Gprog f_p521_schnorr_public_key_parse public_key_parse_spec.
Proof.
  start_function. rename H0 into bytes_are_a_key. fold detail_type affine_type.
  forward_call (detail, v_own_detail, detail_share).
  pose proof (used_share_is_writable detail_share detail ltac:(assumption)) as used_is_writable.
  set (used := used_detail detail v_own_detail) in *. set (used_share := used_detail_share detail_share detail) in *.
  pose proof (detail_goes_back detail_share detail v_own_detail) as goes_back. fold used used_share in goes_back.
  forward_if (length_bytes = 66).
  - assert (is_wrong : (length_bytes =? 66) = false).
    { apply Z.eqb_neq. intros is_right. subst length_bytes.
      match goal with differ : Int64.repr 66 <> _ |- _ => now apply differ end. }
    assert (reading : read_key length_bytes bytes = key_of_wrong_length) by (unfold read_key; now rewrite is_wrong).
    unfold no_detail, detail_values. forward. forward_call (public_key, key_share).
    forward. Exists (zero_limbs, zero_limbs). unfold key_detail. rewrite reading. cbn [key_status]. entailer!.
    sep_apply (goes_back (detail_values length_bytes 0 0 0)). fold detail_type affine_type. cancel.
  - match goal with same : Int64.eq _ _ = true |- _ =>
      apply Int64.same_if_eq, repr_inj_unsigned64 in same; try rep_lia end.
    forward. entailer!.
  - Intros. subst length_bytes. destruct (bytes_are_a_key eq_refl) as [has_sixty_six all_fit].
    unfold bytes_of_key. rewrite Z.eqb_refl.
    forward_call (v_point, address, Tsh, bytes_share, bytes, gv).
    Intros limbs. match goal with known : forall numbers, _ = Some numbers -> _ |- _ => rename known into is_held end.
    assert (reading : read_key 66 bytes = match decoded_point bytes with
                                          | (_, Some numbers) => key_read numbers
                                          | (error, None) => key_refused error
                                          end) by reflexivity.
    pose proof (point_or_error bytes) as agrees.
    destruct (decoded_point bytes) as [error found] in *. cbn [fst snd] in *.
    unfold no_detail, detail_values.
    forward_if (error = point_is_read).
    + assert (is_refused : error <> point_is_read).
      { intros is_read. subst error. match goal with differ : _ <> _ |- _ => now apply differ end. }
      assert (found = None) as -> by (destruct error, found; congruence || contradiction).
      forward_if (temp _t'3 (Vint (Int.repr match error with reserved_bits_set => Znth 0 bytes | _ => 0 end))).
      { match goal with same : _ = Int.repr 1 |- _ =>
          pose proof (reserved_by_its_code error (f_equal Vint same)) as is_reserved end.
        subst error. pose proof (byte_at_fits bytes 0 all_fit ltac:(lia)) as first_fits.
        forward.
        { entailer!. rewrite Znth_byte_values by lia. now apply byte_is_int. }
        rewrite Znth_byte_values by lia. forward. entailer!. }
      { match goal with differ : _ <> Int.repr 1 |- _ =>
          assert (is_other : error <> reserved_bits_set) by (intros is_reserved; subst error; now apply differ) end.
        forward. entailer!. destruct error; congruence || reflexivity. }
      forward. forward_call (public_key, key_share). forward_call error. forward.
      Exists (zero_limbs, zero_limbs). unfold key_detail, bytes_of_key. rewrite reading. cbn [key_status].
      rewrite detail_of_refusal by (apply byte_at_fits; [assumption | lia]). entailer!.
      sep_apply (goes_back (detail_values 0 0 0 match error with reserved_bits_set => Znth 0 bytes | _ => 0 end)).
      fold detail_type affine_type. unfold no_detail. destruct error; [contradiction | cancel ..].
    + match goal with same : _ = Int.repr 0 |- _ =>
        pose proof (read_by_its_code error (f_equal Vint same)) as is_read end.
      forward. entailer!.
    + Intros. subst error. destruct found as [numbers |]; [|contradiction].
      forward_call (public_key, v_point, key_share, Tsh, limbs, numbers).
      forward. Exists limbs. unfold key_detail, bytes_of_key. rewrite reading. cbn [key_status]. entailer!.
      { intros other same. injection same as <-. exact (is_held numbers eq_refl). }
      sep_apply (goes_back (detail_values 0 0 0 0)). fold detail_type affine_type. unfold no_detail. cancel.
Qed.
