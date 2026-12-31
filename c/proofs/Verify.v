(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The verification of a signature in C, from src/verify.h: R and s read from their parts, the signature read from
   the wire, the point of the key, the equation, and `p521_schnorr_verify`. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification SpecificationShake SpongeBytes Program Operands MemoryValues
  PointFormulas PointMemory PointSpecs EncodingSpecs ScalarSpecs PublicKeySpecs MultiplicationFormulas
  MultiplicationSpecs VerifyFormulas VerifySpecs Specs ElementMemory FieldBytes PublicKey.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.

(* ---- R and s, read from their parts ---- *)

Notation nonce_point_of_parts decoded := (field_address decoded_type [StructField _nonce_point; StructField _parts]
  decoded).
Notation response_of_parts decoded := (field_address decoded_type [StructField _response; StructField _parts]
  decoded).

(* The parts of a signature are the bytes of C(R) and the bytes of S(s). *)
Lemma parts_are_two_encodings : forall sh nonce_point response decoded,
  field_compatible decoded_type (DOT _parts) decoded ->
  field_at sh decoded_type (DOT _parts) (parts_values nonce_point response) decoded
  = (encoding_at sh nonce_point (nonce_point_of_parts decoded) *
     encoding_at sh response (response_of_parts decoded))%logic.
Proof.
  intros sh nonce_point response decoded parts_compatible.
  unfold_field_at 1%nat. rewrite !field_at_data_at. reflexivity.
Qed.

(* A branch that the code takes only if it saw 0 as something else. *)
Ltac zero_is_not_zero :=
  exfalso; match goal with found : Int.repr 0 <> Int.zero |- _ => apply found; reflexivity end.

Lemma body_decode_parts : semax_body Vprog Gprog f_p521_decode_parts decode_parts_spec.
Proof.
  start_function.
  rename H into nonce_length. rename H0 into nonce_fit. rename H1 into response_length. rename H2 into response_fit.
  unfold decoded_before. Intros.
  assert_PROP (field_compatible decoded_type (DOT _parts) decoded) as parts_compatible by entailer!.
  assert_PROP (field_compatible decoded_type [StructField _nonce_point; StructField _parts] decoded)
    as nonce_compatible by entailer!.
  rewrite parts_are_two_encodings by assumption. Intros.
  forward.
  sep_apply (data_at_data_at_ Tsh tint (Vint (Int.repr 0)) v_y_is_odd).
  forward_call (v_x_coordinate, v_y_is_odd, nonce_point_of_parts decoded, Tsh, Tsh, sh, nonce_point).
  { entailer!. simpl. rewrite field_compatible_field_address by assumption.
    change (nested_field_offset decoded_type [StructField _nonce_point; StructField _parts]) with 0.
    rewrite !isptr_offset_val_zero by auto. reflexivity. }
  Intros x_limbs. rename H into x_holds.
  destruct (coordinate_error nonce_point) eqn:coordinate_answer.
  2-4: (Intros; forward_if;
        [forward; Exists (x_limbs, x_limbs); unfold decoded_after, parts_status; rewrite coordinate_answer;
         rewrite parts_are_two_encodings by assumption; entailer!;
         [intros; discriminate | change (status_nonce_coordinate_not_below_prime =? status_ok) with false; cancel]
        | discriminate]).
  Intros. forward_if; [discriminate |].
  assert_PROP (field_compatible decoded_type (DOT _response) decoded) as response_compatible by entailer!.
  rewrite field_at__data_at_.
  forward_call (field_address decoded_type (DOT _response) decoded, response_of_parts decoded, sh, sh, response, gv).
  destruct (big_endian_value response <? group_order) eqn:response_below.
  2: { forward_if.
       - forward. Exists (x_limbs, x_limbs).
         unfold decoded_after, parts_status. rewrite coordinate_answer, response_below.
         rewrite parts_are_two_encodings by assumption. rewrite !field_at__data_at_. entailer!.
         + intros. discriminate.
         + change (status_response_not_below_order =? status_ok) with false. cancel.
       - zero_is_not_zero. }
  forward_if; [discriminate |].
  forward.
  simpl nested_field_type.
  assert_PROP (field_compatible decoded_type (DOT _nonce_point) decoded) as nonce_field_compatible by entailer!.
  forward_call (field_address decoded_type (DOT _nonce_point) decoded, v_x_coordinate, sh, Tsh, x_limbs,
    point_coordinate nonce_point, point_parity nonce_point, gv).
  Intros y_limbs.
  match goal with found : forall y, _ = Some y -> holds y_limbs y |- _ => rename found into y_holds end.
  destruct (y_of_parity (point_coordinate nonce_point) (point_parity nonce_point)) eqn:y_answer.
  - forward_if.
    + discriminate.
    + forward. Exists (x_limbs, y_limbs).
      unfold decoded_after, parts_status. rewrite coordinate_answer, response_below, y_answer.
      rewrite parts_are_two_encodings by assumption. rewrite !field_at_data_at. entailer!.
      * intros numbers. unfold nonce_point_of. rewrite y_answer. intros same. injection same as <-.
        split; [apply x_holds; reflexivity | apply y_holds; reflexivity].
      * change (status_ok =? status_ok) with true. simpl nested_field_type. cancel.
  - forward_if.
    + forward. Exists (x_limbs, y_limbs).
      unfold decoded_after, parts_status. rewrite coordinate_answer, response_below, y_answer.
      rewrite parts_are_two_encodings by assumption. rewrite !field_at__data_at_. entailer!.
      * intros. discriminate.
      * change (status_nonce_not_on_curve =? status_ok) with false. simpl nested_field_type.
        sep_apply (data_at_data_at_ sh scalar_type (words (limbs_of_number 9 (big_endian_value response)))).
        cancel.
    + zero_is_not_zero.
Qed.

(* ---- The point of the key ---- *)

Lemma body_public_key_point : semax_body Vprog Gprog f_p521_public_key_point public_key_point_spec.
Proof.
  start_function.
  rename H into key_holds.
  destruct limbs as [x_limbs y_limbs]. destruct key_holds as [x_holds y_holds]. cbn [fst snd] in *.
  pose proof (holds_words x_limbs _ x_holds) as [x_nine _].
  pose proof (holds_words y_limbs _ y_holds) as [y_nine _].
  assert_PROP (field_compatible key_type [] public_key) as key_compatible by entailer!.
  assert_PROP (field_compatible affine_type [] point) as point_compatible by entailer!.
  assert (x_words_compatible : field_compatible key_type (DOT _internal_x_words) public_key)
    by auto with field_compatible.
  assert (y_words_compatible : field_compatible key_type (DOT _internal_y_words) public_key)
    by auto with field_compatible.
  unfold key_values. rewrite key_is_three_arrays. Intros. cbn [fst snd].
  rewrite empty_affine_is_its_elements. Intros.
  assert_PROP (field_compatible field_element_type [] (affine_x_of point)) as x_compatible by entailer!.
  assert_PROP (field_compatible field_element_type [] (affine_y_of point)) as y_compatible by entailer!.
  rewrite !empty_element_is_empty_limbs by assumption.
  forward_call (operand_apart key_share, affine_x_of point, field_address key_type (DOT _internal_x_words) public_key,
    point_share, x_limbs, 9).
  { entailer!. simpl. rewrite !field_compatible_field_address by auto with field_compatible.
    simpl nested_field_offset. rewrite !isptr_offset_val_zero by auto. reflexivity. }
  { cbn [value_before kept_value]. cancel. }
  cbn [kept_value].
  forward_call (operand_apart key_share, affine_y_of point, field_address key_type (DOT _internal_y_words) public_key,
    point_share, y_limbs, 9).
  { cbn [value_before kept_value]. cancel. }
  cbn [kept_value].
  rewrite <- (element_is_its_limbs point_share (words y_limbs) (affine_y_of point)) by assumption.
  rewrite <- (element_is_its_limbs point_share (words x_limbs) (affine_x_of point)) by assumption.
  sep_apply (elements_make_an_affine point_share x_limbs y_limbs point).
  forward_call (point, point_share, (x_limbs, y_limbs), numbers, gv).
  { split; assumption. }
  forward.
  unfold key_values. rewrite key_is_three_arrays. entailer!.
Qed.

(* ---- The signature read from the wire ---- *)

(* The bits of the first byte that must be zero, as the code tests them with the mask 0x7c. *)
Lemma reserved_bits_test : forall byte, 0 <= byte < 256 ->
  (Z.land byte 124 =? 0) = (signature_reserved_bits byte =? 0).
Proof.
  intros byte is_byte.
  assert (every_byte : forallb (fun candidate => Bool.eqb (Z.land candidate 124 =? 0)
                                                   (signature_reserved_bits candidate =? 0)) (upto 256) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in every_byte. specialize (every_byte byte ltac:(apply In_upto; lia)).
  apply Bool.eqb_prop in every_byte. exact every_byte.
Qed.

(* A byte under the mask 0x7c stays a byte. *)
Lemma masked_byte_bounds : forall byte, 0 <= byte < 256 -> 0 <= Z.land byte 124 < 256.
Proof.
  intros byte is_byte.
  assert (every_byte : forallb (fun candidate => andb (0 <=? Z.land candidate 124) (Z.land candidate 124 <? 256))
                         (upto 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in every_byte. specialize (every_byte byte ltac:(apply In_upto; lia)).
  apply andb_prop in every_byte as [low high]. apply Z.leb_le in low. apply Z.ltb_lt in high. lia.
Qed.

Lemma body_read_wire : semax_body Vprog Gprog f_p521_read_wire read_wire_spec.
Proof.
  start_function.
  rename H into bytes_fit. rename H0 into length_fits.
  unfold span_at.
  forward.
  forward_if.
  - forward. forward. forward.
    assert (wrong_length : Zlength signature_bytes <> wire_signature_bytes)
      by (intros same; unfold wire_signature_bytes in same; rewrite same in H; contradiction).
    assert (status_is : wire_status signature_bytes = status_signature_wrong_length)
      by (unfold wire_status; apply Z.eqb_neq in wrong_length; rewrite wrong_length; reflexivity).
    rewrite status_is. change (status_signature_wrong_length =? status_ok) with false.
    sep_apply (data_at_data_at_ detail_share detail_type). unfold span_at. entailer!.
  - assert (right_length : Zlength signature_bytes = wire_signature_bytes).
    { unfold wire_signature_bytes. apply Int64.same_if_eq in H. change (Int.unsigned (Int.repr 131)) with 131 in H.
      apply repr_inj_unsigned64 in H; rep_lia. }
    pose proof (proj1 (Forall_Znth _ _) bytes_fit 0 ltac:(rewrite right_length; unfold wire_signature_bytes; lia))
      as first_fits.
    assert (first_small : 0 <= Znth 0 signature_bytes < 256) by (change 256 with (2 ^ 8); exact first_fits).
    unfold bytes_at. rewrite if_false by (rewrite right_length; unfold wire_signature_bytes; lia).
    forward. forward.
    { entailer!. rewrite right_length. unfold wire_signature_bytes. lia. }
    { entailer!. unfold byte_values. rewrite Znth_map by (rewrite right_length; unfold wire_signature_bytes; lia).
      simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    unfold byte_values at 1. rewrite Znth_map by (rewrite right_length; unfold wire_signature_bytes; lia).
    forward_if.
    + assert (bits_set : signature_reserved_bits (Znth 0 signature_bytes) <> 0).
      { intros no_bits. rewrite and_repr in H0. apply H0. f_equal.
        pose proof (reserved_bits_test (Znth 0 signature_bytes) first_small) as test.
        rewrite no_bits, Z.eqb_refl in test. apply Z.eqb_eq in test. exact test. }
      forward. forward.
      { entailer!. rewrite right_length. unfold wire_signature_bytes. lia. }
      { entailer!. unfold byte_values. rewrite Znth_map by (rewrite right_length; unfold wire_signature_bytes; lia).
        simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
      unfold byte_values at 1. rewrite Znth_map by (rewrite right_length; unfold wire_signature_bytes; lia).
      forward. forward.
      assert (status_is : wire_status signature_bytes = status_signature_reserved_bits_set).
      { unfold wire_status. rewrite right_length, Z.eqb_refl. apply Z.eqb_neq in bits_set. rewrite bits_set.
        reflexivity. }
      rewrite status_is. change (status_signature_reserved_bits_set =? status_ok) with false.
      sep_apply (data_at_data_at_ detail_share detail_type). unfold span_at, bytes_at.
      rewrite if_false by (rewrite right_length; unfold wire_signature_bytes; lia). entailer!.
    + assert (no_bits : signature_reserved_bits (Znth 0 signature_bytes) = 0).
      { pose proof (masked_byte_bounds (Znth 0 signature_bytes) first_small) as land_small.
        rewrite and_repr in H0. apply repr_inj_unsigned in H0; [| rep_lia | rep_lia].
        pose proof (reserved_bits_test (Znth 0 signature_bytes) first_small) as test.
        rewrite H0, Z.eqb_refl in test. symmetry in test. apply Z.eqb_eq in test. exact test. }
      forward.
      forward_call (parts, bytes_address, parts_share, bytes_share, signature_bytes).
      { rewrite right_length. unfold wire_signature_bytes. cancel. }
      forward.
      assert (status_is : wire_status signature_bytes = status_ok).
      { unfold wire_status. rewrite right_length, Z.eqb_refl, no_bits. reflexivity. }
      rewrite status_is. change (status_ok =? status_ok) with true.
      unfold span_at, bytes_at. rewrite if_false by (rewrite right_length; unfold wire_signature_bytes; lia).
      rewrite right_length. unfold wire_signature_bytes. entailer!.
Qed.

(* ---- The equation s G - e P = R ---- *)

Lemma body_equation_holds : semax_body Vprog Gprog f_p521_equation_holds equation_holds_spec.
Proof.
  start_function.
  rename H into response_length. rename H0 into response_fit. rename H1 into challenge_length.
  rename H2 into challenge_fit. rename H3 into nonce_holds. rename H4 into key_holds. rename H5 into tables_fit.
  pose proof (big_endian_value_fits response response_fit) as response_bounds.
  pose proof (big_endian_value_fits challenge_hash challenge_fit) as challenge_bounds.
  rewrite response_length in response_bounds. rewrite challenge_length in challenge_bounds.
  assert_PROP (field_compatible decoded_type (DOT _parts) decoded) as parts_compatible by entailer!.
  rewrite parts_are_two_encodings by assumption. Intros.
  forward_call (v_response, response_of_parts decoded, Tsh, decoded_share, response).
  { entailer!. simpl. rewrite response_length.
    rewrite field_compatible_field_address by auto with field_compatible. simpl nested_field_offset.
    rewrite isptr_offset_val_zero by auto. reflexivity. }
  { rewrite response_length. cancel. }
  rewrite response_length.
  forward_call (v_challenge_number, challenge, Tsh, challenge_share, challenge_hash).
  { entailer!. simpl. rewrite challenge_length. reflexivity. }
  { rewrite challenge_length. cancel. }
  rewrite challenge_length.
  forward_call (v_combination, v_response, v_challenge_number, key_point, Tsh, Tsh, Tsh, key_share,
    big_endian_value response, big_endian_value challenge_hash, key_limbs, key_numbers, tables, table_numbers, gv).
  { unfold public_number_bound. split; [lia |].
    apply (Z.lt_le_trans _ (2 ^ (8 * 66))); [lia | apply Z.pow_le_mono_r; lia]. }
  Intros result_limbs. rename H into result_holds.
  rewrite field_at_data_at. simpl nested_field_type.
  assert_PROP (field_compatible decoded_type (DOT _nonce_point) decoded) as nonce_compatible by entailer!.
  forward_call (v_combination, field_address decoded_type (DOT _nonce_point) decoded, Tsh, decoded_share, result_limbs,
    nonce_limbs, generator_minus_point table_numbers (big_endian_value response) (big_endian_value challenge_hash)
    key_numbers, nonce_numbers).
  forward.
  rewrite parts_are_two_encodings by assumption. rewrite field_at_data_at. simpl nested_field_type.
  sep_apply (data_at_data_at_ Tsh public_number_type (words (public_words (big_endian_value response))) v_response).
  sep_apply (data_at_data_at_ Tsh public_number_type (words (public_words (big_endian_value challenge_hash)))
    v_challenge_number).
  sep_apply (data_at_data_at_ Tsh jacobian_type (jacobian_words result_limbs) v_combination).
  cancel.
Qed.

(* ---- The verdict on R and s ---- *)

Lemma squeeze_blocks_fit : forall state count, Forall fits_byte (squeeze_blocks state count).
Proof.
  intros state count. revert state. induction count as [| rest induction_hypothesis]; intros state;
    cbn [squeeze_blocks]; [constructor |].
  apply Forall_app. split; [| apply induction_hypothesis].
  rewrite Forall_forall. intros byte inside. apply in_map_iff in inside as (position & <- & _).
  unfold state_byte, fits_byte. apply Z.mod_pos_bound. lia.
Qed.

(* The challenge is 32 bytes. *)
Lemma challenge_bytes_shape : forall nonce_point public_key message,
  Zlength (challenge_bytes nonce_point public_key message) = 32 /\
  Forall fits_byte (challenge_bytes nonce_point public_key message).
Proof.
  intros nonce_point public_key message. unfold challenge_bytes, draft_hash. split.
  - rewrite Zlength_correct, shake256_length. reflexivity.
  - unfold shake256. apply Forall_firstn. apply squeeze_blocks_fit.
Qed.

Lemma parts_status_range : forall nonce_point response, 0 <= parts_status nonce_point response <= 15.
Proof.
  intros nonce_point response. unfold parts_status.
  destruct (coordinate_error nonce_point); try (unfold status_nonce_coordinate_not_below_prime; lia).
  destruct (big_endian_value response <? group_order); [| unfold status_response_not_below_order; lia].
  destruct (y_of_parity _ _); unfold status_ok, status_nonce_not_on_curve; lia.
Qed.

(* Parts read have their point R. *)
Lemma nonce_point_of_parts_read : forall nonce_point response, parts_status nonce_point response = status_ok ->
  exists nonce, nonce_point_of nonce_point = Some nonce.
Proof.
  intros nonce_point response parts_read. unfold parts_status, nonce_point_of in *.
  destruct (coordinate_error nonce_point); try discriminate.
  destruct (big_endian_value response <? group_order); try discriminate.
  destruct (y_of_parity _ _); [eexists; reflexivity | discriminate].
Qed.

Lemma body_verify_parts : semax_body Vprog Gprog f_p521_verify_parts verify_parts_spec.
Proof.
  start_function.
  rename H into message_fits. rename H0 into nonce_length. rename H1 into nonce_fit. rename H2 into response_length.
  rename H3 into response_fit. rename H4 into key_holds. rename H5 into tables_fit.
  unfold verify_constants, point_constants. Intros.
  forward_call (decoded, decoded_share, nonce_point, response, gv).
  Intros nonce_limbs. rename H into nonce_holds.
  pose proof (parts_status_range nonce_point response) as status_range.
  destruct (Z.eq_dec (parts_status nonce_point response) status_ok) as [parts_read | parts_refused].
  2: { forward_if.
       - forward. Exists nonce_limbs. unfold parts_verdict. rewrite (proj2 (Z.eqb_neq _ _) parts_refused).
         unfold verify_constants, point_constants. entailer!.
       - exfalso. apply parts_refused. exact H. }
  forward_if; [rewrite parts_read in H; contradiction |].
  destruct (nonce_point_of_parts_read nonce_point response parts_read) as [nonce_numbers nonce_read].
  specialize (nonce_holds parts_read nonce_numbers nonce_read).
  unfold decoded_after. rewrite parts_read. change (status_ok =? status_ok) with true. Intros.
  assert_PROP (field_compatible decoded_type (DOT _parts) decoded) as parts_compatible by entailer!.
  rewrite parts_are_two_encodings by assumption. Intros.
  assert_PROP (field_compatible decoded_type [StructField _nonce_point; StructField _parts] decoded)
    as nonce_compatible by entailer!.
  forward_call (v_challenge, Tsh, nonce_point_of_parts decoded, decoded_share, nonce_point, key_encoding,
    encoding_share, point_encoding key_numbers, message_span, span_share, message, gv).
  { entailer!. simpl. rewrite field_compatible_field_address by assumption.
    change (nested_field_offset decoded_type [StructField _nonce_point; StructField _parts]) with 0.
    rewrite !isptr_offset_val_zero by auto. reflexivity. }
  { unfold point_encoding. apply bytes_of_number_fit. lia. }
  set (challenge := challenge_bytes nonce_point (point_encoding key_numbers) (hashed_bytes message)).
  destruct (challenge_bytes_shape nonce_point (point_encoding key_numbers) (hashed_bytes message))
    as [challenge_length challenge_fit].
  fold challenge in challenge_length, challenge_fit.
  sep_apply (derives_refl' _ _ (eq_sym (parts_are_two_encodings decoded_share nonce_point response decoded
    parts_compatible))).
  forward_call (decoded, v_challenge, key_point, decoded_share, Tsh, key_point_share, nonce_point, response,
    nonce_limbs, nonce_numbers, challenge, key_limbs, key_numbers, tables, table_numbers, gv).
  { unfold point_constants. cancel. }
  forward_if (temp _t'3
    (Vint (Int.repr (parts_verdict table_numbers key_numbers (hashed_bytes message) nonce_point response)))).
  - forward. entailer!. unfold parts_verdict. rewrite parts_read, nonce_read.
    change (status_ok =? status_ok) with true. fold challenge.
    destruct (is_affine_point _ _); [reflexivity | exfalso; apply H0; reflexivity].
  - forward. entailer!. unfold parts_verdict. rewrite parts_read, nonce_read.
    change (status_ok =? status_ok) with true. fold challenge.
    destruct (is_affine_point _ _); [discriminate | reflexivity].
  - forward. Exists nonce_limbs. unfold decoded_after. rewrite parts_read. change (status_ok =? status_ok) with true.
    unfold verify_constants, point_constants.
    rewrite parts_are_two_encodings by assumption. entailer!.
Qed.

(* ---- The signature of the wire, under a key read ---- *)

(* The fields of the signature as the code reads it, in a place of its own, and the four bytes between its parts and
   R that the alignment of R leaves. *)
Lemma decoded_is_its_fields : forall sh decoded,
  data_at_ sh decoded_type decoded
  = (field_at_ sh decoded_type (DOT _parts) decoded * spacer sh 132 136 decoded *
     field_at_ sh decoded_type (DOT _nonce_point) decoded * field_at_ sh decoded_type (DOT _response) decoded)%logic.
Proof.
  intros sh decoded.
  change (data_at_ sh decoded_type decoded) with (data_at sh decoded_type (default_val decoded_type) decoded).
  unfold_data_at (data_at sh decoded_type _ decoded). rewrite !sepcon_assoc. reflexivity.
Qed.

(* The length of a signature read from the wire, and the bytes of its two parts. *)
Lemma wire_read_parts : forall signature, Forall fits_byte signature -> wire_status signature = status_ok ->
  Zlength signature = 131 /\
  (Zlength (nonce_point_bytes signature) = 66 /\ Forall fits_byte (nonce_point_bytes signature)) /\
  (Zlength (response_bytes signature) = 66 /\ Forall fits_byte (response_bytes signature)).
Proof.
  intros signature signature_fit wire_read.
  assert (signature_length_is : Zlength signature = 131).
  { unfold wire_status in wire_read. destruct (Zlength signature =? wire_signature_bytes) eqn:length_test;
      cbn [negb] in wire_read; [apply Z.eqb_eq in length_test; exact length_test | discriminate]. }
  pose proof (proj1 (Forall_Znth _ _) signature_fit 0 ltac:(lia)) as first_fits.
  unfold fits_byte in first_fits. change (2 ^ 8) with 256 in first_fits.
  assert (top_bit : 0 <= Znth 0 signature / 128 < 2)
    by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  split; [exact signature_length_is | split].
  - unfold nonce_point_bytes. split; [rewrite Zlength_cons, Zlength_sublist by lia; lia |].
    constructor; [| apply Forall_sublist; exact signature_fit].
    pose proof (Z.mod_pos_bound (Znth 0 signature) 2 ltac:(lia)). unfold fits_byte. change (2 ^ 8) with 256. lia.
  - unfold response_bytes. split; [rewrite Zlength_cons, Zlength_sublist by lia; lia |].
    constructor; [| apply Forall_sublist; exact signature_fit].
    pose proof (Z.mod_pos_bound (Znth 0 signature / 2) 2 ltac:(lia)). unfold fits_byte.
    change (2 ^ 8) with 256. lia.
Qed.

Lemma body_decode_signature : semax_body Vprog Gprog f_p521_decode_signature decode_signature_spec.
Proof.
  start_function.
  rename H into signature_fit. rename H0 into signature_length.
  rewrite decoded_is_its_fields. Intros.
  assert_PROP (field_compatible decoded_type (DOT _parts) decoded) as parts_compatible by entailer!.
  rewrite (field_at__data_at_ decoded_share decoded_type (DOT _parts)). simpl nested_field_type.
  forward_call (field_address decoded_type (DOT _parts) decoded, signature, detail, decoded_share, span_share,
    bytes_share, detail_share, bytes_address, signature_bytes).
  { entailer!. simpl. rewrite field_compatible_field_address by assumption. reflexivity. }
  assert (wire_range : 0 <= wire_status signature_bytes <= 15)
    by (unfold wire_status, status_signature_wrong_length, status_signature_reserved_bits_set, status_ok;
        repeat (destruct (_ =? _)); cbn [negb]; lia).
  destruct (Z.eq_dec (wire_status signature_bytes) status_ok) as [wire_read | wire_refused].
  2: { forward_if.
       - forward. Exists (zero_limbs, zero_limbs).
         unfold signature_status, decoded_read. rewrite (proj2 (Z.eqb_neq _ _) wire_refused). cbn [negb].
         rewrite decoded_is_its_fields, (field_at__data_at_ decoded_share decoded_type (DOT _parts)).
         simpl nested_field_type. entailer!.
       - exfalso. apply wire_refused. assumption. }
  forward_if.
  { exfalso. match goal with found : wire_status signature_bytes <> _ |- _ => apply found end. exact wire_read. }
  rewrite wire_read. change (status_ok =? status_ok) with true.
  change parts_type with (nested_field_type decoded_type (DOT _parts)).
  rewrite <- (field_at_data_at decoded_share decoded_type (DOT _parts)).
  destruct (wire_read_parts signature_bytes signature_fit wire_read)
    as (signature_length_is & (nonce_length & nonce_fit) & (response_length & response_fit)).
  forward_call (decoded, decoded_share, nonce_point_bytes signature_bytes, response_bytes signature_bytes, gv).
  { unfold decoded_before. cancel. }
  Intros nonce_limbs.
  forward.
  Exists nonce_limbs.
  unfold signature_status, decoded_read. rewrite wire_read. change (status_ok =? status_ok) with true. cbn [negb].
  entailer!.
Qed.

Lemma body_verify_wire : semax_body Vprog Gprog f_p521_verify_wire verify_wire_spec.
Proof.
  start_function.
  rename H into message_fits. rename H0 into key_holds. rename H1 into signature_fit. rename H2 into signature_length.
  rename H3 into tables_fit.
  unfold verify_constants, point_constants. Intros.
  forward_call (v_key_point, public_key, Tsh, key_share, key_limbs, key_numbers, gv).
  forward_if.
  - forward. unfold verify_status. destruct (is_on_curve key_numbers); [discriminate |].
    unfold verify_constants, point_constants. entailer!.
  - assert (key_on_curve : is_on_curve key_numbers = true)
      by (destruct (is_on_curve key_numbers); [reflexivity | exfalso; apply H; reflexivity]).
    change (data_at_ Tsh (Tstruct _p521_decoded_signature noattr) v_decoded) with (data_at_ Tsh decoded_type v_decoded).
    rewrite decoded_is_its_fields. Intros.
    assert_PROP (field_compatible decoded_type (DOT _parts) v_decoded) as parts_compatible by entailer!.
    rewrite (field_at__data_at_ Tsh decoded_type (DOT _parts)). simpl nested_field_type.
    forward_call (field_address decoded_type (DOT _parts) v_decoded, signature, detail, Tsh, signature_span_share,
      signature_share, detail_share, signature_address, signature_bytes).
    { entailer!. simpl. rewrite field_compatible_field_address by assumption. reflexivity. }
    assert (wire_range : 0 <= wire_status signature_bytes <= 15)
      by (unfold wire_status, status_signature_wrong_length, status_signature_reserved_bits_set, status_ok;
          repeat (destruct (_ =? _)); cbn [negb]; lia).
    destruct (Z.eq_dec (wire_status signature_bytes) status_ok) as [wire_read | wire_refused].
    2: { forward_if.
         - forward. rewrite (proj2 (Z.eqb_neq _ _) wire_refused).
           unfold verify_status. rewrite key_on_curve. cbn [negb]. rewrite (proj2 (Z.eqb_neq _ _) wire_refused).
           cbn [negb]. unfold verify_constants, point_constants.
           change (data_at_ Tsh (Tstruct _p521_decoded_signature noattr) v_decoded)
             with (data_at_ Tsh decoded_type v_decoded).
           rewrite decoded_is_its_fields, (field_at__data_at_ Tsh decoded_type (DOT _parts)). simpl nested_field_type.
           entailer!.
         - exfalso. apply wire_refused. exact H0. }
    forward_if; [rewrite wire_read in H0; contradiction |].
    rewrite wire_read. change (status_ok =? status_ok) with true.
    change parts_type with (nested_field_type decoded_type (DOT _parts)).
    rewrite <- (field_at_data_at Tsh decoded_type (DOT _parts)).
    assert_PROP (field_compatible key_type [] public_key) as key_compatible by entailer!.
    assert (encoding_compatible : field_compatible key_type (DOT _internal_encoding) public_key)
      by auto with field_compatible.
    unfold key_values. rewrite key_is_three_arrays. Intros.
    destruct (wire_read_parts signature_bytes signature_fit wire_read)
      as (signature_length_is & (nonce_length & nonce_fit) & (response_length & response_fit)).
    forward_call (v_decoded, v_key_point, field_address key_type (DOT _internal_encoding) public_key, message_span,
      Tsh, Tsh, key_share, message_span_share, message, nonce_point_bytes signature_bytes,
      response_bytes signature_bytes, key_limbs, key_numbers, tables, table_numbers, gv).
    { unfold decoded_before, verify_constants, point_constants. cancel. }
    Intros nonce_limbs.
    forward.
    unfold verify_status. rewrite key_on_curve, wire_read. change (status_ok =? status_ok) with true. cbn [negb].
    unfold decoded_after, verify_constants, point_constants.
    change (data_at_ Tsh (Tstruct _p521_decoded_signature noattr) v_decoded) with (data_at_ Tsh decoded_type v_decoded).
    rewrite decoded_is_its_fields. unfold key_values. rewrite key_is_three_arrays.
    destruct (parts_status _ _ =? status_ok).
    + sep_apply (field_at_field_at_ Tsh decoded_type (DOT _parts)).
      sep_apply (field_at_field_at_ Tsh decoded_type (DOT _nonce_point)).
      sep_apply (field_at_field_at_ Tsh decoded_type (DOT _response)).
      entailer!.
    + sep_apply (field_at_field_at_ Tsh decoded_type (DOT _parts)). entailer!.
Qed.

(* ---- `p521_schnorr_verify` ---- *)

Lemma body_schnorr_verify : semax_body Vprog Gprog f_p521_schnorr_verify schnorr_verify_spec.
Proof.
  start_function.
  rename H into key_holds. rename H0 into message_fit. rename H1 into message_length. rename H2 into message_pointer.
  rename H3 into signature_fit. rename H4 into signature_length. rename H5 into detail_pointer.
  rename H6 into tables_fit.
  forward_call (detail, v_own_detail, detail_share).
  forward. forward. forward. forward.
  sep_apply (data_at_data_at_ (used_detail_share detail_share detail) detail_type no_detail
    (used_detail detail v_own_detail)).
  forward_call (public_key, v_message_span, v_signature_span, used_detail detail v_own_detail, key_share, Tsh, Tsh,
    signature_share, used_detail_share detail_share detail, key_limbs, key_numbers,
    (message_share, message, message_bytes), signature, signature_bytes, tables, table_numbers, gv).
  { unfold hashed_bytes_at. cbn [fst snd]. cancel. }
  { split; [split; [assumption | split; [assumption | split; assumption]] |].
    unfold used_detail_share. destruct (eq_dec detail nullval); auto with share. }
  forward.
  unfold hashed_bytes_at, hashed_span. cbn [fst snd hashed_bytes].
  Exists (default_val detail_type).
  unfold used_detail_share, used_detail, unused_detail, detail_given, span_at.
  destruct (eq_dec detail nullval); entailer!.
Qed.

(* For a key that `p521_schnorr_public_key_parse` read from its bytes, the library accepts exactly the signatures
   that `accepted_by_c` accepts. *)
Theorem verify_status_is_accepted_by_c : forall table_numbers key message signature key_numbers,
  read_key (Zlength key) key = key_read key_numbers ->
  (verify_status table_numbers key_numbers message signature = status_ok <->
   accepted_by_c table_numbers key message signature = true).
Proof.
  intros table_numbers key message signature key_numbers key_was_read.
  unfold read_key in key_was_read. unfold accepted_by_c.
  destruct (Zlength key =? 66); [| discriminate]. cbn [negb].
  destruct (decoded_point key) as [error [numbers |]]; [| discriminate].
  injection key_was_read as numbers_are_the_key. subst numbers. cbn [snd].
  rewrite Z.eqb_eq. reflexivity.
Qed.
