(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The encodings in C: writing and reading a point, and cutting a signature into its two halves and back. From
   src/encoding.h, with the copy of bytes of src/bytes.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs FieldBytes PointFormulas PointMemory PointSpecs
  PointSteps EncodingSpecs EncodingValues.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Lemma body_copy_bytes : semax_body Vprog Gprog f_p521_copy_bytes copy_bytes_spec.
Proof.
  start_function. rename H0 into all_fit.
  forward_for_simple_bound count (EX copied : Z,
    PROP ()
    LOCAL (temp _destination destination; temp _source source;
           temp _length_bytes (Vlong (Int64.repr count)))
    SEP (data_at destination_share (tarray tuchar count)
           (byte_values (sublist 0 copied bytes) ++ Zrepeat Vundef (count - copied)) destination;
         data_at source_share (tarray tuchar count) (byte_values bytes) source))%assert.
  - entailer!. rewrite data_at__tarray. apply derives_refl.
  - forward.
    { entailer!. rewrite Znth_byte_values by lia. apply byte_is_int, byte_at_fits; auto; lia. }
    rewrite Znth_byte_values by lia.
    forward.
    entailer!. apply derives_refl'. f_equal.
    pose proof (byte_at_fits bytes i all_fit ltac:(lia)) as this_fits. unfold fits_byte in this_fits.
    unfold byte_values. list_simplify.
  - entailer!. apply derives_refl'. f_equal. unfold byte_values. list_solve.
Qed.

Lemma body_encode_point : semax_body Vprog Gprog f_p521_encode_point encode_point_spec.
Proof.
  start_function. rename H into limbs_hold.
  destruct limbs as [x_limbs y_limbs]. destruct numbers as [x y]. destruct limbs_hold as [x_held y_held].
  cbn [fst snd] in x_held, y_held.
  rewrite affine_is_its_elements. cbn [fst snd]. elements_are_there affine_type point.
  pose proof (holds_tight _ _ x_held). pose proof (holds_tight _ _ y_held). Intros.
  forward_call (encoding, affine_x_of point, encoding_share, point_share, x_limbs); finish_call.
  Intros numbers. rename H4 into all_fit. rename H3 into has_sixty_six. rename H5 into is_x.
  rewrite (proj2 x_held) in is_x.
  destruct (encoding_from_coordinate numbers x y has_sixty_six all_fit is_x) as [first_is_small is_encoding].
  pose proof (byte_at_fits numbers 0 all_fit ltac:(lia)) as first_fits.
  forward_call (affine_y_of point, point_share, y_limbs); finish_call.
  rewrite (holds_is_odd _ _ y_held).
  forward.
  { entailer!. rewrite Znth_byte_values by lia. now apply byte_is_int. }
  rewrite Znth_byte_values by lia.
  forward.
  rewrite affine_is_its_elements. cbn [fst snd]. entailer!. unfold fits_byte in first_fits.
  rewrite byte_with_parity by lia. rewrite is_encoding. apply derives_refl.
Qed.

Lemma body_decode_coordinate : semax_body Vprog Gprog f_p521_decode_coordinate decode_coordinate_spec.
Proof.
  start_function. rename H into has_sixty_six. rename H0 into all_fit.
  pose proof (byte_at_fits bytes 0 all_fit ltac:(lia)) as first_fits.
  forward.
  { entailer!. rewrite Znth_byte_values by lia. now apply byte_is_int. }
  rewrite Znth_byte_values by lia.
  forward_if (has_reserved_bits bytes = false).
  { match goal with tested : _ <> Int.repr 0 |- _ => apply (reserved_bits_are_set bytes first_fits) in tested as
    is_set end.
    forward. Exists zero_limbs. unfold coordinate_error. rewrite is_set. entailer!. }
  { match goal with tested : _ = Int.repr 0 |- _ => apply (reserved_bits_are_clear bytes first_fits) in tested as
    is_clear end.
    forward. entailer!. }
  Intros. match goal with known : has_reserved_bits bytes = false |- _ => rename known into is_clear end.
  forward_call (v_x_bytes, encoding, Tsh, encoding_share, bytes, 66).
  forward.
  { entailer!. rewrite Znth_byte_values by lia. now apply byte_is_int. }
  rewrite Znth_byte_values by lia.
  forward.
  rewrite Int.zero_ext_idem, byte_without_parity, (first_byte_replaced bytes 66) by (auto; lia).
  destruct (coordinate_bytes_fit bytes has_sixty_six all_fit) as [new_length new_fit].
  forward_call (x_coordinate, v_x_bytes, x_share, Tsh, Znth 0 bytes mod 128 :: sublist 1 66 bytes).
  fold (point_coordinate bytes). Intros limbs.
  match goal with known : point_coordinate bytes < field_prime -> _ |- _ => rename known into is_coordinate end.
  forward_if (point_coordinate bytes <? field_prime = true).
  { know_the_answer is_below. forward. Exists zero_limbs. unfold coordinate_error. rewrite is_clear, is_below.
    entailer!. }
  { know_the_answer is_below. forward. entailer!. }
  Intros. match goal with known : (_ <? _) = true |- _ => rename known into is_below end.
  rewrite is_below. destruct (is_coordinate (proj1 (Z.ltb_lt _ _) is_below)) as [is_tight_element same_number].
  forward.
  { entailer!. rewrite Znth_byte_values by lia. now apply byte_is_int. }
  rewrite Znth_byte_values by lia.
  forward.
  forward.
  Exists limbs. unfold coordinate_error. rewrite is_clear, is_below.
  rewrite (parity_of_byte _ first_fits). fold (point_parity bytes). entailer!.
  rewrite <- same_number. now apply holds_itself.
Qed.

Lemma body_decode_point : semax_body Vprog Gprog f_p521_decode_point decode_point_spec.
Proof.
  start_function. rename H into has_sixty_six. rename H0 into all_fit. fold field_element_type.
  forward.
  forward_call (v_x_coordinate, v_y_is_odd, encoding, Tsh, Tsh, encoding_share, bytes).
  Intros x_limbs. match goal with known : coordinate_error bytes = point_is_read -> _ |- _ => rename known into
    x_is_read end.
  forward_if (coordinate_error bytes = point_is_read).
  { destruct (coordinate_error bytes) eqn:refused; [exfalso; congruence | ..]; Intros;
      forward; Exists (zero_limbs, zero_limbs); unfold decoded_point; rewrite refused; cbn [fst snd]; entailer!. }
  { destruct (coordinate_error bytes) eqn:refused; [forward; entailer!; reflexivity | discriminate ..]. }
  Intros. match goal with known : coordinate_error bytes = _ |- _ => rename known into is_read end.
  rewrite is_read. specialize (x_is_read is_read). Intros.
  forward.
  forward_call (point, v_x_coordinate, point_share, Tsh, x_limbs, point_coordinate bytes, point_parity bytes, gv).
  Intros y_limbs.
  match goal with known : forall y, y_of_parity _ _ = Some y -> _ |- _ => rename known into y_is_held end.
  destruct (y_of_parity (point_coordinate bytes) (point_parity bytes)) as [y|] eqn:y_is.
  - forward_if; [exfalso; discriminate|].
    forward. Exists (x_limbs, y_limbs). unfold decoded_point. rewrite is_read, y_is. cbn [fst snd]. entailer!.
    intros numbers is_point. injection is_point as <-. exact (conj x_is_read (y_is_held y eq_refl)).
  - forward_if; [|exfalso; match goal with known : _ <> Int.zero |- _ => now apply known end].
    forward. Exists (zero_limbs, zero_limbs). unfold decoded_point. rewrite is_read, y_is. cbn [fst snd]. entailer!.
Qed.

(* ---- The two halves of a signature ---- *)

Lemma parts_are_two_arrays : forall sh nonce_point response parts,
  data_at sh parts_type (nonce_point, response) parts
  = (data_at sh (tarray tuchar 66) nonce_point (field_address parts_type (DOT _nonce_point) parts) *
     data_at sh (tarray tuchar 66) response (field_address parts_type (DOT _response) parts))%logic.
Proof.
  intros sh nonce_point response parts. unfold_data_at (data_at sh parts_type _ parts).
  rewrite !field_at_data_at. simpl nested_field_type. reflexivity.
Qed.

Lemma cut_bytes : forall sh front_count count (front back : list val) address,
  Zlength front = front_count -> Zlength back = count - front_count ->
  data_at sh (tarray tuchar count) (front ++ back) address
  = (data_at sh (tarray tuchar front_count) front address *
     data_at sh (tarray tuchar (count - front_count)) back
       (field_address0 (tarray tuchar count) (SUB front_count) address))%logic.
Proof. intros. now apply split2_data_at_Tarray_app. Qed.

Lemma byte_values_length : forall bytes, Zlength (byte_values bytes) = Zlength bytes.
Proof. intros. apply Zlength_map. Qed.

Lemma body_split_signature : semax_body Vprog Gprog f_p521_split_signature split_signature_spec.
Proof.
  start_function. rename H into has_all. rename H0 into all_fit.
  pose proof (byte_at_fits bytes 0 all_fit ltac:(lia)) as first_fits.
  assert_PROP (field_compatible (tarray tuchar 131) [] wire) as wire_there by entailer!.
  assert_PROP (field_compatible parts_type [] parts) as parts_there by entailer!.
  assert (nonce_there : field_compatible parts_type (DOT _nonce_point) parts) by auto with field_compatible.
  assert (response_there : field_compatible parts_type (DOT _response) parts) by auto with field_compatible.
  change (data_at_ parts_share parts_type parts)
    with (data_at parts_share parts_type (Zrepeat Vundef 66, [Vundef] ++ Zrepeat Vundef 65) parts).
  rewrite parts_are_two_arrays.
  assert (bytes_are_two : byte_values bytes = byte_values (sublist 0 66 bytes) ++ byte_values (sublist 66 131 bytes)).
  { unfold byte_values. rewrite <- map_app. f_equal. rewrite <- sublist_split by lia. now rewrite sublist_same by lia. }
  pose proof (cut_bytes wire_share 66 131 (byte_values (sublist 0 66 bytes)) (byte_values (sublist 66 131 bytes))
    wire) as cut.
  rewrite !byte_values_length, !Zlength_sublist in cut by lia. specialize (cut eq_refl eq_refl).
  rewrite <- bytes_are_two in cut. rewrite cut. Intros.
  change (131 - 66) with 65 in *.
  assert (front_fits : Forall fits_byte (sublist 0 66 bytes)) by now apply Forall_sublist.
  assert (back_fits : Forall fits_byte (sublist 66 131 bytes)) by now apply Forall_sublist.
  forward_call (field_address parts_type (DOT _nonce_point) parts, wire, parts_share, wire_share, sublist 0 66 bytes,
    66).
  { entailer!. simpl. unfold field_address. rewrite if_true by assumption. reflexivity. }
  { rewrite Zlength_sublist by lia. reflexivity. }
  forward.
  { entailer!. rewrite Znth_byte_values by (rewrite Zlength_sublist by lia; lia).
    rewrite Znth_sublist by lia. now apply byte_is_int. }
  rewrite Znth_byte_values by (rewrite Zlength_sublist by lia; lia). rewrite Znth_sublist by lia. rewrite Z.add_0_r.
  change (data_at parts_share (tarray tuchar 66) (byte_values (sublist 0 66 bytes))
    (field_address parts_type (DOT _nonce_point) parts))
    with (data_at parts_share (nested_field_type parts_type (DOT _nonce_point)) (byte_values (sublist 0 66 bytes))
            (field_address parts_type (DOT _nonce_point) parts)).
  rewrite <- field_at_data_at.
  forward.
  rewrite Int.zero_ext_idem, point_bits_of_byte, (first_byte_replaced _ 66) by
    (auto; rewrite ?Zlength_sublist by lia; lia).
  rewrite sublist_sublist, Z.add_0_r by lia. change (66 + 0) with 66. fold (nonce_point_bytes bytes).
  assert_PROP (field_compatible (tarray tuchar 66) [] (field_address parts_type (DOT _response) parts))
    as response_array_there by entailer!.
  rewrite (cut_bytes parts_share 1 66 [Vundef] (Zrepeat Vundef 65)) by reflexivity. change (66 - 1) with 65. Intros.
  assert (tail_there : field_compatible0 (tarray tuchar 66) (SUB 1) (field_address parts_type (DOT _response) parts))
    by auto with field_compatible.
  assert (rest_there : field_compatible0 (tarray tuchar 131) (SUB 66) wire) by auto with field_compatible.
  forward_call (field_address0 (tarray tuchar 66) (SUB 1) (field_address parts_type (DOT _response) parts),
                field_address0 (tarray tuchar 131) (SUB 66) wire, parts_share, wire_share, sublist 66 131 bytes, 65).
  { entailer!. rewrite !field_address0_offset, !field_address_offset by assumption. simpl.
    rewrite ?offset_offset_val. reflexivity. }
  { rewrite Zlength_sublist by lia. reflexivity. }
  forward.
  { entailer!. rewrite Znth_byte_values by (rewrite Zlength_sublist by lia; lia).
    rewrite Znth_sublist by lia. now apply byte_is_int. }
  rewrite Znth_byte_values by (rewrite Zlength_sublist by lia; lia). rewrite Znth_sublist by lia. rewrite Z.add_0_r.
  (* The response is one array again, whose first byte is to be written. *)
  assert_PROP (Zlength (byte_values (sublist 66 131 bytes)) = 66 - 1) as rest_length by entailer!.
  pose proof (cut_bytes parts_share 1 66 [Vundef] (byte_values (sublist 66 131 bytes))
                (field_address parts_type (DOT _response) parts) eq_refl rest_length) as response_joined.
  change (66 - 1) with 65 in response_joined.
  sep_apply (derives_refl' _ _ (eq_sym response_joined)).
  sep_apply (derives_refl' _ _ (eq_sym cut)).
  change (data_at parts_share (tarray tuchar 66) ([Vundef] ++ byte_values (sublist 66 131 bytes))
            (field_address parts_type (DOT _response) parts))
    with (data_at parts_share (nested_field_type parts_type (DOT _response))
      ([Vundef] ++ byte_values (sublist 66 131 bytes))
            (field_address parts_type (DOT _response) parts)).
  rewrite <- field_at_data_at.
  forward.
  rewrite Int.zero_ext_idem, response_bit_of_byte by (auto; lia).
  rewrite upd_Znth_app1 by (change (Zlength [Vundef]) with 1; lia).
  change (upd_Znth 0 [Vundef] (Vint (Int.repr (Znth 0 bytes / 2 mod 2))) ++ byte_values (sublist 66 131 bytes))
    with (byte_values (response_bytes bytes)).
  unfold parts_values. rewrite parts_are_two_arrays, !field_at_data_at. simpl nested_field_type. entailer!.
Qed.

Lemma body_join_signature : semax_body Vprog Gprog f_p521_join_signature join_signature_spec.
Proof.
  start_function. rename H into nonce_length. rename H0 into nonce_fits. rename H1 into response_length.
  rename H2 into response_fits. rename H3 into no_reserved_bits. rename H4 into response_is_small.
  pose proof (byte_at_fits nonce_point 0 nonce_fits ltac:(lia)) as nonce_first_fits.
  pose proof (byte_at_fits response 0 response_fits ltac:(lia)) as response_first_fits.
  assert_PROP (field_compatible (tarray tuchar 131) [] wire) as wire_there by entailer!.
  assert_PROP (field_compatible parts_type [] parts) as parts_there by entailer!.
  assert (nonce_there : field_compatible parts_type (DOT _nonce_point) parts) by auto with field_compatible.
  assert (response_there : field_compatible parts_type (DOT _response) parts) by auto with field_compatible.
  unfold parts_values. rewrite parts_are_two_arrays.
  assert (response_is_two : byte_values response = byte_values (sublist 0 1 response) ++ byte_values
    (sublist 1 66 response)).
  { unfold byte_values. rewrite <- map_app. f_equal. rewrite <- sublist_split by lia. now rewrite sublist_same by lia. }
  pose proof (cut_bytes parts_share 1 66 (byte_values (sublist 0 1 response)) (byte_values (sublist 1 66 response))
                (field_address parts_type (DOT _response) parts)) as cut.
  rewrite !byte_values_length, !Zlength_sublist in cut by lia. specialize (cut eq_refl eq_refl).
  rewrite <- response_is_two in cut. change (66 - 1) with 65 in *.
  change (data_at_ wire_share (tarray tuchar 131) wire)
    with (data_at wire_share (tarray tuchar 131) (Zrepeat Vundef 66 ++ Zrepeat Vundef 65) wire).
  rewrite (cut_bytes wire_share 66 131 (Zrepeat Vundef 66) (Zrepeat Vundef 65)) by reflexivity.
  change (131 - 66) with 65. Intros.
  assert_PROP (field_compatible (tarray tuchar 66) [] (field_address parts_type (DOT _response) parts))
    as response_array_there by entailer!.
  rewrite cut. Intros.
  assert (tail_there : field_compatible0 (tarray tuchar 66) (SUB 1) (field_address parts_type (DOT _response) parts))
    by auto with field_compatible.
  assert (rest_there : field_compatible0 (tarray tuchar 131) (SUB 66) wire) by auto with field_compatible.
  forward_call (wire, field_address parts_type (DOT _nonce_point) parts, wire_share, parts_share, nonce_point, 66).
  { entailer!. rewrite !field_address_offset by assumption. reflexivity. }
  assert (tail_fits : Forall fits_byte (sublist 1 66 response)) by now apply Forall_sublist.
  forward_call (field_address0 (tarray tuchar 131) (SUB 66) wire,
                field_address0 (tarray tuchar 66) (SUB 1) (field_address parts_type (DOT _response) parts),
                wire_share, parts_share, sublist 1 66 response, 65).
  { entailer!. rewrite !field_address0_offset, !field_address_offset by assumption. simpl.
    rewrite ?offset_offset_val. reflexivity. }
  { rewrite Zlength_sublist by lia. reflexivity. }
  sep_apply (derives_refl' _ _ (eq_sym cut)).
  (* The wire is one array again, whose first byte is to be written. *)
  assert_PROP (Zlength (byte_values nonce_point) = 66 /\ Zlength (byte_values (sublist 1 66 response)) = 131 - 66)
    as lengths by entailer!.
  destruct lengths as [front_length back_length].
  sep_apply (derives_refl' _ _ (eq_sym (cut_bytes wire_share 66 131 _ _ wire front_length back_length))).
  change (data_at parts_share (tarray tuchar 66) (byte_values response)
    (field_address parts_type (DOT _response) parts))
    with (data_at parts_share (nested_field_type parts_type (DOT _response)) (byte_values response)
            (field_address parts_type (DOT _response) parts)).
  rewrite <- field_at_data_at.
  assert (joined_wire : byte_values nonce_point ++ byte_values (sublist 1 66 response)
                        = byte_values (nonce_point ++ sublist 1 66 response))
    by (unfold byte_values; now rewrite map_app).
  rewrite joined_wire.
  assert (wire_length : Zlength (nonce_point ++ sublist 1 66 response) = 131)
    by (rewrite Zlength_app, Zlength_sublist by lia; lia).
  forward.
  { entailer!. rewrite Znth_byte_values, Znth_app1 by lia. now apply byte_is_int. }
  rewrite Znth_byte_values, Znth_app1 by lia.
  forward.
  { entailer!. rewrite Znth_byte_values by lia. now apply byte_is_int. }
  rewrite Znth_byte_values by lia.
  forward.
  assert (reserved_are_zero : Znth 0 nonce_point mod 128 / 2 = 0).
  { unfold has_reserved_bits in no_reserved_bits. apply Bool.negb_false_iff in no_reserved_bits. now apply Z.eqb_eq. }
  unfold fits_byte in response_first_fits.
  rewrite Int.zero_ext_idem, joined_byte, (first_byte_replaced _ 131) by (auto; lia).
  replace (sublist 1 131 (nonce_point ++ sublist 1 66 response)) with (sublist 1 66 nonce_point ++ sublist 1 66
    response)
    by list_solve.
  fold (joined_bytes nonce_point response).
  unfold parts_values. rewrite parts_are_two_arrays, !field_at_data_at. simpl nested_field_type. entailer!.
Qed.
