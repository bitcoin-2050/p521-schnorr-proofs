(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The hashes of the draft in src/transcript.h and the challenge of src/verify.h: a length on eight bytes,
   a field after its length, the start of every hash, the hash of a list of fields and the challenge. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import SpecificationShake SpongeBytes Program Specs KeccakValues KeccakSteps
  SpongeValues Sponge.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Nat.modulo : simpl never.
Local Arguments Nat.div : simpl never.

(* Byte `place` of a length on eight bytes, the most significant first. *)
Lemma u64_bytes_Znth (value place : Z) :
  0 <= place < 8 -> Znth place (u64_bytes value) = value / 2 ^ (8 * (7 - place)) mod 2 ^ 8.
Proof.
  intros is_place.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/ place = 7)
    as is_one_of by lia.
  repeat destruct is_one_of as [is_this | is_one_of]; subst place; reflexivity.
Qed.

Lemma u64_bytes_Zlength (value : Z) : Zlength (u64_bytes value) = 8.
Proof. reflexivity. Qed.

Lemma u64_bytes_fit (value : Z) : Forall fits_byte (u64_bytes value).
Proof.
  apply Forall_forall. intros byte is_byte. unfold u64_bytes in is_byte. apply in_map_iff in is_byte.
  destruct is_byte as [position [is_value _]]. subst byte. unfold fits_byte. apply Z.mod_pos_bound. lia.
Qed.

(* The shift of byte `place` of a length, as the library computes it on words of 32 bits. *)
Lemma shift_of_length_byte (place : Z) :
  0 <= place < 8 -> Int.mul (Int.repr 8) (Int.sub (Int.sub (Int.repr 8) (Int.repr 1)) (Int.repr place)) =
  Int.repr (8 * (7 - place)).
Proof. intros is_place. rewrite !sub_repr, mul_repr. reflexivity. Qed.

(* Byte `place` of a length, as the library computes and stores it. *)
Lemma length_byte_stored (value place : Z) :
  0 <= value <= Int64.max_unsigned -> 0 <= place < 8 ->
  Int.zero_ext 8 (Int.zero_ext 8 (Int.repr (Int64.Z_mod_modulus (Z.land (Int64.Z_mod_modulus
    (Z.shiftr (Int64.Z_mod_modulus value) (Int64.Z_mod_modulus (Int.unsigned (Int.repr (8 * (7 - place)))))))
    255)))) = Int.repr (Znth place (u64_bytes value)).
Proof.
  intros is_value is_place. rewrite !Int64.Z_mod_modulus_eq, Int.unsigned_repr by rep_lia.
  change Int64.modulus with lane_modulus.
  assert (value_fits : fits_lane value) by (unfold fits_lane, lane_modulus; rep_lia).
  pose proof (shiftr_fits value (8 * (7 - place)) value_fits ltac:(lia)) as shifted_fits.
  rewrite (proj1 (fits_lane_mod value) value_fits), (Z.mod_small (8 * (7 - place))) by (unfold lane_modulus; lia).
  rewrite (proj1 (fits_lane_mod _) shifted_fits).
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Z.shiftr value (8 * (7 - place))) (2 ^ 8) ltac:(lia)).
  rewrite Z.mod_small by (unfold lane_modulus; lia).
  rewrite !zero_ext_byte by lia.
  rewrite u64_bytes_Znth, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma body_absorb_length : semax_body Vprog Gprog f_p521_absorb_length absorb_length_spec.
Proof.
  start_function.
  rename SH into sponge_writable, H into value_fits.
  forward_for_simple_bound 8 (EX written : Z,
    PROP ()
    LOCAL (temp _sponge sponge; temp _value (Vlong (Int64.repr value)); lvar _prefix (tarray tuchar 8) v_prefix;
           gvars gv)
    SEP (data_at Tsh (tarray tuchar 8) (byte_values (sublist 0 written (u64_bytes value)) ++ Zrepeat Vundef (8 - written))
           v_prefix;
         data_at sh shake256_type (sponge_of message) sponge; keccak_tables gv))%assert.
  - entailer!.
  - forward.
    rewrite shift_of_length_byte by lia.
    forward.
    { entailer!. try rewrite Int.unsigned_repr by rep_lia. change (Int.unsigned Int64.iwordsize') with 64. lia. }
    rewrite length_byte_stored, output_written_next by (rewrite ?u64_bytes_Zlength; lia).
    entailer!.
  - rewrite sublist_same by (try rewrite u64_bytes_Zlength; lia). rewrite Z.sub_diag. simpl Zrepeat. rewrite app_nil_r.
    replace (data_at Tsh (tarray tuchar 8) (byte_values (u64_bytes value)) v_prefix)
      with (bytes_at Tsh (u64_bytes value) v_prefix) by (unfold bytes_at; rewrite u64_bytes_Zlength; reflexivity).
    forward_call (sponge, sh, message, v_prefix, Tsh, u64_bytes value, gv).
    { split; [apply u64_bytes_fit | rewrite u64_bytes_Zlength; rep_lia]. }
    unfold bytes_at. rewrite u64_bytes_Zlength. entailer!. rewrite if_false by lia. apply data_at_data_at_.
Qed.

Lemma body_absorb_field : semax_body Vprog Gprog f_p521_absorb_field absorb_field_spec.
Proof.
  start_function.
  rename SH into sponge_writable, SH0 into span_readable, H into field_fits.
  destruct field as [[bytes_share bytes_address] bytes].
  unfold hashed_field_fits, hashed_span, hashed_bytes_at, hashed_bytes in *. cbn [fst snd] in *.
  destruct field_fits as (bytes_readable & address_is_pointer & bytes_fit & length_fits).
  forward.
  forward_call (sponge, sh, message, Zlength bytes, gv).
  forward.
  forward.
  forward_call (sponge, sh, message ++ u64_bytes (Zlength bytes), bytes_address, bytes_share, bytes, gv).
  unfold framed_field. rewrite app_assoc, <- Zlength_correct.
  entailer!.
Qed.

(* ---- The texts of the draft ---- *)

(* A text of the draft, read as bytes, and the zero after it. *)
Lemma draft_text_as_bytes (gv : globals) (span_name literal_name : ident) (text : list Z) :
  0 < Zlength text ->
  draft_text_at gv span_name literal_name text =
  (span_at Ers (gv span_name) (gv literal_name) text * bytes_at Ers text (gv literal_name) *
   data_at Ers (tarray tuchar 1) [Vint (Int.repr 0)]
     (field_address0 (tarray tuchar (Zlength text + 1)) [ArraySubsc (Zlength text)] (gv literal_name)))%logic.
Proof.
  intros is_long. unfold draft_text_at, bytes_at. rewrite if_false by lia.
  unfold byte_values at 1. rewrite map_app, (split2_data_at_Tarray_app (Zlength text))
    by (rewrite ?Zlength_map, ?Zlength_cons, ?Zlength_nil; lia).
  replace (Zlength text + 1 - Zlength text) with 1 by lia.
  simpl map. rewrite sepcon_assoc. reflexivity.
Qed.

Lemma hash_name_is_ascii : Forall (fun character => 0 <= character < 128) hash_name.
Proof. repeat constructor; compute; congruence. Qed.

Lemma profile_name_is_ascii : Forall (fun character => 0 <= character < 128) profile_name.
Proof. repeat constructor; compute; congruence. Qed.

Lemma challenge_tag_is_ascii : Forall (fun character => 0 <= character < 128) challenge_tag.
Proof. repeat constructor; compute; congruence. Qed.

(* A text of the draft is a field the library can hash. *)
Lemma draft_text_fits (gv : globals) (literal_name : ident) (text : list Z) :
  Forall (fun character => 0 <= character < 128) text -> Zlength text <= Int64.max_unsigned ->
  isptr (gv literal_name) -> hashed_field_fits (Ers, gv literal_name, text).
Proof.
  intros are_ascii is_short is_pointer. unfold hashed_field_fits. cbn [fst snd].
  split; [auto | split; [destruct (gv literal_name); try contradiction; exact I | split; [| exact is_short]]].
  eapply Forall_impl; [| exact are_ascii]. intros character is_ascii. unfold fits_byte. cbv beta in is_ascii.
  change (2 ^ 8) with 256. lia.
Qed.

(* ---- The start of every hash ---- *)

(* The bytes absorbed are read by their lemmas, never computed by the tactics of VST. *)
Local Opaque framed_field u64_bytes.

Lemma span_at_is_hashed_span (sh : share) (span bytes_address : val) (bytes : list Z) (field_share : share) :
  span_at sh span bytes_address bytes = data_at sh byte_span_type (hashed_span (field_share, bytes_address, bytes)) span.
Proof. reflexivity. Qed.

(* The pieces of a text of the draft, read as a field, make the text again. *)
Lemma draft_text_from_field (gv : globals) (span_name literal_name : ident) (text : list Z) :
  0 < Zlength text ->
  (data_at Ers byte_span_type (hashed_span (Ers, gv literal_name, text)) (gv span_name) *
   hashed_bytes_at (Ers, gv literal_name, text) *
   data_at Ers (tarray tuchar 1) [Vint (Int.repr 0)]
     (field_address0 (tarray tuchar (Zlength text + 1)) [ArraySubsc (Zlength text)] (gv literal_name))
  |-- draft_text_at gv span_name literal_name text)%logic.
Proof.
  intros is_long. rewrite (draft_text_as_bytes gv span_name literal_name text is_long).
  unfold hashed_bytes_at, span_at. cbn [fst snd]. cancel.
Qed.

Lemma body_start_hash : semax_body Vprog Gprog f_p521_start_hash start_hash_spec.
Proof.
  start_function.
  rename SH into sponge_writable, SH0 into profile_span_readable, SH1 into tag_span_readable.
  rename H into profile_fits, H0 into tag_fits, H1 into length_fits.
  assert_PROP (isptr (gv ___stringlit_2)) as literal_is_pointer by (unfold draft_text_at; entailer!).
  rewrite (draft_text_as_bytes gv _P521_HASH_ID ___stringlit_2 hash_name) by reflexivity.
  rewrite (span_at_is_hashed_span Ers (gv _P521_HASH_ID) (gv ___stringlit_2) hash_name Ers). Intros.
  change (bytes_at Ers hash_name (gv ___stringlit_2)) with (hashed_bytes_at (Ers, gv ___stringlit_2, hash_name)).
  forward_call (sponge, sh).
  forward_call (sponge, sh, [] : list Z, profile_span, profile_span_share, profile, gv).
  forward_call (sponge, sh, framed_field (hashed_bytes profile), gv _P521_HASH_ID, Ers,
    (Ers, gv ___stringlit_2, hash_name), gv).
  { apply draft_text_fits; [exact hash_name_is_ascii | change (Zlength hash_name) with 8; rep_lia | exact literal_is_pointer]. }
  forward_call (sponge, sh, framed_field (hashed_bytes profile) ++ framed_field hash_name, tag_span, tag_span_share,
    tag, gv).
  forward_call (sponge, sh, (framed_field (hashed_bytes profile) ++ framed_field hash_name) ++
    framed_field (hashed_bytes tag), output_length, gv).
  sep_apply (draft_text_from_field gv _P521_HASH_ID ___stringlit_2 hash_name
    ltac:(reflexivity)).
  rewrite <- !app_assoc. entailer!.
Qed.

(* ---- The hash of a list of fields ---- *)

Lemma fold_sepcon_app (first second : list mpred) :
  fold_right sepcon emp (first ++ second) = (fold_right sepcon emp first * fold_right sepcon emp second)%logic.
Proof.
  induction first as [| piece rest is_split]; simpl.
  - rewrite emp_sepcon. reflexivity.
  - rewrite is_split, sepcon_assoc. reflexivity.
Qed.

(* The bytes of the fields, with the field at `place` apart. *)
Lemma hashed_fields_at_split (fields : list hashed_field) (place : Z) :
  0 <= place < Zlength fields ->
  hashed_fields_at fields =
  (hashed_fields_at (sublist 0 place fields) * hashed_bytes_at (Znth place fields) *
   hashed_fields_at (sublist (place + 1) (Zlength fields) fields))%logic.
Proof.
  intros is_place. unfold hashed_fields_at.
  rewrite <- (sublist_same 0 (Zlength fields) fields) at 1 by reflexivity.
  rewrite (sublist_split 0 place (Zlength fields)) by lia.
  rewrite (sublist_split place (place + 1) (Zlength fields)) by lia.
  rewrite sublist_len_1 by lia.
  rewrite !map_app, !fold_sepcon_app. simpl fold_right. rewrite sepcon_emp, sepcon_assoc. reflexivity.
Qed.

(* The bytes absorbed after the fields below `count`, one more. *)
Lemma framed_fields_next (fields : list hashed_field) (count : Z) :
  0 <= count < Zlength fields ->
  framed_fields (sublist 0 (count + 1) fields) =
  framed_fields (sublist 0 count fields) ++ framed_field (hashed_bytes (Znth count fields)).
Proof.
  intros is_count. unfold framed_fields.
  rewrite (sublist_split 0 count (count + 1)) by lia. rewrite sublist_len_1 by lia.
  rewrite map_app, concat_app. simpl. rewrite app_nil_r. reflexivity.
Qed.

(* What every hash of the draft absorbs before its fields. *)
Definition hash_prefix (profile tag : hashed_field) (output_length : Z) : list Z :=
  framed_field (hashed_bytes profile) ++ framed_field hash_name ++ framed_field (hashed_bytes tag) ++
  u64_bytes output_length.

Lemma body_hash_fields_of_profile :
  semax_body Vprog Gprog f_p521_hash_fields_of_profile hash_fields_of_profile_spec.
Proof.
  start_function.
  rename SH into profile_span_readable, SH0 into tag_span_readable, SH1 into inputs_readable,
    SH2 into output_writable.
  rename H into profile_fits, H0 into tag_fits, H1 into fields_fit, H2 into count_fits, H3 into length_fits.
  forward_call (v_sponge, Tsh, profile_span, profile_span_share, profile, tag_span, tag_span_share, tag,
    output_length, gv).
  fold (hash_prefix profile tag output_length).
  assert_PROP (field_compatible (tarray byte_span_type (Zlength fields)) [] inputs) as inputs_compatible
    by entailer!.
  forward_for_simple_bound (Zlength fields) (EX done : Z,
    PROP ()
    LOCAL (lvar _sponge (Tstruct _p521_shake256 noattr) v_sponge; gvars gv; temp _profile profile_span;
           temp _tag tag_span; temp _inputs inputs; temp _input_count (Vlong (Int64.repr (Zlength fields)));
           temp _output output; temp _output_length_bytes (Vlong (Int64.repr output_length)))
    SEP (data_at Tsh shake256_type
           (sponge_of (hash_prefix profile tag output_length ++ framed_fields (sublist 0 done fields))) v_sponge;
         data_at profile_span_share byte_span_type (hashed_span profile) profile_span; hashed_bytes_at profile;
         data_at tag_span_share byte_span_type (hashed_span tag) tag_span; hashed_bytes_at tag;
         draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name; keccak_tables gv;
         data_at inputs_share (tarray byte_span_type (Zlength fields)) (map hashed_span fields) inputs;
         hashed_fields_at fields;
         data_at_ output_share (tarray tuchar output_length) output))%assert.
  - entailer!. unfold framed_fields. simpl. rewrite app_nil_r. apply derives_refl.
  - assert (spans_length : Zlength (map hashed_span fields) = Zlength fields) by (rewrite Zlength_map; reflexivity).
    change (tarray byte_span_type (Zlength fields)) with (Tarray byte_span_type (Zlength fields) noattr).
    rewrite (split3_data_at_Tarray inputs_share byte_span_type (Zlength fields) i (i + 1) (map hashed_span fields)
      (map hashed_span fields) (sublist 0 i (map hashed_span fields)) (sublist i (i + 1) (map hashed_span fields))
      (sublist (i + 1) (Zlength fields) (map hashed_span fields)) inputs);
      [| solve [simpl; auto] | lia | lia | rewrite sublist_same by lia; reflexivity | reflexivity | reflexivity
       | reflexivity].
    replace (i + 1 - i) with 1 by lia.
    change (Tarray byte_span_type 1 noattr) with (tarray byte_span_type 1).
    rewrite sublist_len_1, Znth_map by lia.
    rewrite (data_at_singleton_array_eq inputs_share byte_span_type (hashed_span (Znth i fields))) by reflexivity.
    rewrite (hashed_fields_at_split fields i) by lia. Intros.
    forward_call (v_sponge, Tsh, hash_prefix profile tag output_length ++ framed_fields (sublist 0 i fields),
      field_address0 (tarray byte_span_type (Zlength fields)) [ArraySubsc i] inputs, inputs_share, Znth i fields, gv).
    { apply (proj1 (Forall_Znth _ _) fields_fit). lia. }
    rewrite <- app_assoc, <- framed_fields_next by lia.
    rewrite (hashed_fields_at_split fields i) by lia.
    change (tarray byte_span_type (Zlength fields)) with (Tarray byte_span_type (Zlength fields) noattr).
    rewrite (split3_data_at_Tarray inputs_share byte_span_type (Zlength fields) i (i + 1) (map hashed_span fields)
      (map hashed_span fields) (sublist 0 i (map hashed_span fields)) (sublist i (i + 1) (map hashed_span fields))
      (sublist (i + 1) (Zlength fields) (map hashed_span fields)) inputs);
      [| solve [simpl; auto] | lia | lia | rewrite sublist_same by lia; reflexivity | reflexivity | reflexivity
       | reflexivity].
    replace (i + 1 - i) with 1 by lia.
    change (Tarray byte_span_type 1 noattr) with (tarray byte_span_type 1).
    rewrite sublist_len_1, Znth_map by lia.
    rewrite (data_at_singleton_array_eq inputs_share byte_span_type (hashed_span (Znth i fields))) by reflexivity.
    entailer!.
  - rewrite sublist_same by lia.
    forward_call (v_sponge, Tsh, hash_prefix profile tag output_length ++ framed_fields fields, output, output_share,
      output_length, gv).
    unfold hash_prefix. rewrite <- !app_assoc. entailer!.
Qed.

(* ---- The hashes of the draft ---- *)

Lemma draft_hash_of_fields (tag : hashed_field) (fields : list hashed_field) (output_length : Z) :
  0 <= output_length ->
  shake256 (framed_field profile_name ++ framed_field hash_name ++ framed_field (hashed_bytes tag) ++
    u64_bytes output_length ++ framed_fields fields) (Z.to_nat output_length) =
  draft_hash (Z.to_nat output_length) (hashed_bytes tag) (map hashed_bytes fields).
Proof.
  intros is_length. unfold draft_hash, framed_fields. rewrite Z2Nat.id by exact is_length.
  rewrite map_map. reflexivity.
Qed.

Lemma body_hash_fields : semax_body Vprog Gprog f_p521_hash_fields hash_fields_spec.
Proof.
  start_function.
  rename SH into tag_span_readable, SH0 into inputs_readable, SH1 into output_writable.
  rename H into tag_fits, H0 into fields_fit, H1 into count_fits, H2 into length_fits.
  assert_PROP (isptr (gv ___stringlit_1)) as literal_is_pointer by (unfold draft_text_at; entailer!).
  rewrite (draft_text_as_bytes gv _P521_PROFILE_ID ___stringlit_1 profile_name)
    by reflexivity.
  rewrite (span_at_is_hashed_span Ers (gv _P521_PROFILE_ID) (gv ___stringlit_1) profile_name Ers). Intros.
  change (bytes_at Ers profile_name (gv ___stringlit_1))
    with (hashed_bytes_at (Ers, gv ___stringlit_1, profile_name)).
  forward_call (gv _P521_PROFILE_ID, Ers, (Ers, gv ___stringlit_1, profile_name), tag_span, tag_span_share, tag,
    inputs, inputs_share, fields, output, output_share, output_length, gv).
  { split; [auto |]. apply draft_text_fits; [exact profile_name_is_ascii | change (Zlength profile_name) with 10;
      rep_lia | exact literal_is_pointer]. }
  sep_apply (draft_text_from_field gv _P521_PROFILE_ID ___stringlit_1 profile_name
    ltac:(reflexivity)).
  rewrite draft_hash_of_fields by lia.
  entailer!.
Qed.

(* ---- The challenge ---- *)

(* The bytes of three fields, each where it is. *)
Lemma three_fields_at (first second third : hashed_field) :
  hashed_fields_at [first; second; third] =
  (hashed_bytes_at first * hashed_bytes_at second * hashed_bytes_at third)%logic.
Proof. unfold hashed_fields_at. simpl. rewrite sepcon_emp, sepcon_assoc. reflexivity. Qed.

Lemma three_fields_joined (first second third : hashed_field) :
  (hashed_bytes_at first * hashed_bytes_at second * hashed_bytes_at third |--
   hashed_fields_at [first; second; third])%logic.
Proof. rewrite three_fields_at. apply derives_refl. Qed.

(* 66 bytes, read as a field to hash. *)
Lemma point_bytes_as_field (sh : share) (address : val) (bytes : list Z) :
  Zlength bytes = 66 ->
  data_at sh (tarray tuchar 66) (byte_values bytes) address = hashed_bytes_at (sh, address, bytes).
Proof.
  intros has_length. unfold hashed_bytes_at, bytes_at. cbn [fst snd]. rewrite if_false by lia.
  rewrite has_length. reflexivity.
Qed.

Lemma body_challenge : semax_body Vprog Gprog f_p521_challenge challenge_spec.
Proof.
  start_function.
  rename SH into challenge_writable, SH0 into nonce_readable, SH1 into key_readable, SH2 into message_span_readable.
  rename H into nonce_length, H0 into nonce_fit, H1 into key_length, H2 into key_fit, H3 into message_fits.
  assert_PROP (isptr nonce_point /\ isptr public_key) as pointers by entailer!.
  destruct pointers as [nonce_is_pointer key_is_pointer].
  destruct message as [[message_share message_address] message_bytes].
  pose proof message_fits as message_fits_too.
  unfold hashed_field_fits in message_fits_too. cbn [fst snd] in message_fits_too.
  destruct message_fits_too as (message_readable & message_pointer & message_fit & message_length_fits).
  unfold hashed_span at 1. cbn [fst snd].
  forward. forward. forward. forward. forward. forward. forward. forward.
  set (fields := [(nonce_share, nonce_point, nonce_bytes); (key_share, public_key, key_bytes);
    (message_share, message_address, message_bytes)]).
  match goal with
  | |- context [data_at Tsh (tarray (Tstruct _p521_byte_span noattr) 3) ?contents v_inputs] =>
      replace contents with (map hashed_span fields)
  end.
  2: { unfold fields, hashed_span. cbn [map fst snd]. rewrite nonce_length, key_length. reflexivity. }
  unfold draft_texts. Intros.
  assert_PROP (isptr (gv ___stringlit_3)) as literal_is_pointer by (unfold draft_text_at; entailer!).
  rewrite (draft_text_as_bytes gv _P521_CHALLENGE_TAG ___stringlit_3 challenge_tag)
    by reflexivity.
  rewrite (span_at_is_hashed_span Ers (gv _P521_CHALLENGE_TAG) (gv ___stringlit_3) challenge_tag Ers). Intros.
  change (bytes_at Ers challenge_tag (gv ___stringlit_3))
    with (hashed_bytes_at (Ers, gv ___stringlit_3, challenge_tag)).
  rewrite (point_bytes_as_field nonce_share nonce_point nonce_bytes nonce_length),
    (point_bytes_as_field key_share public_key key_bytes key_length).
  sep_apply (three_fields_joined (nonce_share, nonce_point, nonce_bytes) (key_share, public_key, key_bytes)
    (message_share, message_address, message_bytes)).
  change [(nonce_share, nonce_point, nonce_bytes); (key_share, public_key, key_bytes);
    (message_share, message_address, message_bytes)] with fields.
  assert (fields_fit : Forall hashed_field_fits fields).
  { unfold fields. apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [exact message_fits | apply Forall_nil]]].
    - unfold hashed_field_fits. cbn [fst snd]. split; [exact nonce_readable |].
      split; [destruct nonce_point; try contradiction; exact I | split; [exact nonce_fit | rep_lia]].
    - unfold hashed_field_fits. cbn [fst snd]. split; [exact key_readable |].
      split; [destruct public_key; try contradiction; exact I | split; [exact key_fit | rep_lia]]. }
  forward_call (gv _P521_CHALLENGE_TAG, Ers, (Ers, gv ___stringlit_3, challenge_tag), v_inputs, Tsh, fields,
    challenge, challenge_share, 32, gv).
  { split; [| change (Zlength fields) with 3; rep_lia].
    apply draft_text_fits; [exact challenge_tag_is_ascii | change (Zlength challenge_tag) with 17; rep_lia
      | exact literal_is_pointer]. }
  sep_apply (draft_text_from_field gv _P521_CHALLENGE_TAG ___stringlit_3 challenge_tag
    ltac:(reflexivity)).
  unfold fields. rewrite three_fields_at.
  rewrite <- (point_bytes_as_field nonce_share nonce_point nonce_bytes nonce_length),
    <- (point_bytes_as_field key_share public_key key_bytes key_length).
  change (draft_hash (Z.to_nat 32) challenge_tag
    (map hashed_bytes [(nonce_share, nonce_point, nonce_bytes); (key_share, public_key, key_bytes);
      (message_share, message_address, message_bytes)]))
    with (challenge_bytes nonce_bytes key_bytes message_bytes).
  unfold draft_texts. entailer!.
Qed.
