(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The verdict: `accepted_by_c`, the answer that the C is proved to give, is what Lean proves to be the answer of the
   draft, for any bytes given as a key, a message and a signature. *)

From Stdlib Require Import List ZArith Lia Bool.
From VST.zlist Require Import sublist.
From P521SchnorrC Require Import Specification SpecificationShake PointFormulas EncodingSpecs MultiplicationFormulas
  TableConstants VerifyFormulas.
Require Import ImportSpecification SameNumbers SameLists SamePoints SameEncodings SameHash SameProduct
  SameTables.
Import ListNotations.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.

Lemma integer_order : integer P521Schnorr_Export_order = group_order.
Proof. unfold P521Schnorr_Export_order. rewrite same_number_of. vm_compute. reflexivity. Qed.

Local Opaque P521Schnorr_Export_order generator_minus_point P521Schnorr_Export_generatorMinusPoint
  P521Schnorr_Export_isPoint is_affine_point P521Schnorr_Export_pointAnswer group_order challenge_bytes
  P521Schnorr_Export_challengeOf y_of_parity point_encoding.

(* The equation, when both points were read. *)
Definition equation_is_true (tables : list (list affine_numbers)) (message nonce_bytes response : list Z)
    (key nonce : option affine_numbers) : bool :=
  match key, nonce with
  | Some key_point, Some nonce_point =>
      is_on_curve key_point &&
      is_affine_point (generator_minus_point tables (big_endian_value response)
        (big_endian_value (challenge_bytes nonce_bytes (point_encoding key_point) message)) key_point) nonce_point
  | _, _ => false
  end.

(* The answer of the C, question by question. *)
Lemma accepted_by_c_is : forall values key message signature,
  accepted_by_c values key message signature
  = ((Zlength key =? 66) && ((Zlength signature =? 131) && ((signature_reserved_bits (Znth 0 signature) =? 0) &&
      ((big_endian_value (response_bytes signature) <? group_order) &&
      equation_is_true values message (nonce_point_bytes signature) (response_bytes signature)
        (Datatypes.snd (decoded_point key)) (Datatypes.snd (decoded_point (nonce_point_bytes signature)))))))%bool.
Proof.
  intros values key message signature. unfold accepted_by_c, verify_status, wire_status, wire_signature_bytes.
  destruct (Zlength key =? 66); [| reflexivity]. destruct (Datatypes.snd (decoded_point key)) as [key_point |];
    [| cbn [equation_is_true]; now rewrite !andb_false_r].
  cbn [negb andb equation_is_true]. unfold parts_verdict, parts_status, nonce_point_of, decoded_point. cbv zeta.
  destruct (is_on_curve key_point);
    [| destruct (coordinate_error _), (y_of_parity _ _); cbn [Datatypes.snd]; now rewrite ?andb_false_r].
  destruct (Zlength signature =? 131); [| reflexivity].
  destruct (signature_reserved_bits (Znth 0 signature) =? 0); [| reflexivity]. cbn [negb andb].
  change (status_ok =? status_ok) with true. cbn [negb].
  destruct (big_endian_value (response_bytes signature) <? group_order), (coordinate_error _), (y_of_parity _ _);
    try reflexivity.
  change (status_ok =? status_ok) with true. cbn [Datatypes.snd andb]. now destruct (is_affine_point _ _).
Qed.

Local Opaque decoded_point.

Definition option_point_stands (value : Option_inst1 P521Schnorr_Export_Affine) (point : option affine_numbers)
    : Prop :=
  match value, point with
  | Option_none_inst1, None => Logic.True
  | Option_some_inst1 found, Some known => two_stand found known
  | _, _ => Logic.False
  end.

Lemma same_point_read : forall value reading, answer_stands value reading ->
  option_point_stands (P521Schnorr_Export_pointRead value) (Datatypes.snd reading).
Proof.
  intros value [error point] answer_is.
  destruct value, error, point as [[a b] |]; try contradiction; [exact Logic.I | exact Logic.I | exact Logic.I |].
  exact answer_is.
Qed.

Lemma same_equation : forall tables values message nonce_bytes response key nonce key_point nonce_point,
  tables_stand tables values -> option_point_stands key key_point -> option_point_stands nonce nonce_point ->
  truth (P521Schnorr_Export_isEquationTrue tables message nonce_bytes response key nonce)
  = equation_is_true values (integers message) (integers nonce_bytes) (integers response) key_point nonce_point.
Proof.
  intros tables values message nonce_bytes response [| [x y]] [| nonce] [[a b] |] [nonce_point |] tables_are key_is
    nonce_is; try contradiction; try reflexivity.
  destruct key_is as [x_stands y_stands]. cbn [equation_is_true].
  rewrite <- (same_point_encoding x y a b x_stands y_stands), <- same_challenge, <- !same_number_of.
  etransitivity; [apply same_and |]. f_equal; [now apply same_curve |].
  apply same_is_point; [| exact nonce_is].
  apply same_generator_minus_point; [exact tables_are | exact (conj x_stands y_stands)].
Qed.

Lemma same_byte_count : forall bytes count,
  truth (Nat_beq (List_length_inst1 _ bytes) count) = (Zlength (integers bytes) =? integer count).
Proof. intros. rewrite same_question, (same_length _ _ (fun byte => integer byte)), Zlength_correct. reflexivity. Qed.

Lemma same_reserved_signature_bits : forall wire,
  truth (P521Schnorr_Export_hasReservedSignatureBits wire)
  = negb (signature_reserved_bits (Znth 0 (integers wire)) =? 0).
Proof.
  intros wire. unfold P521Schnorr_Export_hasReservedSignatureBits.
  rewrite same_not, same_question, integer_mod, integer_div by (numerals; lia). rewrite same_first_byte. numerals.
  reflexivity.
Qed.

(* The verdict of the C is the one of the draft. *)
Theorem same_verdict : forall tables values key message signature, tables_stand tables values ->
  truth (P521Schnorr_Export_accepts tables key message signature)
  = accepted_by_c values (integers key) (integers message) (integers signature).
Proof.
  intros tables values key message signature tables_are. rewrite accepted_by_c_is. unfold P521Schnorr_Export_accepts.
  rewrite !same_and, !same_byte_count, same_not, same_reserved_signature_bits, negb_involutive. numerals.
  rewrite <- same_response_bytes, <- same_nonce_point_bytes, <- !same_number_of, <- integer_order.
  f_equal. f_equal. f_equal. f_equal.
  - rewrite same_not, same_ble. set (response := P521Schnorr_Export_numberOf _).
    destruct (Nat.leb_spec (number P521Schnorr_Export_order) (number response)); cbn [negb]; symmetry;
      [apply Z.ltb_ge | apply Z.ltb_lt]; lia.
  - apply same_equation; [exact tables_are | |]; apply same_point_read, same_decoded_point.
Qed.

(* ---- With the tables of the source, for any bytes ---- *)

(* The bytes of Rocq, as those of Lean. *)
Definition lean_bytes : list Z -> List_inst1 Lean.Nat := lean_list (fun byte => lean_number (Z.to_nat byte)).

Lemma integers_of_lean_bytes : forall bytes, Forall (Z.le 0) bytes -> integers (lean_bytes bytes) = bytes.
Proof.
  intros bytes are_bytes. induction are_bytes as [| byte others is_byte _ same]; [reflexivity |].
  unfold lean_bytes in *. cbn [lean_list list_of]. rewrite same, number_of_lean_number, Z2Nat.id by exact is_byte.
  reflexivity.
Qed.

(* What Lean proves of `accepts`, for tables that pass the test, is said of the C with the 520 points of its source. *)
Theorem verdict_with_the_tables_of_the_source : forall key message signature,
  Forall (Z.le 0) key -> Forall (Z.le 0) message -> Forall (Z.le 0) signature ->
  P521Schnorr_Export_areTables (lean_tables written_numbers) = Bool_true /\
  truth (P521Schnorr_Export_accepts (lean_tables written_numbers) (lean_bytes key) (lean_bytes message)
    (lean_bytes signature)) = accepted_by_c written_numbers key message signature.
Proof.
  intros key message signature key_is message_is signature_is.
  destruct tables_of_the_source_pass as [they_stand they_pass]. split; [exact they_pass |]. rewrite (same_verdict _ _ _ _ _ they_stand).
  now rewrite !integers_of_lean_bytes by assumption.
Qed.
