(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The curve and the bytes: what the promises of the C say of them is what Lean proves to be the specification. *)

Require Import VST.floyd.proofauto.
From P521SchnorrC Require Import Specification MemoryValues PointFormulas EncodingSpecs.
Require Import ImportSpecification SameNumbers SamePoints.
Import ListNotations.
Local Open Scope Z_scope.

(* Lean's bytes, as integers. *)
Abbreviation integers := (list_of (fun byte => integer byte)).

(* ---- The curve ---- *)

Lemma same_number_of : forall bytes, integer (P521Schnorr_Export_numberOf bytes) = big_endian_value (integers bytes).
Proof.
  intros bytes. unfold P521Schnorr_Export_numberOf, big_endian_value.
  apply (same_foldl _ _ _ _ (fun value => integer value) (fun byte => integer byte) _
    (fun value byte => 256 * value + byte)).
  intros held byte. rewrite integer_add, integer_mul. numerals. reflexivity.
Qed.

Lemma same_curve_b : integer P521Schnorr_Export_curveB = limbs_value curve_b_limbs.
Proof. unfold P521Schnorr_Export_curveB. rewrite same_number_of. vm_compute. reflexivity. Qed.

(* The base point. *)
Theorem same_generator_x : integer P521Schnorr_Export_generatorX = limbs_value generator_x_limbs.
Proof. unfold P521Schnorr_Export_generatorX. rewrite same_number_of. vm_compute. reflexivity. Qed.
Theorem same_generator_y : integer P521Schnorr_Export_generatorY = limbs_value generator_y_limbs.
Proof. unfold P521Schnorr_Export_generatorY. rewrite same_number_of. vm_compute. reflexivity. Qed.

Local Opaque P521Schnorr_Export_curveB P521Schnorr_Export_prime.

Lemma curve_b_stands : stands P521Schnorr_Export_curveB (limbs_value curve_b_limbs).
Proof. unfold stands. now rewrite same_curve_b. Qed.

Lemma same_right_side : forall x a, stands x a -> stands (P521Schnorr_Export_rightSide x) (curve_right_side a).
Proof.
  intros x a x_stands. pose proof curve_b_stands. unfold P521Schnorr_Export_rightSide, curve_right_side. formula_stands.
Qed.

Theorem same_curve : forall x y a b, stands x a -> stands y b ->
  truth (P521Schnorr_Export_isOnCurve x y) = is_on_curve (a, b).
Proof.
  intros x y a b x_stands y_stands. unfold P521Schnorr_Export_isOnCurve, is_on_curve. cbn [fst snd].
  apply same_is_same; [formula_stands | now apply same_right_side].
Qed.

Lemma root_exponent_is : integer (HDiv_hDiv_inst7 _ _ _ (instHDiv_inst1 Lean.Nat Nat_instDiv)
    (HAdd_hAdd_inst7 _ _ _ (instHAdd_inst1 Lean.Nat instAddNat) P521Schnorr_Export_prime
      (OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ Lean.Nat_zero) (instOfNatNat (Lean.Nat_succ Lean.Nat_zero))))
    (OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ (Lean.Nat_succ (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))))
      (instOfNatNat (Lean.Nat_succ (Lean.Nat_succ (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero)))))))
  = square_root_exponent.
Proof. rewrite integer_div, integer_add, integer_prime. numerals. reflexivity. Qed.

Local Opaque square_root_exponent curve_right_side.

Lemma same_root : forall x a, stands x a ->
  stands (P521Schnorr_Export_rootCandidate x) (curve_right_side a ^ square_root_exponent).
Proof.
  intros x a x_stands. unfold P521Schnorr_Export_rootCandidate.
  apply stands_pow; [now apply same_right_side | exact root_exponent_is].
Qed.

(* Nothing below looks inside: the power would be computed in unary. *)
Local Opaque P521Schnorr_Export_rootCandidate P521Schnorr_Export_rightSide.

Lemma same_differ : forall x y, truth (P521Schnorr_Export_differ x y) = negb (Bool.eqb (truth x) (truth y)).
Proof. intros [] []; reflexivity. Qed.

(* A number that may not be there, on both sides. *)
Definition option_stands (value : Option_inst1 Lean.Nat) (number : option Z) : Prop :=
  match value, number with
  | Option_none_inst1, None => Logic.True
  | Option_some_inst1 found, Some known => stands found known
  | _, _ => Logic.False
  end.

(* The sides of a choice, when Lean asks whether two parities differ and Rocq whether they are the same. *)
Lemma number_of_choice : forall choice question yes no a b, truth choice = negb question ->
  stands yes a -> stands no b -> stands (cond _ choice yes no) (if question then b else a).
Proof. intros [] [] yes no a b opposite yes_stands no_stands; first [discriminate opposite | assumption]. Qed.

Lemma option_of_choice : forall choice question yes no a b, truth choice = negb question ->
  option_stands yes a -> option_stands no b -> option_stands (cond _ choice yes no) (if question then b else a).
Proof. intros [] [] yes no a b opposite yes_stands no_stands; first [discriminate opposite | assumption]. Qed.

Lemma option_of_same_choice : forall choice question yes no a b, truth choice = question ->
  option_stands yes a -> option_stands no b -> option_stands (cond _ choice yes no) (if question then a else b).
Proof. intros [] question yes no a b <- yes_stands no_stands; assumption. Qed.

(* The y of a parity for an x. *)
Theorem same_y_of_parity : forall x a y_is_odd, stands x a ->
  option_stands (P521Schnorr_Export_yOfParity x y_is_odd) (y_of_parity a (truth y_is_odd)).
Proof.
  intros x a y_is_odd x_stands. unfold P521Schnorr_Export_yOfParity, y_of_parity. cbv zeta.
  pose proof (same_root x a x_stands) as root_stands. pose proof (same_right_side x a x_stands) as side_stands.
  assert (y_stands : stands (P521Schnorr_Export_yCandidate x y_is_odd)
      (if Bool.eqb (is_odd (curve_right_side a ^ square_root_exponent)) (truth y_is_odd)
       then curve_right_side a ^ square_root_exponent else 0 - curve_right_side a ^ square_root_exponent)).
  { unfold P521Schnorr_Export_yCandidate. apply number_of_choice.
    - now rewrite same_differ, (same_is_odd _ _ root_stands).
    - apply stands_difference; [unfold stands; numerals; reflexivity | exact root_stands].
    - exact root_stands. }
  apply option_of_same_choice; [| | exact Logic.I].
  - apply same_is_same; [|exact side_stands]. apply stands_pow; [exact root_stands | numerals; reflexivity].
  - apply option_of_choice; [now rewrite same_differ, (same_is_odd _ _ y_stands) | exact Logic.I | exact y_stands].
Qed.

(* ---- The bytes ---- *)

Local Opaque P521Schnorr_Export_numberOf big_endian_value.

(* The bytes of a number, from the front. *)
Lemma bytes_from_front : forall count value,
  bytes_of_number (Z.of_nat (S count)) value
  = value / 2 ^ (8 * Z.of_nat count) mod 2 ^ 8 :: bytes_of_number (Z.of_nat count) value.
Proof.
  intros count value. unfold bytes_of_number. rewrite !Nat2Z.id.
  change (upto (S count)) with (0 :: map Z.succ (upto count)). cbn [map]. f_equal.
  - do 3 f_equal. lia.
  - rewrite map_map. apply map_ext. intros place. do 3 f_equal. lia.
Qed.

Lemma same_big_endian_bytes : forall count value,
  integers (P521Schnorr_Export_bigEndianBytes count value) = bytes_of_number (integer count) (integer value).
Proof.
  intros count value. induction count as [| count same]; [reflexivity|].
  change (P521Schnorr_Export_bigEndianBytes (Lean.Nat_succ count) value) with (List_cons_inst1 Lean.Nat
    (HMod_hMod_inst7 _ _ _ (instHMod_inst1 Lean.Nat Nat_instMod)
      (HDiv_hDiv_inst7 _ _ _ (instHDiv_inst1 Lean.Nat Nat_instDiv) value
        (HPow_hPow_inst7 _ _ _ (instHPow_inst3 Lean.Nat Lean.Nat (instPowNat_inst1 Lean.Nat instNatPowNat))
          (lean_number 256) count)) (lean_number 256)) (P521Schnorr_Export_bigEndianBytes count value)).
  cbn [list_of number]. rewrite bytes_from_front, <- same. f_equal.
  rewrite integer_mod, integer_div, integer_pow by (rewrite number_of_lean_number; reflexivity).
  rewrite number_of_lean_number. change (Z.of_nat 256) with (2 ^ 8). rewrite <- Z.pow_mul_r by lia. reflexivity.
Qed.

Lemma same_first_byte : forall bytes, integer (P521Schnorr_Export_firstByte bytes) = Znth 0 (integers bytes).
Proof. intros [| first others]; reflexivity. Qed.

(* A rewriting rather than a computation: the kernel would unfold the rest of the list, 65 times. *)
Lemma integers_cons : forall first others,
  integers (List_cons_inst1 Lean.Nat first others) = integer first :: integers others.
Proof. reflexivity. Qed.

(* The bytes from one place to another. *)
Lemma same_part : forall start count bytes,
  integers (List_take_inst1 _ count (List_drop_inst1 _ start bytes))
  = sublist (integer start) (integer start + integer count) (integers bytes).
Proof.
  intros start count bytes. rewrite same_take, same_drop. unfold sublist. rewrite firstn_skipn_comm.
  f_equal; [lia|]. f_equal. lia.
Qed.

Theorem same_point_encoding : forall x y a b, stands x a -> stands y b ->
  integers (P521Schnorr_Export_pointEncoding x y) = point_encoding (a, b).
Proof.
  intros x y a b x_stands y_stands. unfold P521Schnorr_Export_pointEncoding, point_encoding.
  rewrite same_big_endian_bytes, integer_add, integer_mul, integer_pow, (integer_modulo_prime _ _ x_stands).
  rewrite integer_mod by (numerals; reflexivity). rewrite (integer_modulo_prime _ _ y_stands). numerals. reflexivity.
Qed.

Lemma same_reserved_bits : forall bytes,
  truth (P521Schnorr_Export_hasReservedBits bytes) = has_reserved_bits (integers bytes).
Proof.
  intros bytes. unfold P521Schnorr_Export_hasReservedBits, has_reserved_bits.
  rewrite same_not, same_question, integer_div, integer_mod by (numerals; reflexivity).
  rewrite same_first_byte. numerals. reflexivity.
Qed.

Lemma same_coordinate : forall bytes,
  integer (P521Schnorr_Export_pointCoordinate bytes) = point_coordinate (integers bytes).
Proof.
  intros bytes. unfold P521Schnorr_Export_pointCoordinate, point_coordinate. rewrite same_number_of. f_equal.
  rewrite integers_cons, same_part, integer_mod by (numerals; reflexivity). rewrite same_first_byte. numerals.
    reflexivity.
Qed.

Lemma same_parity : forall bytes, truth (P521Schnorr_Export_pointParity bytes) = point_parity (integers bytes).
Proof.
  intros bytes. unfold P521Schnorr_Export_pointParity, point_parity.
  rewrite same_question, integer_div, same_first_byte. numerals. reflexivity.
Qed.

(* The two answers of a reader. *)
Definition answer_stands (value : P521Schnorr_Export_PointAnswer) (reading : point_error * option affine_numbers) :
    Prop :=
  match value, reading with
  | P521Schnorr_Export_PointAnswer_reservedBitsSet, (reserved_bits_set, None) => Logic.True
  | P521Schnorr_Export_PointAnswer_coordinateNotBelowPrime, (coordinate_not_below_prime, None) => Logic.True
  | P521Schnorr_Export_PointAnswer_notOnCurve, (not_on_curve, None) => Logic.True
  | P521Schnorr_Export_PointAnswer_point x y, (point_is_read, Some (a, b)) => stands x a /\ stands y b
  | _, _ => Logic.False
  end.

Lemma answer_of_choice : forall choice question yes no a b, truth choice = question ->
  answer_stands yes a -> answer_stands no b -> answer_stands (cond _ choice yes no) (if question then a else b).
Proof. intros [] question yes no a b <- yes_stands no_stands; assumption. Qed.

Lemma answer_of_root : forall x a root known, stands x a -> option_stands root known ->
  answer_stands (P521Schnorr_Export_answerOfRoot x root)
    match known with Some b => (point_is_read, Some (a, b)) | None => (not_on_curve, None) end.
Proof. intros x a [| y] [b |] x_stands root_stands; try contradiction; [exact Logic.I | exact
  (conj x_stands root_stands)]. Qed.

(* The three questions of a reader, in their order. *)
Lemma decoded_point_is : forall bytes, decoded_point bytes =
  if has_reserved_bits bytes then (reserved_bits_set, None)
  else if negb (point_coordinate bytes <? field_prime) then (coordinate_not_below_prime, None)
  else match y_of_parity (point_coordinate bytes) (point_parity bytes) with
       | Some y => (point_is_read, Some (point_coordinate bytes, y))
       | None => (not_on_curve, None)
       end.
Proof.
  intros bytes. unfold decoded_point, coordinate_error.
  destruct (has_reserved_bits bytes); [reflexivity|]. now destruct (point_coordinate bytes <? field_prime).
Qed.

(* Reading a point: the same answer, and the same point. *)
Theorem same_decoded_point : forall bytes,
  answer_stands (P521Schnorr_Export_pointAnswer bytes) (decoded_point (integers bytes)).
Proof.
  intros bytes. rewrite decoded_point_is. unfold P521Schnorr_Export_pointAnswer.
  apply answer_of_choice; [apply same_reserved_bits | exact Logic.I |].
  apply answer_of_choice; [| exact Logic.I |].
  - rewrite same_ble, <- same_coordinate, <- integer_prime.
    destruct (Nat.leb_spec (number P521Schnorr_Export_prime) (number (P521Schnorr_Export_pointCoordinate bytes)));
      symmetry; [apply negb_true_iff, Z.ltb_ge | apply negb_false_iff, Z.ltb_lt]; lia.
  - assert (coordinate_stands : stands (P521Schnorr_Export_pointCoordinate bytes) (point_coordinate (integers bytes)))
      by (unfold stands; now rewrite same_coordinate).
    apply answer_of_root; [exact coordinate_stands|]. rewrite <- same_parity. now apply same_y_of_parity.
Qed.

(* The two halves of a signature, and the signature of both. *)
Theorem same_nonce_point_bytes : forall wire,
  integers (P521Schnorr_Export_noncePointBytes wire) = nonce_point_bytes (integers wire).
Proof.
  intros wire. unfold P521Schnorr_Export_noncePointBytes, nonce_point_bytes.
  rewrite integers_cons, same_part, integer_add, integer_mul, integer_div, integer_mod by (numerals; reflexivity).
  rewrite same_first_byte. numerals. reflexivity.
Qed.

Theorem same_response_bytes : forall wire,
  integers (P521Schnorr_Export_responseBytes wire) = response_bytes (integers wire).
Proof.
  intros wire. unfold P521Schnorr_Export_responseBytes, response_bytes.
  rewrite integers_cons, same_part, integer_mod, integer_div by (numerals; reflexivity).
  rewrite same_first_byte. numerals. reflexivity.
Qed.

Theorem same_joined_bytes : forall nonce_point response,
  integers (P521Schnorr_Export_joinedBytes nonce_point response) = joined_bytes (integers nonce_point)
    (integers response).
Proof.
  intros nonce_point response. unfold P521Schnorr_Export_joinedBytes, joined_bytes.
  rewrite integers_cons, integer_add, integer_mul, !same_first_byte. numerals. f_equal.
  etransitivity; [exact (same_append _ _ (fun byte => integer byte) _ _)|]. rewrite !same_part. numerals. reflexivity.
Qed.
