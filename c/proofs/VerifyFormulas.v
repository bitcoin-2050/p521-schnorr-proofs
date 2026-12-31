(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What the library answers to a key, a message and a signature, in the order of the questions of `src/verify.h`, as
   closed functions. *)

From Stdlib Require Import List ZArith Bool.
From VST.zlist Require Import sublist.
From P521SchnorrC Require Import Specification SpecificationShake PointFormulas EncodingSpecs MultiplicationFormulas.
Import ListNotations.
Local Open Scope Z_scope.

(* The statuses that `include/p521_schnorr.h` gives to a verification. *)
Definition status_ok : Z := 0.
Definition status_public_key_not_on_curve : Z := 4.
Definition status_signature_wrong_length : Z := 10.
Definition status_signature_reserved_bits_set : Z := 11.
Definition status_nonce_coordinate_not_below_prime : Z := 12.
Definition status_response_not_below_order : Z := 13.
Definition status_nonce_not_on_curve : Z := 14.
Definition status_equation_fails : Z := 15.

(* The length of a signature on the wire, and the bits of its first byte that must be zero (0x7c). *)
Definition wire_signature_bytes : Z := 131.
Definition signature_reserved_bits (first_byte : Z) : Z := first_byte / 4 mod 32.

(* The bytes of a signature, before any number is read in them. *)
Definition wire_status (signature : list Z) : Z :=
  if negb (Zlength signature =? wire_signature_bytes) then status_signature_wrong_length
  else if negb (signature_reserved_bits (Znth 0 signature) =? 0) then status_signature_reserved_bits_set
  else status_ok.

(* What reading R and s answers, when the signature has the right length and no reserved bit set. *)
Definition parts_status (nonce_point response : list Z) : Z :=
  match coordinate_error nonce_point with
  | point_is_read =>
      if big_endian_value response <? group_order
      then match y_of_parity (point_coordinate nonce_point) (point_parity nonce_point) with
           | Some _ => status_ok
           | None => status_nonce_not_on_curve
           end
      else status_response_not_below_order
  | _ => status_nonce_coordinate_not_below_prime
  end.

(* The point R that the signature encodes, once read. *)
Definition nonce_point_of (nonce_point : list Z) : option affine_numbers :=
  match y_of_parity (point_coordinate nonce_point) (point_parity nonce_point) with
  | Some y => Some (point_coordinate nonce_point, y)
  | None => None
  end.

(* The equation s G - e P = R, e being made from the bytes of C(R) in the signature and from the encoding of the key. *)
Definition parts_verdict (table_numbers : list (list affine_numbers)) (key_point : affine_numbers)
    (message nonce_point response : list Z) : Z :=
  if parts_status nonce_point response =? status_ok
  then match nonce_point_of nonce_point with
       | Some nonce =>
           let challenge := big_endian_value (challenge_bytes nonce_point (point_encoding key_point) message) in
           let result := generator_minus_point table_numbers (big_endian_value response) challenge key_point in
           if is_affine_point result nonce then status_ok else status_equation_fails
       | None => status_nonce_not_on_curve
       end
  else parts_status nonce_point response.

(* The answer to a signature, for a key that was read. *)
Definition verify_status (table_numbers : list (list affine_numbers)) (key_point : affine_numbers)
    (message signature : list Z) : Z :=
  if negb (is_on_curve key_point) then status_public_key_not_on_curve
  else if negb (wire_status signature =? status_ok) then wire_status signature
  else parts_verdict table_numbers key_point message (nonce_point_bytes signature) (response_bytes signature).

(* Whether these bytes are read as a key, and the signature is accepted for it. *)
Definition accepted_by_c (table_numbers : list (list affine_numbers)) (key message signature : list Z) : bool :=
  if negb (Zlength key =? 66) then false
  else match snd (decoded_point key) with
       | Some key_point => verify_status table_numbers key_point message signature =? status_ok
       | None => false
       end.
