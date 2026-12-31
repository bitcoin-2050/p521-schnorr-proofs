(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The bytes of a point and of a signature, and the promises of the functions of `src/encoding.h` and of the copy of
   bytes of `src/bytes.h`. A point is C(P) = 66 bytes of x + 2^527 (y mod 2); a signature is C(R) and S(s) in 131
   bytes, the bit 520 of s in the bit 1 of the first one. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands MemoryValues PointFormulas PointMemory PointSpecs.
Local Open Scope Z_scope.

(* ---- What the bytes are ---- *)

Definition point_encoding (point : affine_numbers) : list Z :=
  bytes_of_number 66 (fst point mod field_prime + 2 ^ 527 * (snd point mod field_prime mod 2)).

(* The first byte of a point: its high bit is the parity of y, the six bits below it are zero, the last one belongs
   to x. *)
Definition has_reserved_bits (bytes : list Z) : bool := negb (Znth 0 bytes mod 128 / 2 =? 0).
Definition point_coordinate (bytes : list Z) : Z := big_endian_value (Znth 0 bytes mod 128 :: sublist 1 66 bytes).
Definition point_parity (bytes : list Z) : bool := Znth 0 bytes / 128 =? 1.

(* What a reader of points answers: the point, or the first reason to refuse the bytes. *)
Inductive point_error : Type := point_is_read | reserved_bits_set | coordinate_not_below_prime | not_on_curve.

Definition error_code (error : point_error) : val :=
  Vint (Int.repr match error with
                 | point_is_read => 0
                 | reserved_bits_set => 1
                 | coordinate_not_below_prime => 2
                 | not_on_curve => 3
                 end).

Definition coordinate_error (bytes : list Z) : point_error :=
  if has_reserved_bits bytes then reserved_bits_set
  else if point_coordinate bytes <? field_prime then point_is_read else coordinate_not_below_prime.

Definition decoded_point (bytes : list Z) : point_error * option affine_numbers :=
  match coordinate_error bytes with
  | point_is_read =>
      match y_of_parity (point_coordinate bytes) (point_parity bytes) with
      | Some y => (point_is_read, Some (point_coordinate bytes, y))
      | None => (not_on_curve, None)
      end
  | refusal => (refusal, None)
  end.

(* The two halves of a signature whose reserved bits are zero, and the signature of two halves. *)
Definition nonce_point_bytes (wire : list Z) : list Z :=
  (128 * (Znth 0 wire / 128) + Znth 0 wire mod 2) :: sublist 1 66 wire.
Definition response_bytes (wire : list Z) : list Z := (Znth 0 wire / 2 mod 2) :: sublist 66 131 wire.
Definition joined_bytes (nonce_point response : list Z) : list Z :=
  (Znth 0 nonce_point + 2 * Znth 0 response) :: sublist 1 66 nonce_point ++ sublist 1 66 response.

(* ---- The promises ---- *)

Notation encoding_at sh bytes address := (data_at sh (tarray tuchar 66) (byte_values bytes) address).

Definition copy_bytes_spec : ident * funspec :=
  DECLARE _p521_copy_bytes
  WITH destination : val, source : val, destination_share : share, source_share : share, bytes : list Z, count : Z
  PRE [ tptr tuchar, tptr tuchar, tulong ]
    PROP (writable_share destination_share; readable_share source_share; Zlength bytes = count;
          Forall fits_byte bytes; 0 <= count <= Int.max_signed)
    PARAMS (destination; source; Vlong (Int64.repr count))
    SEP (data_at_ destination_share (tarray tuchar count) destination;
         data_at source_share (tarray tuchar count) (byte_values bytes) source)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at destination_share (tarray tuchar count) (byte_values bytes) destination;
         data_at source_share (tarray tuchar count) (byte_values bytes) source).

Definition encode_point_spec : ident * funspec :=
  DECLARE _p521_encode_point
  WITH encoding : val, point : val, encoding_share : share, point_share : share, limbs : affine_limbs,
       numbers : affine_numbers
  PRE [ tptr tuchar, tptr affine_type ]
    PROP (writable_share encoding_share; readable_share point_share; affine_holds limbs numbers)
    PARAMS (encoding; point)
    SEP (data_at_ encoding_share (tarray tuchar 66) encoding; affine_at point_share limbs point)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (encoding_at encoding_share (point_encoding numbers) encoding; affine_at point_share limbs point).

Definition decode_coordinate_spec : ident * funspec :=
  DECLARE _p521_decode_coordinate
  WITH x_coordinate : val, y_is_odd : val, encoding : val, x_share : share, parity_share : share,
       encoding_share : share, bytes : list Z
  PRE [ tptr field_element_type, tptr tint, tptr tuchar ]
    PROP (writable_share x_share; writable_share parity_share; readable_share encoding_share; Zlength bytes = 66;
          Forall fits_byte bytes)
    PARAMS (x_coordinate; y_is_odd; encoding)
    SEP (data_at_ x_share field_element_type x_coordinate; data_at_ parity_share tint y_is_odd;
         encoding_at encoding_share bytes encoding)
  POST [ tint ]
    EX limbs : list Z,
    PROP (coordinate_error bytes = point_is_read -> holds limbs (point_coordinate bytes))
    RETURN (error_code (coordinate_error bytes))
    SEP (match coordinate_error bytes with
         | point_is_read =>
             element_at x_share limbs x_coordinate * data_at parity_share tint (answer (point_parity bytes)) y_is_odd
         | _ => data_at_ x_share field_element_type x_coordinate * data_at_ parity_share tint y_is_odd
         end%logic;
         encoding_at encoding_share bytes encoding).

Definition decode_point_spec : ident * funspec :=
  DECLARE _p521_decode_point
  WITH point : val, encoding : val, point_share : share, encoding_share : share, bytes : list Z, gv : globals
  PRE [ tptr affine_type, tptr tuchar ]
    PROP (writable_share point_share; readable_share encoding_share; Zlength bytes = 66; Forall fits_byte bytes)
    PARAMS (point; encoding) GLOBALS (gv)
    SEP (data_at_ point_share affine_type point; encoding_at encoding_share bytes encoding;
         field_constant gv _P521_CURVE_B curve_b_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tint ]
    EX limbs : affine_limbs,
    PROP (forall numbers, snd (decoded_point bytes) = Some numbers -> affine_holds limbs numbers)
    RETURN (error_code (fst (decoded_point bytes)))
    SEP (match snd (decoded_point bytes) with
         | Some _ => affine_at point_share limbs point
         | None => data_at_ point_share affine_type point
         end;
         encoding_at encoding_share bytes encoding;
         field_constant gv _P521_CURVE_B curve_b_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition parts_type : type := Tstruct _p521_signature_parts noattr.
Definition parts_values (nonce_point response : list Z) : reptype parts_type :=
  (byte_values nonce_point, byte_values response).

Definition split_signature_spec : ident * funspec :=
  DECLARE _p521_split_signature
  WITH parts : val, wire : val, parts_share : share, wire_share : share, bytes : list Z
  PRE [ tptr parts_type, tptr tuchar ]
    PROP (writable_share parts_share; readable_share wire_share; Zlength bytes = 131; Forall fits_byte bytes)
    PARAMS (parts; wire)
    SEP (data_at_ parts_share parts_type parts;
         data_at wire_share (tarray tuchar 131) (byte_values bytes) wire)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at parts_share parts_type (parts_values (nonce_point_bytes bytes) (response_bytes bytes)) parts;
         data_at wire_share (tarray tuchar 131) (byte_values bytes) wire).

(* The bit of s goes where the first byte of an encoded point is zero. *)
Definition join_signature_spec : ident * funspec :=
  DECLARE _p521_join_signature
  WITH wire : val, parts : val, wire_share : share, parts_share : share, nonce_point : list Z, response : list Z
  PRE [ tptr tuchar, tptr parts_type ]
    PROP (writable_share wire_share; readable_share parts_share; Zlength nonce_point = 66;
          Forall fits_byte nonce_point; Zlength response = 66; Forall fits_byte response;
          has_reserved_bits nonce_point = false; Znth 0 response <= 1)
    PARAMS (wire; parts)
    SEP (data_at_ wire_share (tarray tuchar 131) wire;
         data_at parts_share parts_type (parts_values nonce_point response) parts)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at wire_share (tarray tuchar 131) (byte_values (joined_bytes nonce_point response)) wire;
         data_at parts_share parts_type (parts_values nonce_point response) parts).

(* ---- All of them, and the functions that must keep them, in the same order ---- *)

Definition encoding_specs : funspecs :=
  [copy_bytes_spec; encode_point_spec; decode_coordinate_spec; decode_point_spec; split_signature_spec;
   join_signature_spec].

Definition encoding_functions : list (ident * Clight.fundef) :=
  [(_p521_copy_bytes, Ctypes.Internal f_p521_copy_bytes);
   (_p521_encode_point, Ctypes.Internal f_p521_encode_point);
   (_p521_decode_coordinate, Ctypes.Internal f_p521_decode_coordinate);
   (_p521_decode_point, Ctypes.Internal f_p521_decode_point);
   (_p521_split_signature, Ctypes.Internal f_p521_split_signature);
   (_p521_join_signature, Ctypes.Internal f_p521_join_signature)].
