(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The verification of a signature in C, from src/verify.h: what the library answers to a key, a message and a
   signature, as one closed function, and the promises of the functions that compute it. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification SpecificationShake Program MemoryValues PointFormulas PointMemory
  PointSpecs EncodingSpecs ScalarSpecs PublicKeySpecs MultiplicationFormulas MultiplicationSpecs VerifyFormulas.
Local Open Scope Z_scope.

(* ---- The promises ---- *)

Definition decoded_type : type := Tstruct _p521_decoded_signature noattr.

(* The parts of a signature are split; R and s are still to read. *)
Definition decoded_before (sh : share) (nonce_point response : list Z) (decoded : val) : mpred :=
  (field_at sh decoded_type (DOT _parts) (parts_values nonce_point response) decoded *
   field_at_ sh decoded_type (DOT _nonce_point) decoded * field_at_ sh decoded_type (DOT _response) decoded)%logic.

(* R and s read, when the reading answers yes. *)
Definition decoded_after (sh : share) (nonce_point response : list Z) (nonce_limbs : affine_limbs)
    (decoded : val) : mpred :=
  (field_at sh decoded_type (DOT _parts) (parts_values nonce_point response) decoded *
   if parts_status nonce_point response =? status_ok
   then field_at sh decoded_type (DOT _nonce_point) (affine_words nonce_limbs) decoded *
        field_at sh decoded_type (DOT _response) (words (limbs_of_number 9 (big_endian_value response))) decoded
   else field_at_ sh decoded_type (DOT _nonce_point) decoded * field_at_ sh decoded_type (DOT _response) decoded)%logic.

Definition decode_parts_spec : ident * funspec :=
  DECLARE _p521_decode_parts
  WITH decoded : val, sh : share, nonce_point : list Z, response : list Z, gv : globals
  PRE [ tptr decoded_type ]
    PROP (writable_share sh; Zlength nonce_point = 66; Forall fits_byte nonce_point; Zlength response = 66;
          Forall fits_byte response)
    PARAMS (decoded) GLOBALS (gv)
    SEP (decoded_before sh nonce_point response decoded; order_limbs gv;
         field_constant gv _P521_CURVE_B curve_b_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tint ]
    EX nonce_limbs : affine_limbs,
    PROP (parts_status nonce_point response = status_ok ->
          forall numbers, nonce_point_of nonce_point = Some numbers -> affine_holds nonce_limbs numbers)
    RETURN (Vint (Int.repr (parts_status nonce_point response)))
    SEP (decoded_after sh nonce_point response nonce_limbs decoded; order_limbs gv;
         field_constant gv _P521_CURVE_B curve_b_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition read_wire_spec : ident * funspec :=
  DECLARE _p521_read_wire
  WITH parts : val, signature : val, detail : val, parts_share : share, span_share : share, bytes_share : share,
       detail_share : share, bytes_address : val, signature_bytes : list Z
  PRE [ tptr parts_type, tptr byte_span_type, tptr detail_type ]
    PROP (writable_share parts_share; readable_share span_share; readable_share bytes_share;
          writable_share detail_share; Forall fits_byte signature_bytes;
          Zlength signature_bytes <= Int64.max_unsigned)
    PARAMS (parts; signature; detail)
    SEP (data_at_ parts_share parts_type parts; span_at span_share signature bytes_address signature_bytes;
         bytes_at bytes_share signature_bytes bytes_address; data_at_ detail_share detail_type detail)
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr (wire_status signature_bytes)))
    SEP (if wire_status signature_bytes =? status_ok
         then data_at parts_share parts_type
                (parts_values (nonce_point_bytes signature_bytes) (response_bytes signature_bytes)) parts
         else data_at_ parts_share parts_type parts;
         span_at span_share signature bytes_address signature_bytes;
         bytes_at bytes_share signature_bytes bytes_address; data_at_ detail_share detail_type detail).

(* What reading a whole signature answers: its bytes first, then R and s. *)
Definition signature_status (signature : list Z) : Z :=
  if negb (wire_status signature =? status_ok) then wire_status signature
  else parts_status (nonce_point_bytes signature) (response_bytes signature).

(* The signature split, and R and s read when the reading answers yes; nothing is said when the bytes are refused. *)
Definition decoded_read (sh : share) (signature : list Z) (nonce_limbs : affine_limbs) (decoded : val) : mpred :=
  if wire_status signature =? status_ok
  then (decoded_after sh (nonce_point_bytes signature) (response_bytes signature) nonce_limbs decoded *
        spacer sh 132 136 decoded)%logic
  else data_at_ sh decoded_type decoded.

Definition decode_signature_spec : ident * funspec :=
  DECLARE _p521_decode_signature
  WITH decoded : val, signature : val, detail : val, decoded_share : share, span_share : share,
       bytes_share : share, detail_share : share, bytes_address : val, signature_bytes : list Z, gv : globals
  PRE [ tptr decoded_type, tptr byte_span_type, tptr detail_type ]
    PROP (writable_share decoded_share; readable_share span_share; readable_share bytes_share;
          writable_share detail_share; Forall fits_byte signature_bytes;
          Zlength signature_bytes <= Int64.max_unsigned)
    PARAMS (decoded; signature; detail) GLOBALS (gv)
    SEP (data_at_ decoded_share decoded_type decoded; span_at span_share signature bytes_address signature_bytes;
         bytes_at bytes_share signature_bytes bytes_address; data_at_ detail_share detail_type detail;
         order_limbs gv; field_constant gv _P521_CURVE_B curve_b_limbs;
         field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tint ]
    EX nonce_limbs : affine_limbs,
    PROP (signature_status signature_bytes = status_ok ->
          forall numbers, nonce_point_of (nonce_point_bytes signature_bytes) = Some numbers ->
          affine_holds nonce_limbs numbers)
    RETURN (Vint (Int.repr (signature_status signature_bytes)))
    SEP (decoded_read decoded_share signature_bytes nonce_limbs decoded;
         span_at span_share signature bytes_address signature_bytes;
         bytes_at bytes_share signature_bytes bytes_address; data_at_ detail_share detail_type detail;
         order_limbs gv; field_constant gv _P521_CURVE_B curve_b_limbs;
         field_constant gv _P521_FIELD_ZERO zero_limbs).

(* The point of a key read: its two coordinates copied, and whether they are a point of the curve. *)
Definition public_key_point_spec : ident * funspec :=
  DECLARE _p521_public_key_point
  WITH point : val, public_key : val, point_share : share, key_share : share, limbs : affine_limbs,
       numbers : affine_numbers, gv : globals
  PRE [ tptr affine_type, tptr key_type ]
    PROP (writable_share point_share; readable_share key_share; affine_holds limbs numbers)
    PARAMS (point; public_key) GLOBALS (gv)
    SEP (data_at_ point_share affine_type point; key_at key_share limbs numbers public_key;
         field_constant gv _P521_CURVE_B curve_b_limbs)
  POST [ tint ]
    PROP () RETURN (answer (is_on_curve numbers))
    SEP (affine_at point_share limbs point; key_at key_share limbs numbers public_key;
         field_constant gv _P521_CURVE_B curve_b_limbs).

(* The constants that a verification reads, in the memory that the program starts with. *)
Definition verify_constants (gv : globals) (tables : table_limbs) : mpred :=
  (order_limbs gv * field_constant gv _P521_CURVE_B curve_b_limbs * draft_texts gv * keccak_tables gv *
   tables_at gv tables * point_constants gv)%logic.

Definition equation_holds_spec : ident * funspec :=
  DECLARE _p521_equation_holds
  WITH decoded : val, challenge : val, key_point : val, decoded_share : share, challenge_share : share,
       key_share : share, nonce_point : list Z, response : list Z, nonce_limbs : affine_limbs,
       nonce_numbers : affine_numbers, challenge_hash : list Z, key_limbs : affine_limbs,
       key_numbers : affine_numbers, tables : table_limbs, table_numbers : list (list affine_numbers), gv : globals
  PRE [ tptr decoded_type, tptr tuchar, tptr affine_type ]
    PROP (readable_share decoded_share; readable_share challenge_share; readable_share key_share;
          Zlength response = 66; Forall fits_byte response; Zlength challenge_hash = 32;
          Forall fits_byte challenge_hash; affine_holds nonce_limbs nonce_numbers; affine_holds key_limbs key_numbers;
          tables_hold tables table_numbers)
    PARAMS (decoded; challenge; key_point) GLOBALS (gv)
    SEP (field_at decoded_share decoded_type (DOT _parts) (parts_values nonce_point response) decoded;
         field_at decoded_share decoded_type (DOT _nonce_point) (affine_words nonce_limbs) decoded;
         data_at challenge_share (tarray tuchar 32) (byte_values challenge_hash) challenge;
         affine_at key_share key_limbs key_point; tables_at gv tables; point_constants gv)
  POST [ tint ]
    PROP ()
    RETURN (answer (is_affine_point (generator_minus_point table_numbers (big_endian_value response)
                                       (big_endian_value challenge_hash) key_numbers) nonce_numbers))
    SEP (field_at decoded_share decoded_type (DOT _parts) (parts_values nonce_point response) decoded;
         field_at decoded_share decoded_type (DOT _nonce_point) (affine_words nonce_limbs) decoded;
         data_at challenge_share (tarray tuchar 32) (byte_values challenge_hash) challenge;
         affine_at key_share key_limbs key_point; tables_at gv tables; point_constants gv).

Definition verify_parts_spec : ident * funspec :=
  DECLARE _p521_verify_parts
  WITH decoded : val, key_point : val, key_encoding : val, message_span : val, decoded_share : share,
       key_point_share : share, encoding_share : share, span_share : share, message : hashed_field,
       nonce_point : list Z, response : list Z, key_limbs : affine_limbs, key_numbers : affine_numbers,
       tables : table_limbs, table_numbers : list (list affine_numbers), gv : globals
  PRE [ tptr decoded_type, tptr affine_type, tptr tuchar, tptr byte_span_type ]
    PROP (writable_share decoded_share; readable_share key_point_share; readable_share encoding_share;
          readable_share span_share; hashed_field_fits message; Zlength nonce_point = 66;
          Forall fits_byte nonce_point; Zlength response = 66; Forall fits_byte response;
          affine_holds key_limbs key_numbers; tables_hold tables table_numbers)
    PARAMS (decoded; key_point; key_encoding; message_span) GLOBALS (gv)
    SEP (decoded_before decoded_share nonce_point response decoded; affine_at key_point_share key_limbs key_point;
         data_at encoding_share (tarray tuchar 66) (byte_values (point_encoding key_numbers)) key_encoding;
         data_at span_share byte_span_type (hashed_span message) message_span; hashed_bytes_at message;
         verify_constants gv tables)
  POST [ tint ]
    EX nonce_limbs : affine_limbs,
    PROP ()
    RETURN (Vint (Int.repr (parts_verdict table_numbers key_numbers (hashed_bytes message) nonce_point response)))
    SEP (decoded_after decoded_share nonce_point response nonce_limbs decoded;
         affine_at key_point_share key_limbs key_point;
         data_at encoding_share (tarray tuchar 66) (byte_values (point_encoding key_numbers)) key_encoding;
         data_at span_share byte_span_type (hashed_span message) message_span; hashed_bytes_at message;
         verify_constants gv tables).

Definition verify_wire_spec : ident * funspec :=
  DECLARE _p521_verify_wire
  WITH public_key : val, message_span : val, signature : val, detail : val, key_share : share,
       message_span_share : share, signature_span_share : share, signature_share : share, detail_share : share,
       key_limbs : affine_limbs, key_numbers : affine_numbers, message : hashed_field, signature_address : val,
       signature_bytes : list Z, tables : table_limbs, table_numbers : list (list affine_numbers), gv : globals
  PRE [ tptr key_type, tptr byte_span_type, tptr byte_span_type, tptr detail_type ]
    PROP (readable_share key_share; readable_share message_span_share; hashed_field_fits message;
          readable_share signature_span_share; readable_share signature_share; writable_share detail_share;
          affine_holds key_limbs key_numbers; Forall fits_byte signature_bytes;
          Zlength signature_bytes <= Int64.max_unsigned; tables_hold tables table_numbers)
    PARAMS (public_key; message_span; signature; detail) GLOBALS (gv)
    SEP (key_at key_share key_limbs key_numbers public_key;
         data_at message_span_share byte_span_type (hashed_span message) message_span; hashed_bytes_at message;
         span_at signature_span_share signature signature_address signature_bytes;
         bytes_at signature_share signature_bytes signature_address; data_at_ detail_share detail_type detail;
         verify_constants gv tables)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (verify_status table_numbers key_numbers (hashed_bytes message) signature_bytes)))
    SEP (key_at key_share key_limbs key_numbers public_key;
         data_at message_span_share byte_span_type (hashed_span message) message_span; hashed_bytes_at message;
         span_at signature_span_share signature signature_address signature_bytes;
         bytes_at signature_share signature_bytes signature_address; data_at_ detail_share detail_type detail;
         verify_constants gv tables).

(* The verification of the library: for any message and any bytes given as a signature, under a key read, the status
   that `verify_status` gives. *)
Definition schnorr_verify_spec : ident * funspec :=
  DECLARE _p521_schnorr_verify
  WITH public_key : val, message : val, signature : val, detail : val, key_share : share, message_share : share,
       signature_share : share, detail_share : share, key_limbs : affine_limbs, key_numbers : affine_numbers,
       message_bytes : list Z, signature_bytes : list Z, tables : table_limbs,
       table_numbers : list (list affine_numbers), gv : globals
  PRE [ tptr key_type, tptr tuchar, tulong, tptr tuchar, tulong, tptr detail_type ]
    PROP (readable_share key_share; readable_share message_share; readable_share signature_share;
          writable_share detail_share; affine_holds key_limbs key_numbers;
          Forall fits_byte message_bytes; Zlength message_bytes <= Int64.max_unsigned; is_pointer_or_null message;
          Forall fits_byte signature_bytes; Zlength signature_bytes <= Int64.max_unsigned;
          is_pointer_or_null detail; tables_hold tables table_numbers)
    PARAMS (public_key; message; Vlong (Int64.repr (Zlength message_bytes)); signature;
            Vlong (Int64.repr (Zlength signature_bytes)); detail) GLOBALS (gv)
    SEP (key_at key_share key_limbs key_numbers public_key; bytes_at message_share message_bytes message;
         bytes_at signature_share signature_bytes signature; room_of_detail detail_share detail;
         verify_constants gv tables)
  POST [ tint ]
    EX detail_values : reptype detail_type,
    PROP ()
    RETURN (Vint (Int.repr (verify_status table_numbers key_numbers message_bytes signature_bytes)))
    SEP (key_at key_share key_limbs key_numbers public_key; bytes_at message_share message_bytes message;
         bytes_at signature_share signature_bytes signature; detail_given detail_share detail detail_values;
         verify_constants gv tables).

(* ---- All of them, and the functions that must keep them, in the same order ---- *)

Definition verify_specs : funspecs :=
  [decode_parts_spec; read_wire_spec; decode_signature_spec; public_key_point_spec; equation_holds_spec;
   verify_parts_spec; verify_wire_spec; schnorr_verify_spec].

Definition verify_functions : list (ident * Clight.fundef) :=
  [(_p521_decode_parts, Ctypes.Internal f_p521_decode_parts);
   (_p521_read_wire, Ctypes.Internal f_p521_read_wire);
   (_p521_decode_signature, Ctypes.Internal f_p521_decode_signature);
   (_p521_public_key_point, Ctypes.Internal f_p521_public_key_point);
   (_p521_equation_holds, Ctypes.Internal f_p521_equation_holds);
   (_p521_verify_parts, Ctypes.Internal f_p521_verify_parts);
   (_p521_verify_wire, Ctypes.Internal f_p521_verify_wire);
   (_p521_schnorr_verify, Ctypes.Internal f_p521_schnorr_verify)].
