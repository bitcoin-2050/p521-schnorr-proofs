(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* A public key in the memory, what a reader answers to its bytes, and the promises of the functions that read one:
   `p521_schnorr_public_key_parse` of `src/p521_schnorr.c`, and what it calls. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program MemoryValues PointFormulas PointMemory PointSpecs EncodingSpecs.
Local Open Scope Z_scope.

(* ---- A public key ---- *)

Definition key_type : type := Tstruct _p521_schnorr_public_key noattr.

(* The limbs of both coordinates, then 66 bytes. *)
Definition key_values (limbs : affine_limbs) (encoding : list Z) : reptype key_type :=
  (words (fst limbs), (words (snd limbs), byte_values encoding)).

(* The key of the point of these numbers: limbs that hold them, and C(P). *)
Notation key_at sh limbs numbers key := (data_at sh key_type (key_values limbs (point_encoding numbers)) key).

(* A key that was refused is zeroed: it is no point of the curve. *)
Notation empty_key_at sh key := (data_at sh key_type (key_values (zero_limbs, zero_limbs) (Zrepeat 0 66)) key).

(* ---- The detail of an error ---- *)

Definition detail_type : type := Tstruct _p521_schnorr_error_detail noattr.

(* The length received, the place in a batch, the cause behind the status, the first byte received. *)
Definition detail_values (length_bytes index cause first_byte : Z) : reptype detail_type :=
  (Vlong (Int64.repr length_bytes), (Vlong (Int64.repr index), (Vint (Int.repr cause), Vint (Int.repr first_byte)))).
Definition no_detail : reptype detail_type := detail_values 0 0 0 0.

(* The caller may give no place for the detail: the library then writes it in one of its own. *)
Definition room_of_detail (sh : share) (detail : val) : mpred :=
  if eq_dec detail nullval then emp else data_at_ sh detail_type detail.
Definition detail_given (sh : share) (detail : val) (values : reptype detail_type) : mpred :=
  if eq_dec detail nullval then emp else data_at sh detail_type values detail.
Definition used_detail (detail own_detail : val) : val := if eq_dec detail nullval then own_detail else detail.
Definition used_detail_share (sh : share) (detail : val) : share := if eq_dec detail nullval then Tsh else sh.
(* The library's own place, when it is not the one used. *)
Definition unused_detail (detail own_detail : val) : mpred :=
  if eq_dec detail nullval then emp else data_at_ Tsh detail_type own_detail.

(* ---- What a reader of keys answers ---- *)

Inductive key_reading : Type :=
  | key_of_wrong_length
  | key_refused (error : point_error)
  | key_read (numbers : affine_numbers).

Definition read_key (length_bytes : Z) (bytes : list Z) : key_reading :=
  if length_bytes =? 66 then
    match decoded_point bytes with
    | (_, Some numbers) => key_read numbers
    | (error, None) => key_refused error
    end
  else key_of_wrong_length.

(* The numbers of `p521_schnorr_status`. *)
Definition point_error_status (error : point_error) : Z :=
  match error with
  | point_is_read => 0
  | reserved_bits_set => 2
  | coordinate_not_below_prime => 3
  | not_on_curve => 4
  end.
Definition key_status (reading : key_reading) : Z :=
  match reading with
  | key_of_wrong_length => 1
  | key_refused error => point_error_status error
  | key_read _ => 0
  end.

(* The detail says the length when it is wrong, and the first byte when a reserved bit is set in it. *)
Definition key_detail (length_bytes : Z) (bytes : list Z) : reptype detail_type :=
  match read_key length_bytes bytes with
  | key_of_wrong_length => detail_values length_bytes 0 0 0
  | key_refused reserved_bits_set => detail_values 0 0 0 (Znth 0 bytes)
  | _ => no_detail
  end.

(* ---- The promises ---- *)

Definition zero_bytes_spec : ident * funspec :=
  DECLARE _p521_zero_bytes
  WITH address : val, sh : share, count : Z
  PRE [ tptr tuchar, tulong ]
    PROP (writable_share sh; 0 <= count <= Int.max_signed)
    PARAMS (address; Vlong (Int64.repr count))
    SEP (data_at_ sh (tarray tuchar count) address)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh (tarray tuchar count) (byte_values (Zrepeat 0 count)) address).

Definition start_detail_spec : ident * funspec :=
  DECLARE _p521_start_detail
  WITH detail : val, own_detail : val, detail_share : share
  PRE [ tptr detail_type, tptr detail_type ]
    PROP (writable_share detail_share; is_pointer_or_null detail)
    PARAMS (detail; own_detail)
    SEP (room_of_detail detail_share detail; data_at_ Tsh detail_type own_detail)
  POST [ tptr detail_type ]
    PROP () RETURN (used_detail detail own_detail)
    SEP (data_at (used_detail_share detail_share detail) detail_type no_detail (used_detail detail own_detail);
         unused_detail detail own_detail).

Definition public_key_zero_spec : ident * funspec :=
  DECLARE _p521_public_key_zero
  WITH public_key : val, sh : share
  PRE [ tptr key_type ]
    PROP (writable_share sh) PARAMS (public_key) SEP (data_at_ sh key_type public_key)
  POST [ tvoid ]
    PROP () RETURN () SEP (empty_key_at sh public_key).

Definition public_key_status_spec : ident * funspec :=
  DECLARE _p521_public_key_status
  WITH error : point_error
  PRE [ tint ]
    PROP () PARAMS (error_code error) SEP ()
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr (point_error_status error))) SEP ().

Definition public_key_set_spec : ident * funspec :=
  DECLARE _p521_public_key_set
  WITH public_key : val, point : val, key_share : share, point_share : share, limbs : affine_limbs,
       numbers : affine_numbers
  PRE [ tptr key_type, tptr affine_type ]
    PROP (writable_share key_share; readable_share point_share; affine_holds limbs numbers)
    PARAMS (public_key; point)
    SEP (data_at_ key_share key_type public_key; affine_at point_share limbs point)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (key_at key_share limbs numbers public_key; affine_at point_share limbs point).

(* The bytes are read only when their length is the right one: they can be anywhere otherwise, NULL included. *)
Definition bytes_of_key (sh : share) (length_bytes : Z) (bytes : list Z) (address : val) : mpred :=
  if length_bytes =? 66 then data_at sh (tarray tuchar 66) (byte_values bytes) address else emp.

Definition public_key_parse_spec : ident * funspec :=
  DECLARE _p521_schnorr_public_key_parse
  WITH public_key : val, address : val, detail : val, key_share : share, bytes_share : share, detail_share : share,
       length_bytes : Z, bytes : list Z, gv : globals
  PRE [ tptr key_type, tptr tuchar, tulong, tptr detail_type ]
    PROP (writable_share key_share; readable_share bytes_share; writable_share detail_share;
          0 <= length_bytes <= Int64.max_unsigned; length_bytes = 66 -> Zlength bytes = 66 /\ Forall fits_byte bytes;
          is_pointer_or_null address; is_pointer_or_null detail)
    PARAMS (public_key; address; Vlong (Int64.repr length_bytes); detail) GLOBALS (gv)
    SEP (data_at_ key_share key_type public_key; bytes_of_key bytes_share length_bytes bytes address;
         room_of_detail detail_share detail; field_constant gv _P521_CURVE_B curve_b_limbs;
         field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tint ]
    EX limbs : affine_limbs,
    PROP (forall numbers, read_key length_bytes bytes = key_read numbers -> affine_holds limbs numbers)
    RETURN (Vint (Int.repr (key_status (read_key length_bytes bytes))))
    SEP (match read_key length_bytes bytes with
         | key_read numbers => key_at key_share limbs numbers public_key
         | _ => empty_key_at key_share public_key
         end;
         bytes_of_key bytes_share length_bytes bytes address;
         detail_given detail_share detail (key_detail length_bytes bytes);
         field_constant gv _P521_CURVE_B curve_b_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition public_key_serialize_spec : ident * funspec :=
  DECLARE _p521_schnorr_public_key_serialize
  WITH public_key : val, address : val, key_share : share, bytes_share : share, limbs : affine_limbs,
       numbers : affine_numbers
  PRE [ tptr key_type, tptr tuchar ]
    PROP (readable_share key_share; writable_share bytes_share)
    PARAMS (public_key; address)
    SEP (key_at key_share limbs numbers public_key; data_at_ bytes_share (tarray tuchar 66) address)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (key_at key_share limbs numbers public_key;
         data_at bytes_share (tarray tuchar 66) (byte_values (point_encoding numbers)) address).

(* ---- All of them, and the functions that must keep them, in the same order ---- *)

Definition key_specs : funspecs :=
  [zero_bytes_spec; start_detail_spec; public_key_zero_spec; public_key_status_spec; public_key_set_spec;
   public_key_parse_spec; public_key_serialize_spec].

Definition key_functions : list (ident * Clight.fundef) :=
  [(_p521_zero_bytes, Ctypes.Internal f_p521_zero_bytes);
   (_p521_start_detail, Ctypes.Internal f_p521_start_detail);
   (_p521_public_key_zero, Ctypes.Internal f_p521_public_key_zero);
   (_p521_public_key_status, Ctypes.Internal f_p521_public_key_status);
   (_p521_public_key_set, Ctypes.Internal f_p521_public_key_set);
   (_p521_schnorr_public_key_parse, Ctypes.Internal f_p521_schnorr_public_key_parse);
   (_p521_schnorr_public_key_serialize, Ctypes.Internal f_p521_schnorr_public_key_serialize)].
