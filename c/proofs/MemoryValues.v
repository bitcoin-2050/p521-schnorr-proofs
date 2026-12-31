(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What the promises of the functions say of the memory, whatever the function: numbers of 128 bits, masks and answers,
   bytes and limbs of a number, constants of the library. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification SpecificationShake Program.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.

(* ---- 128-bit numbers ---- *)

Definition uint128_type : type := Tstruct _p521_uint128 noattr.

(* A number as its low and its high words. *)
Definition uint128 (value : Z) : reptype uint128_type :=
  (Vlong (Int64.repr value), Vlong (Int64.repr (value / 2 ^ 64))).

Definition fits_word (word : Z) : Prop := 0 <= word < 2 ^ 64.

(* ---- Yes and no ---- *)

(* Every bit set for yes, none for no. *)
Definition mask_of (is_yes : bool) : Z := if is_yes then Int64.max_unsigned else 0.

(* An answer of the C: 1 for yes, 0 for no. *)
Definition answer (is_yes : bool) : val := Vint (Int.repr (if is_yes then 1 else 0)).

(* ---- Numbers cut into limbs and into bytes ---- *)

(* The limbs of a number, each of 58 bits, the lowest first: the bits above the last limb are dropped. *)
Definition limbs_of_number (count value : Z) : list Z :=
  map (fun place => value / 2 ^ (limb_bits * place) mod 2 ^ limb_bits) (upto (Z.to_nat count)).

(* Bytes as the memory holds them. *)
Definition byte_values (bytes : list Z) : list val := map (fun byte => Vint (Int.repr byte)) bytes.

Definition fits_byte (byte : Z) : Prop := 0 <= byte < 2 ^ 8.

(* The bytes of a number, the first one weighing the most. *)
Definition bytes_of_number (count value : Z) : list Z :=
  map (fun place => value / 2 ^ (8 * (count - 1 - place)) mod 2 ^ 8) (upto (Z.to_nat count)).

(* ---- The constants of the field and of the curve ---- *)

(* A constant, in the memory that the program starts with. *)
Definition field_constant (gv : globals) (name : ident) (limbs : list Z) : mpred :=
  data_at Ers field_element_type (words limbs) (gv name).

Definition zero_limbs : list Z := Zrepeat 0 9.

(* ---- Bytes, spans and the constants of SHAKE256 and of the draft ---- *)

(* The offsets of rho and the round constants, computed by the specification: the library must hold them. *)
Definition rho_offset_table : list val :=
  map (fun place => Vint (Int.repr (Z.of_nat (rho_offset (place mod 5) (place / 5) mod 64)))) (seq 0 25).

Definition round_constant_table : list val := map (fun round => Vlong (Int64.repr (round_constant round))) (seq 0 24).

Definition rho_offsets_at (gv : globals) : mpred :=
  data_at Ers (tarray tuint 25) rho_offset_table (gv _P521_KECCAK_RHO_OFFSETS).

Definition keccak_tables (gv : globals) : mpred :=
  sepcon (rho_offsets_at gv) (data_at Ers (tarray tulong 24) round_constant_table (gv _P521_KECCAK_ROUND_CONSTANTS)).

(* Bytes in memory. No byte at all may be at any address, NULL included: the library reads none. *)
Definition bytes_at (sh : share) (bytes : list Z) (address : val) : mpred :=
  if Z.eq_dec (Zlength bytes) 0 then emp
  else data_at sh (tarray tuchar (Zlength bytes)) (byte_values bytes) address.

Definition byte_span_type : type := Tstruct _p521_byte_span noattr.

(* A span: the address of its bytes and their count. *)
Definition span_at (sh : share) (span : val) (bytes_address : val) (bytes : list Z) : mpred :=
  data_at sh byte_span_type (bytes_address, Vlong (Int64.repr (Zlength bytes))) span.

(* A text of the draft as the library holds it: a span, and the characters with a final zero, read as bytes. The
   translation types the characters as signed on some systems and unsigned on others; the bytes are the same. *)
Definition draft_text_at (gv : globals) (span_name literal_name : ident) (text : list Z) : mpred :=
  sepcon (span_at Ers (gv span_name) (gv literal_name) text)
    (data_at Ers (tarray tuchar (Zlength text + 1)) (byte_values (text ++ [0])) (gv literal_name)).

(* The fields given to a hash: for each one, the share of its bytes, their address and the bytes. *)
Definition hashed_field : Type := (share * val * list Z)%type.

Definition hashed_bytes (field : hashed_field) : list Z := snd field.

Definition hashed_bytes_at (field : hashed_field) : mpred :=
  bytes_at (fst (fst field)) (snd field) (snd (fst field)).

Definition hashed_span (field : hashed_field) : reptype byte_span_type :=
  (snd (fst field), Vlong (Int64.repr (Zlength (snd field)))).

Definition hashed_field_fits (field : hashed_field) : Prop :=
  readable_share (fst (fst field)) /\ is_pointer_or_null (snd (fst field)) /\ Forall fits_byte (snd field) /\
  Zlength (snd field) <= Int64.max_unsigned.

(* The three texts of the draft that the verification reads. *)
Definition draft_texts (gv : globals) : mpred :=
  sepcon (draft_text_at gv _P521_PROFILE_ID ___stringlit_1 profile_name)
    (sepcon (draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name)
      (draft_text_at gv _P521_CHALLENGE_TAG ___stringlit_3 challenge_tag)).
