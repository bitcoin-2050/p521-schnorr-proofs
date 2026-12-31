(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the C on the numbers that a verification reads, from src/scalar.h and src/wnaf.h: the response
   read as a number below n, and the public numbers, their bits and their signed digits. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program MemoryValues Operands PointMemory SignedDigits.
Local Open Scope Z_scope.

(* ---- Numbers modulo n ---- *)

Definition scalar_type : type := Tstruct _p521_scalar noattr.

(* Nine limbs of at most 58 bits. *)
Definition nine_limbs (limbs : list Z) : Prop :=
  Zlength limbs = 9 /\ Forall (fun limb => 0 <= limb < 2 ^ limb_bits) limbs.

(* The order n in the limbs of the library, in the memory that the program starts with. *)
Definition order_limbs (gv : globals) : mpred :=
  data_at Ers (tarray tulong 9) (words (limbs_of_number 9 group_order)) (gv _P521_ORDER_LIMBS).

(* 1 when the first number is below the second, 0 otherwise. *)
Definition borrow_of (minuend subtrahend : Z) : Z := if minuend <? subtrahend then 1 else 0.

(* The difference may be written over the number that is taken away. *)
Definition subtract_limbs_spec : ident * funspec :=
  DECLARE _p521_subtract_limbs
  WITH layout : unary_placement, difference : val, minuend : val, subtrahend : val, difference_share : share,
       minuend_share : share, minuend_limbs : list Z, subtrahend_limbs : list Z
  PRE [ tptr tulong, tptr tulong, tptr tulong ]
    PROP (writable_share difference_share; readable_share minuend_share; placed_alone layout difference subtrahend;
          nine_limbs minuend_limbs; nine_limbs subtrahend_limbs)
    PARAMS (difference; minuend; subtrahend)
    SEP (value_before (tarray tulong 9) layout difference_share difference subtrahend (words subtrahend_limbs);
         data_at minuend_share (tarray tulong 9) (words minuend_limbs) minuend)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (borrow_of (limbs_value minuend_limbs) (limbs_value subtrahend_limbs))))
    SEP (data_at difference_share (tarray tulong 9)
           (words (limbs_of_number 9 (limbs_value minuend_limbs - limbs_value subtrahend_limbs))) difference;
         data_at minuend_share (tarray tulong 9) (words minuend_limbs) minuend;
         kept_value (tarray tulong 9) layout subtrahend (words subtrahend_limbs)).

Definition is_below_order_spec : ident * funspec :=
  DECLARE _p521_is_below_order
  WITH limbs : val, sh : share, numbers : list Z, gv : globals
  PRE [ tptr tulong ]
    PROP (readable_share sh; nine_limbs numbers)
    PARAMS (limbs) GLOBALS (gv)
    SEP (data_at sh (tarray tulong 9) (words numbers) limbs; order_limbs gv)
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (mask_of (limbs_value numbers <? group_order))))
    SEP (data_at sh (tarray tulong 9) (words numbers) limbs; order_limbs gv).

(* 66 bytes give a scalar exactly when their number is below n: it is then in the limbs, and nothing is reduced. *)
Definition scalar_from_bytes_spec : ident * funspec :=
  DECLARE _p521_scalar_from_bytes
  WITH scalar : val, bytes : val, scalar_share : share, bytes_share : share, numbers : list Z, gv : globals
  PRE [ tptr scalar_type, tptr tuchar ]
    PROP (writable_share scalar_share; readable_share bytes_share; Zlength numbers = 66; Forall fits_byte numbers)
    PARAMS (scalar; bytes) GLOBALS (gv)
    SEP (data_at_ scalar_share scalar_type scalar;
         data_at bytes_share (tarray tuchar 66) (byte_values numbers) bytes; order_limbs gv)
  POST [ tint ]
    PROP () RETURN (answer (big_endian_value numbers <? group_order))
    SEP (if big_endian_value numbers <? group_order
         then data_at scalar_share scalar_type (words (limbs_of_number 9 (big_endian_value numbers))) scalar
         else data_at_ scalar_share scalar_type scalar;
         data_at bytes_share (tarray tuchar 66) (byte_values numbers) bytes; order_limbs gv).

(* ---- Public numbers ---- *)

Definition public_number_type : type := Tstruct _p521_public_number noattr.

(* The 64-bit word of a number at a place, the lowest place first. *)
Definition public_word (value place : Z) : Z := value / 2 ^ (64 * place) mod 2 ^ 64.

(* The nine words that hold a number below 2^576. *)
Definition public_words (value : Z) : list Z := map (public_word value) (upto 9).

(* What nine words can hold. *)
Definition public_number_bound : Z := 2 ^ 576.

Definition public_number_from_bytes_spec : ident * funspec :=
  DECLARE _p521_public_number_from_bytes
  WITH number : val, bytes : val, number_share : share, bytes_share : share, numbers : list Z
  PRE [ tptr public_number_type, tptr tuchar, tulong ]
    PROP (writable_share number_share; readable_share bytes_share; Zlength numbers <= 72; Forall fits_byte numbers)
    PARAMS (number; bytes; Vlong (Int64.repr (Zlength numbers)))
    SEP (data_at_ number_share public_number_type number;
         data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at number_share public_number_type (words (public_words (big_endian_value numbers))) number;
         data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes).

Definition public_number_word_spec : ident * funspec :=
  DECLARE _p521_public_number_word
  WITH number : val, sh : share, value : Z, place : Z
  PRE [ tptr public_number_type, tulong ]
    PROP (readable_share sh; 0 <= value < public_number_bound; 0 <= place <= Int64.max_unsigned)
    PARAMS (number; Vlong (Int64.repr place))
    SEP (data_at sh public_number_type (words (public_words value)) number)
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (public_word value place)))
    SEP (data_at sh public_number_type (words (public_words value)) number).

Definition public_number_bits_spec : ident * funspec :=
  DECLARE _p521_public_number_bits
  WITH number : val, sh : share, value : Z, start : Z, count : Z
  PRE [ tptr public_number_type, tulong, tuint ]
    PROP (readable_share sh; 0 <= value < public_number_bound; 0 <= start <= Int.max_unsigned; 1 <= count <= 32)
    PARAMS (number; Vlong (Int64.repr start); Vint (Int.repr count))
    SEP (data_at sh public_number_type (words (public_words value)) number)
  POST [ tuint ]
    PROP () RETURN (Vint (Int.repr (value / 2 ^ start mod 2 ^ count)))
    SEP (data_at sh public_number_type (words (public_words value)) number).

Definition public_number_slice_spec : ident * funspec :=
  DECLARE _p521_public_number_slice
  WITH slice : val, number : val, slice_share : share, number_share : share, value : Z, first_word : Z,
       word_count : Z
  PRE [ tptr public_number_type, tptr public_number_type, tulong, tulong ]
    PROP (writable_share slice_share; readable_share number_share; 0 <= value < public_number_bound;
          0 <= first_word <= 9; 0 <= word_count <= 9)
    PARAMS (slice; number; Vlong (Int64.repr first_word); Vlong (Int64.repr word_count))
    SEP (data_at_ slice_share public_number_type slice;
         data_at number_share public_number_type (words (public_words value)) number)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at slice_share public_number_type
           (words (public_words (value / 2 ^ (64 * first_word) mod 2 ^ (64 * word_count)))) slice;
         data_at number_share public_number_type (words (public_words value)) number).

(* ---- Signed digits ---- *)

(* Digits as the memory holds them, in 16 bits. *)
Definition digit_values (digits : list Z) : list val := map (fun digit => Vint (Int.repr digit)) digits.

(* The digits of `signed_digits`, and the place after the highest that is not zero, or any place above it. *)
Definition wnaf_digits_spec : ident * funspec :=
  DECLARE _p521_wnaf_digits
  WITH digits : val, number : val, digits_share : share, number_share : share, value : Z, bit_length : Z,
       window : Z
  PRE [ tptr tshort, tptr public_number_type, tulong, tuint ]
    PROP (writable_share digits_share; readable_share number_share; 1 <= bit_length <= 520;
          0 <= value < 2 ^ bit_length; 2 <= window <= 15)
    PARAMS (digits; number; Vlong (Int64.repr bit_length); Vint (Int.repr window))
    SEP (data_at_ digits_share (tarray tshort (bit_length + 1)) digits;
         data_at number_share public_number_type (words (public_words value)) number)
  POST [ tulong ]
    EX digit_count : Z,
    PROP (0 <= digit_count <= (bit_length + 1)%Z;
          Forall (fun digit => digit = 0)
            (sublist digit_count (bit_length + 1) (signed_digits window value bit_length)))
    RETURN (Vlong (Int64.repr digit_count))
    SEP (data_at digits_share (tarray tshort (bit_length + 1))
           (digit_values (signed_digits window value bit_length)) digits;
         data_at number_share public_number_type (words (public_words value)) number).

(* ---- All of them, and the functions that must keep them, in the same order ---- *)

Definition scalar_specs : funspecs :=
  [subtract_limbs_spec; is_below_order_spec; scalar_from_bytes_spec; public_number_from_bytes_spec;
   public_number_word_spec; public_number_bits_spec; public_number_slice_spec; wnaf_digits_spec].

Definition scalar_functions : list (ident * Clight.fundef) :=
  [(_p521_subtract_limbs, Ctypes.Internal f_p521_subtract_limbs);
   (_p521_is_below_order, Ctypes.Internal f_p521_is_below_order);
   (_p521_scalar_from_bytes, Ctypes.Internal f_p521_scalar_from_bytes);
   (_p521_public_number_from_bytes, Ctypes.Internal f_p521_public_number_from_bytes);
   (_p521_public_number_word, Ctypes.Internal f_p521_public_number_word);
   (_p521_public_number_bits, Ctypes.Internal f_p521_public_number_bits);
   (_p521_public_number_slice, Ctypes.Internal f_p521_public_number_slice);
   (_p521_wnaf_digits, Ctypes.Internal f_p521_wnaf_digits)].
