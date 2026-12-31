(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the arithmetic modulo n of `src/scalar.h`. A scalar is the only nine limbs of 58 bits of a number
   below n: the promises speak of this number, and each result is the number that its name says, modulo n. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program MemoryValues Operands PointMemory ScalarSpecs ArrayParts.
Local Open Scope Z_scope.

(* ---- A scalar, and a wide number ---- *)

Definition is_scalar (value : Z) : Prop := 0 <= value < group_order.

Definition scalar_words (value : Z) : reptype scalar_type := words (limbs_of_number 9 value).
Notation scalar_at sh value scalar := (data_at sh scalar_type (scalar_words value) scalar).

(* A number in eighteen limbs, as the product of two scalars. *)
Notation wide_at sh value wide := (data_at sh (tarray tulong 18) (words (limbs_of_number 18 value)) wide).
Definition wide_bound : Z := 2 ^ 1044.

(* 2^521 - n: the bits of a number from 521 up weigh this much modulo n. *)
Definition order_complement : Z := 2 ^ 521 - group_order.
Definition folded (value : Z) : Z := value mod 2 ^ 521 + value / 2 ^ 521 * order_complement.

(* The five limbs of this factor, and zero, in the memory that the program starts with. *)
Definition complement_limbs (gv : globals) : mpred :=
  data_at Ers (tarray tulong 5) (words (limbs_of_number 5 order_complement)) (gv _P521_ORDER_COMPLEMENT_LIMBS).
Definition scalar_zero (gv : globals) : mpred := data_at Ers scalar_type (scalar_words 0) (gv _P521_SCALAR_ZERO).

(* ---- Copies, questions and choices ---- *)

Definition scalar_copy_spec : ident * funspec :=
  DECLARE _p521_scalar_copy
  WITH layout : unary_placement, copy : val, scalar : val, copy_share : share, value : Z
  PRE [ tptr scalar_type, tptr scalar_type ]
    PROP (writable_share copy_share; placed_alone layout copy scalar)
    PARAMS (copy; scalar)
    SEP (value_before scalar_type layout copy_share copy scalar (scalar_words value))
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (scalar_at copy_share value copy; kept_value scalar_type layout scalar (scalar_words value)).

Definition scalar_to_bytes_spec : ident * funspec :=
  DECLARE _p521_scalar_to_bytes
  WITH bytes : val, scalar : val, bytes_share : share, scalar_share : share, value : Z
  PRE [ tptr tuchar, tptr scalar_type ]
    PROP (writable_share bytes_share; readable_share scalar_share; is_scalar value)
    PARAMS (bytes; scalar)
    SEP (data_at_ bytes_share (tarray tuchar 66) bytes; scalar_at scalar_share value scalar)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at bytes_share (tarray tuchar 66) (byte_values (bytes_of_number 66 value)) bytes;
         scalar_at scalar_share value scalar).

Definition scalar_zero_mask_spec : ident * funspec :=
  DECLARE _p521_scalar_zero_mask
  WITH scalar : val, sh : share, value : Z
  PRE [ tptr scalar_type ]
    PROP (readable_share sh; is_scalar value) PARAMS (scalar) SEP (scalar_at sh value scalar)
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (mask_of (value =? 0)))) SEP (scalar_at sh value scalar).

Definition scalar_is_zero_spec : ident * funspec :=
  DECLARE _p521_scalar_is_zero
  WITH scalar : val, sh : share, value : Z
  PRE [ tptr scalar_type ]
    PROP (readable_share sh; is_scalar value) PARAMS (scalar) SEP (scalar_at sh value scalar)
  POST [ tint ]
    PROP () RETURN (answer (value =? 0)) SEP (scalar_at sh value scalar).

Definition scalar_odd_mask_spec : ident * funspec :=
  DECLARE _p521_scalar_odd_mask
  WITH scalar : val, sh : share, value : Z
  PRE [ tptr scalar_type ]
    PROP (readable_share sh; is_scalar value) PARAMS (scalar) SEP (scalar_at sh value scalar)
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (mask_of (value mod 2 =? 1)))) SEP (scalar_at sh value scalar).

(* The result is apart from both scalars: the library never chooses in place. *)
Definition scalar_select_spec : ident * funspec :=
  DECLARE _p521_scalar_select
  WITH selected : val, if_yes : val, if_no : val, selected_share : share, yes_share : share, no_share : share,
       is_yes : bool, yes_value : Z, no_value : Z
  PRE [ tptr scalar_type, tulong, tptr scalar_type, tptr scalar_type ]
    PROP (writable_share selected_share; readable_share yes_share; readable_share no_share)
    PARAMS (selected; Vlong (Int64.repr (mask_of is_yes)); if_yes; if_no)
    SEP (data_at_ selected_share scalar_type selected; scalar_at yes_share yes_value if_yes;
         scalar_at no_share no_value if_no)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (scalar_at selected_share (if is_yes then yes_value else no_value) selected;
         scalar_at yes_share yes_value if_yes; scalar_at no_share no_value if_no).

(* ---- The sum, the opposite and the product ---- *)

Definition subtract_order_once_spec : ident * funspec :=
  DECLARE _p521_subtract_order_once
  WITH limbs : val, sh : share, value : Z, gv : globals
  PRE [ tptr tulong ]
    PROP (writable_share sh; 0 <= value < 2 * group_order)
    PARAMS (limbs) GLOBALS (gv)
    SEP (data_at sh (tarray tulong 9) (words (limbs_of_number 9 value)) limbs; order_limbs gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh (tarray tulong 9) (words (limbs_of_number 9 (value mod group_order))) limbs; order_limbs gv).

Definition scalar_add_spec : ident * funspec :=
  DECLARE _p521_scalar_add
  WITH layout : placement, sum : val, left : val, right : val, sum_share : share, left_value : Z, right_value : Z,
       gv : globals
  PRE [ tptr scalar_type, tptr scalar_type, tptr scalar_type ]
    PROP (writable_share sum_share; placed_values layout sum left right left_value right_value;
          is_scalar left_value; is_scalar right_value)
    PARAMS (sum; left; right) GLOBALS (gv)
    SEP (values_before scalar_type layout sum_share sum left right (scalar_words left_value) (scalar_words right_value);
         order_limbs gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (scalar_at sum_share ((left_value + right_value) mod group_order) sum;
         kept_values scalar_type layout left right (scalar_words left_value) (scalar_words right_value);
         order_limbs gv).

Definition scalar_negate_spec : ident * funspec :=
  DECLARE _p521_scalar_negate
  WITH layout : unary_placement, negated : val, scalar : val, negated_share : share, value : Z, gv : globals
  PRE [ tptr scalar_type, tptr scalar_type ]
    PROP (writable_share negated_share; placed_alone layout negated scalar; is_scalar value)
    PARAMS (negated; scalar) GLOBALS (gv)
    SEP (value_before scalar_type layout negated_share negated scalar (scalar_words value); order_limbs gv;
         scalar_zero gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (scalar_at negated_share (- value mod group_order) negated;
         kept_value scalar_type layout scalar (scalar_words value); order_limbs gv; scalar_zero gv).

(* ---- The reduction of a wide number ---- *)

Definition wide_columns_type : type := tarray uint128_type 18.
Definition columns_at (sh : share) (numbers : list Z) (columns : val) : mpred :=
  array_at sh uint128_type 18 (map uint128 numbers) columns.

(* Any eighteen columns of 127 bits: the limbs of the number that they stand for, on 1044 bits. *)
Definition carry_wide_columns_spec : ident * funspec :=
  DECLARE _p521_carry_wide_columns
  WITH limbs : val, columns : val, limbs_share : share, columns_share : share, numbers : list Z
  PRE [ tptr tulong, tptr uint128_type ]
    PROP (writable_share limbs_share; writable_share columns_share; Zlength numbers = 18;
          Forall (fun number => 0 <= number < 2 ^ 127) numbers)
    PARAMS (limbs; columns)
    SEP (data_at_ limbs_share (tarray tulong 18) limbs; columns_at columns_share numbers columns)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (wide_at limbs_share (limbs_value numbers) limbs; data_at_ columns_share wide_columns_type columns).

Definition bits_from_521_spec : ident * funspec :=
  DECLARE _p521_bits_from_521
  WITH high : val, wide : val, high_share : share, wide_share : share, value : Z
  PRE [ tptr tulong, tptr tulong ]
    PROP (writable_share high_share; readable_share wide_share; 0 <= value < wide_bound)
    PARAMS (high; wide)
    SEP (data_at_ high_share (tarray tulong 10) high; wide_at wide_share value wide)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at high_share (tarray tulong 10) (words (limbs_of_number 10 (value / 2 ^ 521))) high;
         wide_at wide_share value wide).

Definition fold_at_bit_521_spec : ident * funspec :=
  DECLARE _p521_fold_at_bit_521
  WITH wide : val, sh : share, value : Z, gv : globals
  PRE [ tptr tulong ]
    PROP (writable_share sh; 0 <= value < wide_bound)
    PARAMS (wide) GLOBALS (gv)
    SEP (wide_at sh value wide; complement_limbs gv)
  POST [ tvoid ]
    PROP () RETURN () SEP (wide_at sh (folded value) wide; complement_limbs gv).

Definition scalar_reduce_wide_spec : ident * funspec :=
  DECLARE _p521_scalar_reduce_wide
  WITH scalar : val, wide : val, scalar_share : share, wide_share : share, value : Z, gv : globals
  PRE [ tptr scalar_type, tptr tulong ]
    PROP (writable_share scalar_share; writable_share wide_share; 0 <= value < wide_bound)
    PARAMS (scalar; wide) GLOBALS (gv)
    SEP (data_at_ scalar_share scalar_type scalar; wide_at wide_share value wide; order_limbs gv; complement_limbs gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (scalar_at scalar_share (value mod group_order) scalar; data_at_ wide_share (tarray tulong 18) wide;
         order_limbs gv; complement_limbs gv).

Definition scalar_from_bytes_reduced_spec : ident * funspec :=
  DECLARE _p521_scalar_from_bytes_reduced
  WITH scalar : val, address : val, scalar_share : share, bytes_share : share, bytes : list Z, gv : globals
  PRE [ tptr scalar_type, tptr tuchar, tulong ]
    PROP (writable_share scalar_share; readable_share bytes_share; Zlength bytes <= 130; Forall fits_byte bytes)
    PARAMS (scalar; address; Vlong (Int64.repr (Zlength bytes))) GLOBALS (gv)
    SEP (data_at_ scalar_share scalar_type scalar;
         data_at bytes_share (tarray tuchar (Zlength bytes)) (byte_values bytes) address; order_limbs gv;
         complement_limbs gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (scalar_at scalar_share (big_endian_value bytes mod group_order) scalar;
         data_at bytes_share (tarray tuchar (Zlength bytes)) (byte_values bytes) address; order_limbs gv;
         complement_limbs gv).

(* ---- The product ---- *)

Definition scalar_mul_spec : ident * funspec :=
  DECLARE _p521_scalar_mul
  WITH layout : placement, product : val, left : val, right : val, product_share : share, left_value : Z,
       right_value : Z, gv : globals
  PRE [ tptr scalar_type, tptr scalar_type, tptr scalar_type ]
    PROP (writable_share product_share; placed_values layout product left right left_value right_value;
          is_scalar left_value; is_scalar right_value)
    PARAMS (product; left; right) GLOBALS (gv)
    SEP (values_before scalar_type layout product_share product left right (scalar_words left_value)
           (scalar_words right_value);
         order_limbs gv; complement_limbs gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (scalar_at product_share (left_value * right_value mod group_order) product;
         kept_values scalar_type layout left right (scalar_words left_value) (scalar_words right_value);
         order_limbs gv; complement_limbs gv).

(* ---- All of them, and the functions that must keep them, in the same order ---- *)

Definition arithmetic_specs : funspecs :=
  [scalar_copy_spec; scalar_to_bytes_spec; scalar_zero_mask_spec; scalar_is_zero_spec; scalar_odd_mask_spec;
   scalar_select_spec; subtract_order_once_spec; scalar_add_spec; scalar_negate_spec; carry_wide_columns_spec;
   bits_from_521_spec; fold_at_bit_521_spec; scalar_reduce_wide_spec; scalar_from_bytes_reduced_spec;
   scalar_mul_spec].

Definition arithmetic_functions : list (ident * Clight.fundef) :=
  [(_p521_scalar_copy, Ctypes.Internal f_p521_scalar_copy);
   (_p521_scalar_to_bytes, Ctypes.Internal f_p521_scalar_to_bytes);
   (_p521_scalar_zero_mask, Ctypes.Internal f_p521_scalar_zero_mask);
   (_p521_scalar_is_zero, Ctypes.Internal f_p521_scalar_is_zero);
   (_p521_scalar_odd_mask, Ctypes.Internal f_p521_scalar_odd_mask);
   (_p521_scalar_select, Ctypes.Internal f_p521_scalar_select);
   (_p521_subtract_order_once, Ctypes.Internal f_p521_subtract_order_once);
   (_p521_scalar_add, Ctypes.Internal f_p521_scalar_add);
   (_p521_scalar_negate, Ctypes.Internal f_p521_scalar_negate);
   (_p521_carry_wide_columns, Ctypes.Internal f_p521_carry_wide_columns);
   (_p521_bits_from_521, Ctypes.Internal f_p521_bits_from_521);
   (_p521_fold_at_bit_521, Ctypes.Internal f_p521_fold_at_bit_521);
   (_p521_scalar_reduce_wide, Ctypes.Internal f_p521_scalar_reduce_wide);
   (_p521_scalar_from_bytes_reduced, Ctypes.Internal f_p521_scalar_from_bytes_reduced);
   (_p521_scalar_mul, Ctypes.Internal f_p521_scalar_mul)].
