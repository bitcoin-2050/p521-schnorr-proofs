(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What each function of the C promises, and the list of all of them. Every function is proved with this one
   list: it can count on the promise of the functions it calls, and each of them is proved in its turn. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass ColumnCarry ProductValues Program Operands
  WordPlacement CanonicalValues SquareValues SpecificationShake SpongeBytes KeccakValues PointMemory PointSpecs
  EncodingSpecs ScalarSpecs ArrayParts ScalarArithmeticSpecs MultiplicationSpecs PublicKeySpecs VerifySpecs.
From P521SchnorrC Require Export MemoryValues.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.

(* ---- 128-bit numbers ---- *)

Definition uint128_set_spec : ident * funspec :=
  DECLARE _p521_uint128_set
  WITH address : val, sh : share, word : Z
  PRE [ tptr uint128_type, tulong ]
    PROP (writable_share sh; fits_word word)
    PARAMS (address; Vlong (Int64.repr word))
    SEP (data_at_ sh uint128_type address)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh uint128_type (uint128 word) address).

Definition uint128_add_word_spec : ident * funspec :=
  DECLARE _p521_uint128_add_word
  WITH address : val, sh : share, value : Z, word : Z
  PRE [ tptr uint128_type, tulong ]
    PROP (writable_share sh; 0 <= value; fits_word word)
    PARAMS (address; Vlong (Int64.repr word))
    SEP (data_at sh uint128_type (uint128 value) address)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh uint128_type (uint128 (value + word)) address).

Definition uint128_add_spec : ident * funspec :=
  DECLARE _p521_uint128_add
  WITH address : val, addend_address : val, sh : share, addend_share : share, value : Z, addend : Z
  PRE [ tptr uint128_type, tptr uint128_type ]
    PROP (writable_share sh; readable_share addend_share; 0 <= value; 0 <= addend < 2 ^ 128)
    PARAMS (address; addend_address)
    SEP (data_at sh uint128_type (uint128 value) address;
         data_at addend_share uint128_type (uint128 addend) addend_address)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh uint128_type (uint128 (value + addend)) address;
         data_at addend_share uint128_type (uint128 addend) addend_address).

Definition uint128_add_product_spec : ident * funspec :=
  DECLARE _p521_uint128_add_product
  WITH address : val, sh : share, value : Z, left : Z, right : Z
  PRE [ tptr uint128_type, tulong, tulong ]
    PROP (writable_share sh; 0 <= value; fits_word left; fits_word right)
    PARAMS (address; Vlong (Int64.repr left); Vlong (Int64.repr right))
    SEP (data_at sh uint128_type (uint128 value) address)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh uint128_type (uint128 (value + left * right)) address).

Definition uint128_shift_right_spec : ident * funspec :=
  DECLARE _p521_uint128_shift_right
  WITH address : val, sh : share, value : Z, shift_bits : Z
  PRE [ tptr uint128_type, tuint ]
    PROP (writable_share sh; 0 <= value < 2 ^ 128; 1 <= shift_bits <= 63)
    PARAMS (address; Vint (Int.repr shift_bits))
    SEP (data_at sh uint128_type (uint128 value) address)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh uint128_type (uint128 (value / 2 ^ shift_bits)) address).

Definition uint128_low_word_spec : ident * funspec :=
  DECLARE _p521_uint128_low_word
  WITH address : val, sh : share, value : Z
  PRE [ tptr uint128_type ]
    PROP (readable_share sh)
    PARAMS (address)
    SEP (data_at sh uint128_type (uint128 value) address)
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr value))
    SEP (data_at sh uint128_type (uint128 value) address).

(* ---- The carry of the columns of a product ---- *)

(* The mask is the one of these low bits: the limb is the rest, and the carry the quotient. *)
Definition take_limb_spec : ident * funspec :=
  DECLARE _p521_take_limb
  WITH carry : val, sh : share, value : Z, limb_bits : Z
  PRE [ tptr uint128_type, tuint, tulong ]
    PROP (writable_share sh; 0 <= value < 2 ^ 128; 1 <= limb_bits <= 63)
    PARAMS (carry; Vint (Int.repr limb_bits); Vlong (Int64.repr (2 ^ limb_bits - 1)))
    SEP (data_at sh uint128_type (uint128 value) carry)
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (value mod 2 ^ limb_bits)))
    SEP (data_at sh uint128_type (uint128 (value / 2 ^ limb_bits)) carry).

Definition copy_words_spec : ident * funspec :=
  DECLARE _p521_copy_words
  WITH layout : unary_placement, destination : val, source : val, destination_share : share,
       numbers : list Z, count : Z
  PRE [ tptr tulong, tptr tulong, tulong ]
    PROP (writable_share destination_share; placed_alone layout destination source;
          Zlength numbers = count; 0 <= count <= Int.max_signed)
    PARAMS (destination; source; Vlong (Int64.repr count))
    SEP (value_before (tarray tulong count) layout destination_share destination source (words numbers))
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at destination_share (tarray tulong count) (words numbers) destination;
         kept_value (tarray tulong count) layout source (words numbers)).

(* ---- The field ---- *)

Definition store_sums_spec : ident * funspec :=
  DECLARE _p521_field_store_sums
  WITH element : val, sums : val, element_share : share, sums_share : share, numbers : list Z
  PRE [ tptr field_element_type, tptr tulong ]
    PROP (writable_share element_share; readable_share sums_share; nine_words numbers)
    PARAMS (element; sums)
    SEP (data_at_ element_share field_element_type element;
         data_at sums_share (tarray tulong 9) (words numbers) sums)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at element_share field_element_type (words (carried_limbs numbers)) element;
         data_at sums_share (tarray tulong 9) (words numbers) sums).

(* The placement says which elements are the same one: these two promises hold for the five of them. *)
Definition field_add_spec : ident * funspec :=
  DECLARE _p521_field_add
  WITH layout : placement, sum : val, left : val, right : val, sum_share : share,
       left_limbs : list Z, right_limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type, tptr field_element_type ]
    PROP (writable_share sum_share; placed layout sum left right left_limbs right_limbs;
          is_tight left_limbs; is_tight right_limbs)
    PARAMS (sum; left; right)
    SEP (memory_before layout sum_share sum left right left_limbs right_limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_sum left_limbs right_limbs result_limbs)
    RETURN ()
    SEP (data_at sum_share field_element_type (words result_limbs) sum;
         kept_operands layout left right left_limbs right_limbs).

Definition field_mul_spec : ident * funspec :=
  DECLARE _p521_field_mul
  WITH layout : placement, product : val, left : val, right : val, product_share : share,
       left_limbs : list Z, right_limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type, tptr field_element_type ]
    PROP (writable_share product_share; placed layout product left right left_limbs right_limbs;
          is_tight left_limbs; is_tight right_limbs)
    PARAMS (product; left; right)
    SEP (memory_before layout product_share product left right left_limbs right_limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_product left_limbs right_limbs result_limbs)
    RETURN ()
    SEP (data_at product_share field_element_type (words result_limbs) product;
         kept_operands layout left right left_limbs right_limbs).

(* ---- The two functions whose promise is assumed. Both go through `volatile`, which VST does not read:
   the first one keeps the optimiser from guessing a mask, the second one keeps it from removing a wipe.
   ASSUMPTIONS.md says what each promise covers. ---- *)

Definition hide_from_optimiser_spec : ident * funspec :=
  DECLARE _p521_hide_from_optimiser
  WITH value : Z
  PRE [ tulong ]
    PROP (fits_word value) PARAMS (Vlong (Int64.repr value)) SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr value)) SEP ().

Definition wipe_spec : ident * funspec :=
  DECLARE _p521_wipe
  WITH address : val, sh : share, length_bytes : Z
  PRE [ tptr tvoid, tulong ]
    PROP (writable_share sh; 0 <= length_bytes <= Ptrofs.max_unsigned)
    PARAMS (address; Vlong (Int64.repr length_bytes))
    SEP (memory_block sh length_bytes address)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh (tarray tuchar length_bytes) (Zrepeat (Vint Int.zero) length_bytes) address).

(* ---- Masks ---- *)

Definition mask_from_bit_spec : ident * funspec :=
  DECLARE _p521_mask_from_bit
  WITH bit : Z
  PRE [ tulong ]
    PROP (bit = 0 \/ bit = 1) PARAMS (Vlong (Int64.repr bit)) SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (mask_of (bit =? 1)))) SEP ().

Definition mask_if_zero_spec : ident * funspec :=
  DECLARE _p521_mask_if_zero
  WITH value : Z
  PRE [ tulong ]
    PROP (fits_word value) PARAMS (Vlong (Int64.repr value)) SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (mask_of (value =? 0)))) SEP ().

Definition mask_is_yes_spec : ident * funspec :=
  DECLARE _p521_mask_is_yes
  WITH is_yes : bool
  PRE [ tulong ]
    PROP () PARAMS (Vlong (Int64.repr (mask_of is_yes))) SEP ()
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr (if is_yes then 1 else 0))) SEP ().

Definition select_word_spec : ident * funspec :=
  DECLARE _p521_select_word
  WITH is_yes : bool, if_yes : Z, if_no : Z
  PRE [ tulong, tulong, tulong ]
    PROP (fits_word if_yes; fits_word if_no)
    PARAMS (Vlong (Int64.repr (mask_of is_yes)); Vlong (Int64.repr if_yes); Vlong (Int64.repr if_no))
    SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (if is_yes then if_yes else if_no))) SEP ().

Definition select_words_spec : ident * funspec :=
  DECLARE _p521_select_words
  WITH layout : word_placement, selected : val, if_yes : val, if_no : val, selected_share : share,
       is_yes : bool, yes_words : list Z, no_words : list Z, count : Z
  PRE [ tptr tulong, tulong, tptr tulong, tptr tulong, tulong ]
    PROP (writable_share selected_share; words_placed layout selected if_yes if_no;
          Zlength yes_words = count; Zlength no_words = count; 0 <= count <= Int.max_signed;
          Forall fits_word yes_words; Forall fits_word no_words)
    PARAMS (selected; Vlong (Int64.repr (mask_of is_yes)); if_yes; if_no; Vlong (Int64.repr count))
    SEP (words_before layout selected_share selected if_yes if_no yes_words no_words count)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at selected_share (tarray tulong count) (words (if is_yes then yes_words else no_words)) selected;
         kept_words layout if_yes if_no yes_words no_words count).

(* ---- Words ---- *)

Definition zero_words_spec : ident * funspec :=
  DECLARE _p521_zero_words
  WITH address : val, sh : share, count : Z
  PRE [ tptr tulong, tulong ]
    PROP (writable_share sh; 0 <= count <= Int.max_signed)
    PARAMS (address; Vlong (Int64.repr count))
    SEP (data_at_ sh (tarray tulong count) address)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh (tarray tulong count) (words (Zrepeat 0 count)) address).

Definition limbs_from_bytes_spec : ident * funspec :=
  DECLARE _p521_limbs_from_bytes
  WITH limbs : val, bytes : val, limbs_share : share, bytes_share : share, count : Z, numbers : list Z
  PRE [ tptr tulong, tulong, tptr tuchar, tulong ]
    PROP (writable_share limbs_share; readable_share bytes_share; 0 <= count <= 64;
          Zlength numbers <= 1024; Forall fits_byte numbers)
    PARAMS (limbs; Vlong (Int64.repr count); bytes; Vlong (Int64.repr (Zlength numbers)))
    SEP (data_at_ limbs_share (tarray tulong count) limbs;
         data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at limbs_share (tarray tulong count) (words (limbs_of_number count (big_endian_value numbers)))
           limbs;
         data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes).

Definition bytes_from_limbs_spec : ident * funspec :=
  DECLARE _p521_bytes_from_limbs
  WITH bytes : val, limbs : val, bytes_share : share, limbs_share : share, numbers : list Z
  PRE [ tptr tuchar, tptr tulong ]
    PROP (writable_share bytes_share; readable_share limbs_share; Zlength numbers = 9;
          Forall (fun limb => 0 <= limb < 2 ^ limb_bits) numbers)
    PARAMS (bytes; limbs)
    SEP (data_at_ bytes_share (tarray tuchar 66) bytes;
         data_at limbs_share (tarray tulong 9) (words numbers) limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at bytes_share (tarray tuchar 66) (byte_values (bytes_of_number 66 (limbs_value numbers))) bytes;
         data_at limbs_share (tarray tulong 9) (words numbers) limbs).

(* ---- The rest of the field ---- *)

Definition field_copy_spec : ident * funspec :=
  DECLARE _p521_field_copy
  WITH layout : unary_placement, copy : val, element : val, copy_share : share, limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share copy_share; placed_alone layout copy element; nine_words limbs)
    PARAMS (copy; element)
    SEP (memory_before_alone layout copy_share copy element limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at copy_share field_element_type (words limbs) copy; kept_operand layout element limbs).

Definition field_sub_spec : ident * funspec :=
  DECLARE _p521_field_sub
  WITH layout : placement, difference : val, left : val, right : val, difference_share : share,
       left_limbs : list Z, right_limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type, tptr field_element_type ]
    PROP (writable_share difference_share; placed layout difference left right left_limbs right_limbs;
          is_tight left_limbs; is_tight right_limbs)
    PARAMS (difference; left; right)
    SEP (memory_before layout difference_share difference left right left_limbs right_limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_difference left_limbs right_limbs result_limbs)
    RETURN ()
    SEP (data_at difference_share field_element_type (words result_limbs) difference;
         kept_operands layout left right left_limbs right_limbs).

Definition field_negate_spec : ident * funspec :=
  DECLARE _p521_field_negate
  WITH layout : unary_placement, negated : val, element : val, negated_share : share, limbs : list Z,
       gv : globals
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share negated_share; placed_alone layout negated element; is_tight limbs)
    PARAMS (negated; element) GLOBALS (gv)
    SEP (memory_before_alone layout negated_share negated element limbs;
         field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_difference zero_limbs limbs result_limbs)
    RETURN ()
    SEP (data_at negated_share field_element_type (words result_limbs) negated;
         kept_operand layout element limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition field_double_spec : ident * funspec :=
  DECLARE _p521_field_double
  WITH layout : unary_placement, doubled : val, element : val, doubled_share : share, limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share doubled_share; placed_alone layout doubled element; is_tight limbs)
    PARAMS (doubled; element)
    SEP (memory_before_alone layout doubled_share doubled element limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_multiple 2 limbs result_limbs)
    RETURN ()
    SEP (data_at doubled_share field_element_type (words result_limbs) doubled;
         kept_operand layout element limbs).

Definition field_mul_small_spec : ident * funspec :=
  DECLARE _p521_field_mul_small
  WITH layout : unary_placement, product : val, element : val, product_share : share, limbs : list Z,
       factor : Z
  PRE [ tptr field_element_type, tptr field_element_type, tulong ]
    PROP (writable_share product_share; placed_alone layout product element; is_tight limbs;
          0 <= factor <= 16)
    PARAMS (product; element; Vlong (Int64.repr factor))
    SEP (memory_before_alone layout product_share product element limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_multiple factor limbs result_limbs)
    RETURN ()
    SEP (data_at product_share field_element_type (words result_limbs) product;
         kept_operand layout element limbs).

(* The square has two names: the body, copied where the squares follow each other, and the function that calls it. *)
Definition field_square_inlined_spec : ident * funspec :=
  DECLARE _p521_field_square_inlined
  WITH layout : unary_placement, square : val, element : val, square_share : share, limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share square_share; placed_alone layout square element; is_tight limbs)
    PARAMS (square; element)
    SEP (memory_before_alone layout square_share square element limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_power 2 limbs result_limbs)
    RETURN ()
    SEP (data_at square_share field_element_type (words result_limbs) square;
         kept_operand layout element limbs).

Definition field_square_spec : ident * funspec :=
  DECLARE _p521_field_square
  WITH layout : unary_placement, square : val, element : val, square_share : share, limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share square_share; placed_alone layout square element; is_tight limbs)
    PARAMS (square; element)
    SEP (memory_before_alone layout square_share square element limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_power 2 limbs result_limbs)
    RETURN ()
    SEP (data_at square_share field_element_type (words result_limbs) square;
         kept_operand layout element limbs).

Definition field_square_repeatedly_spec : ident * funspec :=
  DECLARE _p521_field_square_repeatedly
  WITH result : val, element : val, result_share : share, element_share : share, limbs : list Z,
       count : Z
  PRE [ tptr field_element_type, tptr field_element_type, tuint ]
    PROP (writable_share result_share; readable_share element_share; is_tight limbs;
          0 <= count <= Int.max_unsigned)
    PARAMS (result; element; Vint (Int.repr count))
    SEP (data_at_ result_share field_element_type result;
         data_at element_share field_element_type (words limbs) element)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_power (2 ^ count) limbs result_limbs)
    RETURN ()
    SEP (data_at result_share field_element_type (words result_limbs) result;
         data_at element_share field_element_type (words limbs) element).

Definition inversion_powers_type : type := Tstruct _p521_inversion_powers noattr.

Definition double_run_spec : ident * funspec :=
  DECLARE _p521_double_run
  WITH powers : val, sh : share, run_limbs : list Z, length : Z
  PRE [ tptr inversion_powers_type, tuint ]
    PROP (writable_share sh; is_tight run_limbs; 0 <= length <= Int.max_unsigned)
    PARAMS (powers; Vint (Int.repr length))
    SEP (field_at sh inversion_powers_type (DOT _long_run) (words run_limbs) powers;
         field_at_ sh inversion_powers_type (DOT _shifted_run) powers)
  POST [ tvoid ]
    EX new_run : list Z, EX shifted : list Z,
    PROP (is_tight new_run;
          is_congruent field_prime (limbs_value new_run) (limbs_value run_limbs ^ (2 ^ length) * limbs_value run_limbs))
    RETURN ()
    SEP (field_at sh inversion_powers_type (DOT _long_run) (words new_run) powers;
         field_at sh inversion_powers_type (DOT _shifted_run) (words shifted) powers).

Definition ripple_carry_spec : ident * funspec :=
  DECLARE _p521_field_ripple_carry
  WITH limbs : val, sh : share, numbers : list Z
  PRE [ tptr tulong ]
    PROP (writable_share sh; Zlength numbers = 9; Forall (fun limb => 0 <= limb < 2 ^ 59) numbers)
    PARAMS (limbs)
    SEP (data_at sh (tarray tulong 9) (words numbers) limbs)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh (tarray tulong 9) (words (rippled_limbs numbers)) limbs).

Definition turn_prime_into_zero_spec : ident * funspec :=
  DECLARE _p521_field_turn_prime_into_zero
  WITH limbs : val, sh : share, numbers : list Z
  PRE [ tptr tulong ]
    PROP (writable_share sh; Zlength numbers = 9; Forall (fun limb => 0 <= limb < 2 ^ limb_bits) numbers;
          Znth 8 numbers < 2 ^ top_limb_bits)
    PARAMS (limbs)
    SEP (data_at sh (tarray tulong 9) (words numbers) limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh (tarray tulong 9)
           (words (if limbs_value numbers =? field_prime then zero_limbs else numbers)) limbs).

Definition canonical_limbs_spec : ident * funspec :=
  DECLARE _p521_field_canonical_limbs
  WITH canonical : val, element : val, canonical_share : share, element_share : share, limbs : list Z
  PRE [ tptr tulong, tptr field_element_type ]
    PROP (writable_share canonical_share; readable_share element_share; is_tight limbs)
    PARAMS (canonical; element)
    SEP (data_at_ canonical_share (tarray tulong 9) canonical;
         data_at element_share field_element_type (words limbs) element)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_canonical_form limbs result_limbs)
    RETURN ()
    SEP (data_at canonical_share (tarray tulong 9) (words result_limbs) canonical;
         data_at element_share field_element_type (words limbs) element).

Definition field_is_zero_spec : ident * funspec :=
  DECLARE _p521_field_is_zero
  WITH element : val, sh : share, limbs : list Z
  PRE [ tptr field_element_type ]
    PROP (readable_share sh; is_tight limbs)
    PARAMS (element)
    SEP (data_at sh field_element_type (words limbs) element)
  POST [ tint ]
    PROP () RETURN (answer (limbs_value limbs mod field_prime =? 0))
    SEP (data_at sh field_element_type (words limbs) element).

Definition field_is_odd_spec : ident * funspec :=
  DECLARE _p521_field_is_odd
  WITH element : val, sh : share, limbs : list Z
  PRE [ tptr field_element_type ]
    PROP (readable_share sh; is_tight limbs)
    PARAMS (element)
    SEP (data_at sh field_element_type (words limbs) element)
  POST [ tint ]
    PROP () RETURN (answer (limbs_value limbs mod field_prime mod 2 =? 1))
    SEP (data_at sh field_element_type (words limbs) element).

Definition field_equals_spec : ident * funspec :=
  DECLARE _p521_field_equals
  WITH left : val, right : val, left_share : share, right_share : share, left_limbs : list Z,
       right_limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (readable_share left_share; readable_share right_share; is_tight left_limbs; is_tight right_limbs)
    PARAMS (left; right)
    SEP (data_at left_share field_element_type (words left_limbs) left;
         data_at right_share field_element_type (words right_limbs) right)
  POST [ tint ]
    PROP ()
    RETURN (answer (limbs_value left_limbs mod field_prime =? limbs_value right_limbs mod field_prime))
    SEP (data_at left_share field_element_type (words left_limbs) left;
         data_at right_share field_element_type (words right_limbs) right).

Definition field_select_spec : ident * funspec :=
  DECLARE _p521_field_select
  WITH layout : placement, selected : val, if_yes : val, if_no : val, selected_share : share,
       is_yes : bool, yes_limbs : list Z, no_limbs : list Z
  PRE [ tptr field_element_type, tulong, tptr field_element_type, tptr field_element_type ]
    PROP (writable_share selected_share; placed layout selected if_yes if_no yes_limbs no_limbs;
          nine_words yes_limbs; nine_words no_limbs)
    PARAMS (selected; Vlong (Int64.repr (mask_of is_yes)); if_yes; if_no)
    SEP (memory_before layout selected_share selected if_yes if_no yes_limbs no_limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at selected_share field_element_type (words (if is_yes then yes_limbs else no_limbs)) selected;
         kept_operands layout if_yes if_no yes_limbs no_limbs).

Definition field_negate_if_spec : ident * funspec :=
  DECLARE _p521_field_negate_if
  WITH layout : unary_placement, result : val, element : val, result_share : share, limbs : list Z,
       is_yes : bool
  PRE [ tptr field_element_type, tptr field_element_type, tulong ]
    PROP (writable_share result_share; placed_alone layout result element; is_tight limbs)
    PARAMS (result; element; Vlong (Int64.repr (mask_of is_yes)))
    SEP (memory_before_alone layout result_share result element limbs)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (if is_yes then is_field_difference zero_limbs limbs result_limbs
          else is_tight result_limbs /\ is_congruent field_prime (limbs_value result_limbs) (limbs_value limbs))
    RETURN ()
    SEP (data_at result_share field_element_type (words result_limbs) result;
         kept_operand layout element limbs).

Definition field_sqrt_spec : ident * funspec :=
  DECLARE _p521_field_sqrt
  WITH root : val, element : val, root_share : share, element_share : share, limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share root_share; readable_share element_share; is_tight limbs)
    PARAMS (root; element)
    SEP (data_at_ root_share field_element_type root;
         data_at element_share field_element_type (words limbs) element)
  POST [ tint ]
    EX found : bool, EX root_limbs : list Z,
    PROP (if found then is_field_power square_root_exponent limbs root_limbs /\
                        is_congruent field_prime (limbs_value root_limbs ^ 2) (limbs_value limbs)
          else ~ is_congruent field_prime ((limbs_value limbs ^ square_root_exponent) ^ 2) (limbs_value limbs))
    RETURN (answer found)
    SEP (if found then data_at root_share field_element_type (words root_limbs) root
         else data_at_ root_share field_element_type root;
         data_at element_share field_element_type (words limbs) element).

Definition field_invert_spec : ident * funspec :=
  DECLARE _p521_field_invert
  WITH inverse : val, element : val, inverse_share : share, element_share : share, limbs : list Z
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share inverse_share; readable_share element_share; is_tight limbs)
    PARAMS (inverse; element)
    SEP (data_at_ inverse_share field_element_type inverse;
         data_at element_share field_element_type (words limbs) element)
  POST [ tvoid ]
    EX result_limbs : list Z,
    PROP (is_field_power inverse_exponent limbs result_limbs)
    RETURN ()
    SEP (data_at inverse_share field_element_type (words result_limbs) inverse;
         data_at element_share field_element_type (words limbs) element).

Definition field_to_bytes_spec : ident * funspec :=
  DECLARE _p521_field_to_bytes
  WITH bytes : val, element : val, bytes_share : share, element_share : share, limbs : list Z
  PRE [ tptr tuchar, tptr field_element_type ]
    PROP (writable_share bytes_share; readable_share element_share; is_tight limbs)
    PARAMS (bytes; element)
    SEP (data_at_ bytes_share (tarray tuchar 66) bytes;
         data_at element_share field_element_type (words limbs) element)
  POST [ tvoid ]
    EX numbers : list Z,
    PROP (Zlength numbers = 66; Forall fits_byte numbers;
          big_endian_value numbers = limbs_value limbs mod field_prime)
    RETURN ()
    SEP (data_at bytes_share (tarray tuchar 66) (byte_values numbers) bytes;
         data_at element_share field_element_type (words limbs) element).

Definition is_below_prime_spec : ident * funspec :=
  DECLARE _p521_is_below_prime
  WITH bytes : val, sh : share, numbers : list Z
  PRE [ tptr tuchar ]
    PROP (readable_share sh; Zlength numbers = 66; Forall fits_byte numbers)
    PARAMS (bytes)
    SEP (data_at sh (tarray tuchar 66) (byte_values numbers) bytes)
  POST [ tint ]
    PROP () RETURN (answer (big_endian_value numbers <? field_prime))
    SEP (data_at sh (tarray tuchar 66) (byte_values numbers) bytes).

Definition field_from_bytes_spec : ident * funspec :=
  DECLARE _p521_field_from_bytes
  WITH element : val, bytes : val, element_share : share, bytes_share : share, numbers : list Z
  PRE [ tptr field_element_type, tptr tuchar ]
    PROP (writable_share element_share; readable_share bytes_share; Zlength numbers = 66;
          Forall fits_byte numbers)
    PARAMS (element; bytes)
    SEP (data_at_ element_share field_element_type element;
         data_at bytes_share (tarray tuchar 66) (byte_values numbers) bytes)
  POST [ tint ]
    EX limbs : list Z,
    PROP (big_endian_value numbers < field_prime -> is_tight limbs /\ limbs_value limbs = big_endian_value numbers)
    RETURN (answer (big_endian_value numbers <? field_prime))
    SEP (if big_endian_value numbers <? field_prime
         then data_at element_share field_element_type (words limbs) element
         else data_at_ element_share field_element_type element;
         data_at bytes_share (tarray tuchar 66) (byte_values numbers) bytes).

(* ---- Keccak-f[1600] ---- *)

Definition rotate_left_spec : ident * funspec :=
  DECLARE _p521_rotate_left
  WITH lane : Z, rotation : Z
  PRE [ tulong, tuint ]
    PROP (fits_lane lane; 0 <= rotation < 64)
    PARAMS (Vlong (Int64.repr lane); Vint (Int.repr rotation)) SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (rotate_left lane (Z.to_nat rotation)))) SEP ().

Definition keccak_theta_spec : ident * funspec :=
  DECLARE _p521_keccak_theta
  WITH state : val, parities : val, state_share : share, parities_share : share, lanes : list Z
  PRE [ tptr tulong, tptr tulong ]
    PROP (writable_share state_share; writable_share parities_share; lanes_fit lanes)
    PARAMS (state; parities)
    SEP (data_at state_share (tarray tulong 25) (words lanes) state;
         data_at_ parities_share (tarray tulong 5) parities)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at state_share (tarray tulong 25) (words (theta lanes)) state;
         data_at_ parities_share (tarray tulong 5) parities).

Definition keccak_rho_pi_spec : ident * funspec :=
  DECLARE _p521_keccak_rho_pi
  WITH moved : val, state : val, moved_share : share, state_share : share, lanes : list Z, gv : globals
  PRE [ tptr tulong, tptr tulong ]
    PROP (writable_share moved_share; readable_share state_share; lanes_fit lanes)
    PARAMS (moved; state) GLOBALS (gv)
    SEP (data_at_ moved_share (tarray tulong 25) moved;
         data_at state_share (tarray tulong 25) (words lanes) state; rho_offsets_at gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at moved_share (tarray tulong 25) (words (pi (rho lanes))) moved;
         data_at state_share (tarray tulong 25) (words lanes) state; rho_offsets_at gv).

Definition keccak_chi_spec : ident * funspec :=
  DECLARE _p521_keccak_chi
  WITH state : val, moved : val, state_share : share, moved_share : share, lanes : list Z
  PRE [ tptr tulong, tptr tulong ]
    PROP (writable_share state_share; readable_share moved_share; lanes_fit lanes)
    PARAMS (state; moved)
    SEP (data_at_ state_share (tarray tulong 25) state; data_at moved_share (tarray tulong 25) (words lanes) moved)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at state_share (tarray tulong 25) (words (chi lanes)) state;
         data_at moved_share (tarray tulong 25) (words lanes) moved).

Definition keccak_permute_spec : ident * funspec :=
  DECLARE _p521_keccak_permute
  WITH state : val, sh : share, lanes : list Z, gv : globals
  PRE [ tptr tulong ]
    PROP (writable_share sh; lanes_fit lanes)
    PARAMS (state) GLOBALS (gv)
    SEP (data_at sh (tarray tulong 25) (words lanes) state; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh (tarray tulong 25) (words (keccak_f lanes)) state; keccak_tables gv).

(* ---- The sponge of SHAKE256 ---- *)

Definition shake256_type : type := Tstruct _p521_shake256 noattr.

(* A sponge that has absorbed `message`: its state, and the place of the next byte in the block. *)
Definition sponge_of (message : list Z) : reptype shake256_type :=
  (words (absorbed_state message), Vlong (Int64.repr (Z.of_nat (length message mod shake_rate_bytes)))).

Definition keccak_xor_byte_spec : ident * funspec :=
  DECLARE _p521_keccak_xor_byte
  WITH state : val, sh : share, lanes : list Z, position : Z, byte : Z
  PRE [ tptr tulong, tulong, tuchar ]
    PROP (writable_share sh; lanes_fit lanes; 0 <= position < Z.of_nat shake_rate_bytes; fits_byte byte)
    PARAMS (state; Vlong (Int64.repr position); Vint (Int.repr byte))
    SEP (data_at sh (tarray tulong 25) (words lanes) state)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh (tarray tulong 25) (words (xor_byte lanes (Z.to_nat position) byte)) state).

Definition keccak_byte_spec : ident * funspec :=
  DECLARE _p521_keccak_byte
  WITH state : val, sh : share, lanes : list Z, position : Z
  PRE [ tptr tulong, tulong ]
    PROP (readable_share sh; lanes_fit lanes; 0 <= position < Z.of_nat shake_rate_bytes)
    PARAMS (state; Vlong (Int64.repr position))
    SEP (data_at sh (tarray tulong 25) (words lanes) state)
  POST [ tuchar ]
    PROP () RETURN (Vint (Int.repr (state_byte lanes (Z.to_nat position))))
    SEP (data_at sh (tarray tulong 25) (words lanes) state).

Definition shake256_init_spec : ident * funspec :=
  DECLARE _p521_shake256_init
  WITH sponge : val, sh : share
  PRE [ tptr shake256_type ]
    PROP (writable_share sh) PARAMS (sponge) SEP (data_at_ sh shake256_type sponge)
  POST [ tvoid ]
    PROP () RETURN () SEP (data_at sh shake256_type (sponge_of []) sponge).

Definition shake256_absorb_spec : ident * funspec :=
  DECLARE _p521_shake256_absorb
  WITH sponge : val, sh : share, message : list Z, bytes_address : val, bytes_share : share, bytes : list Z,
       gv : globals
  PRE [ tptr shake256_type, tptr tuchar, tulong ]
    PROP (writable_share sh; readable_share bytes_share; Forall fits_byte bytes;
          Zlength bytes <= Int64.max_unsigned)
    PARAMS (sponge; bytes_address; Vlong (Int64.repr (Zlength bytes))) GLOBALS (gv)
    SEP (data_at sh shake256_type (sponge_of message) sponge; bytes_at bytes_share bytes bytes_address;
         keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh shake256_type (sponge_of (message ++ bytes)) sponge; bytes_at bytes_share bytes bytes_address;
         keccak_tables gv).

Definition shake256_squeeze_spec : ident * funspec :=
  DECLARE _p521_shake256_squeeze
  WITH sponge : val, sh : share, message : list Z, output : val, output_share : share, output_length : Z,
       gv : globals
  PRE [ tptr shake256_type, tptr tuchar, tulong ]
    PROP (writable_share sh; writable_share output_share; 0 <= output_length <= Int64.max_unsigned)
    PARAMS (sponge; output; Vlong (Int64.repr output_length)) GLOBALS (gv)
    SEP (data_at sh shake256_type (sponge_of message) sponge;
         data_at_ output_share (tarray tuchar output_length) output; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at_ sh shake256_type sponge;
         data_at output_share (tarray tuchar output_length)
           (byte_values (shake256 message (Z.to_nat output_length))) output;
         keccak_tables gv).

(* ---- The hashes of the draft ---- *)

Definition absorb_length_spec : ident * funspec :=
  DECLARE _p521_absorb_length
  WITH sponge : val, sh : share, message : list Z, value : Z, gv : globals
  PRE [ tptr shake256_type, tulong ]
    PROP (writable_share sh; 0 <= value <= Int64.max_unsigned)
    PARAMS (sponge; Vlong (Int64.repr value)) GLOBALS (gv)
    SEP (data_at sh shake256_type (sponge_of message) sponge; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh shake256_type (sponge_of (message ++ u64_bytes value)) sponge; keccak_tables gv).

Definition absorb_field_spec : ident * funspec :=
  DECLARE _p521_absorb_field
  WITH sponge : val, sh : share, message : list Z, span : val, span_share : share, field : hashed_field,
       gv : globals
  PRE [ tptr shake256_type, tptr byte_span_type ]
    PROP (writable_share sh; readable_share span_share; hashed_field_fits field)
    PARAMS (sponge; span) GLOBALS (gv)
    SEP (data_at sh shake256_type (sponge_of message) sponge;
         data_at span_share byte_span_type (hashed_span field) span; hashed_bytes_at field; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh shake256_type (sponge_of (message ++ framed_field (hashed_bytes field))) sponge;
         data_at span_share byte_span_type (hashed_span field) span; hashed_bytes_at field; keccak_tables gv).

(* The bytes of every field, each where it is. *)
Definition hashed_fields_at (fields : list hashed_field) : mpred := fold_right sepcon emp (map hashed_bytes_at fields).

(* The bytes that a hash of the draft absorbs after its tag and its length: every field after its length. *)
Definition framed_fields (fields : list hashed_field) : list Z :=
  concat (map (fun field => framed_field (hashed_bytes field)) fields).

Definition start_hash_spec : ident * funspec :=
  DECLARE _p521_start_hash
  WITH sponge : val, sh : share, profile_span : val, profile_span_share : share, profile : hashed_field,
       tag_span : val, tag_span_share : share, tag : hashed_field, output_length : Z, gv : globals
  PRE [ tptr shake256_type, tptr byte_span_type, tptr byte_span_type, tulong ]
    PROP (writable_share sh; readable_share profile_span_share; readable_share tag_span_share;
          hashed_field_fits profile; hashed_field_fits tag; 0 <= output_length <= Int64.max_unsigned)
    PARAMS (sponge; profile_span; tag_span; Vlong (Int64.repr output_length)) GLOBALS (gv)
    SEP (data_at_ sh shake256_type sponge;
         data_at profile_span_share byte_span_type (hashed_span profile) profile_span; hashed_bytes_at profile;
         data_at tag_span_share byte_span_type (hashed_span tag) tag_span; hashed_bytes_at tag;
         draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh shake256_type (sponge_of (framed_field (hashed_bytes profile) ++ framed_field hash_name ++
           framed_field (hashed_bytes tag) ++ u64_bytes output_length)) sponge;
         data_at profile_span_share byte_span_type (hashed_span profile) profile_span; hashed_bytes_at profile;
         data_at tag_span_share byte_span_type (hashed_span tag) tag_span; hashed_bytes_at tag;
         draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name; keccak_tables gv).

Definition hash_fields_of_profile_spec : ident * funspec :=
  DECLARE _p521_hash_fields_of_profile
  WITH profile_span : val, profile_span_share : share, profile : hashed_field,
       tag_span : val, tag_span_share : share, tag : hashed_field,
       inputs : val, inputs_share : share, fields : list hashed_field,
       output : val, output_share : share, output_length : Z, gv : globals
  PRE [ tptr byte_span_type, tptr byte_span_type, tptr byte_span_type, tulong, tptr tuchar, tulong ]
    PROP (readable_share profile_span_share; readable_share tag_span_share; hashed_field_fits profile;
          hashed_field_fits tag; readable_share inputs_share; Forall hashed_field_fits fields;
          Zlength fields <= Int64.max_unsigned; writable_share output_share; 0 <= output_length <= Int64.max_unsigned)
    PARAMS (profile_span; tag_span; inputs; Vlong (Int64.repr (Zlength fields)); output;
            Vlong (Int64.repr output_length)) GLOBALS (gv)
    SEP (data_at profile_span_share byte_span_type (hashed_span profile) profile_span; hashed_bytes_at profile;
         data_at tag_span_share byte_span_type (hashed_span tag) tag_span; hashed_bytes_at tag;
         data_at inputs_share (tarray byte_span_type (Zlength fields))
           (@map hashed_field (reptype byte_span_type) hashed_span fields) inputs;
         hashed_fields_at fields;
         data_at_ output_share (tarray tuchar output_length) output;
         draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at profile_span_share byte_span_type (hashed_span profile) profile_span; hashed_bytes_at profile;
         data_at tag_span_share byte_span_type (hashed_span tag) tag_span; hashed_bytes_at tag;
         data_at inputs_share (tarray byte_span_type (Zlength fields))
           (@map hashed_field (reptype byte_span_type) hashed_span fields) inputs;
         hashed_fields_at fields;
         data_at output_share (tarray tuchar output_length)
           (byte_values (shake256 (framed_field (hashed_bytes profile) ++ framed_field hash_name ++
              framed_field (hashed_bytes tag) ++ u64_bytes output_length ++ framed_fields fields)
              (Z.to_nat output_length))) output;
         draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name; keccak_tables gv).

Definition hash_fields_spec : ident * funspec :=
  DECLARE _p521_hash_fields
  WITH tag_span : val, tag_span_share : share, tag : hashed_field,
       inputs : val, inputs_share : share, fields : list hashed_field,
       output : val, output_share : share, output_length : Z, gv : globals
  PRE [ tptr byte_span_type, tptr byte_span_type, tulong, tptr tuchar, tulong ]
    PROP (readable_share tag_span_share; hashed_field_fits tag; readable_share inputs_share;
          Forall hashed_field_fits fields; Zlength fields <= Int64.max_unsigned; writable_share output_share;
          0 <= output_length <= Int64.max_unsigned)
    PARAMS (tag_span; inputs; Vlong (Int64.repr (Zlength fields)); output; Vlong (Int64.repr output_length))
    GLOBALS (gv)
    SEP (data_at tag_span_share byte_span_type (hashed_span tag) tag_span; hashed_bytes_at tag;
         data_at inputs_share (tarray byte_span_type (Zlength fields))
           (@map hashed_field (reptype byte_span_type) hashed_span fields) inputs;
         hashed_fields_at fields;
         data_at_ output_share (tarray tuchar output_length) output;
         draft_text_at gv _P521_PROFILE_ID ___stringlit_1 profile_name;
         draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at tag_span_share byte_span_type (hashed_span tag) tag_span; hashed_bytes_at tag;
         data_at inputs_share (tarray byte_span_type (Zlength fields))
           (@map hashed_field (reptype byte_span_type) hashed_span fields) inputs;
         hashed_fields_at fields;
         data_at output_share (tarray tuchar output_length)
           (byte_values (draft_hash (Z.to_nat output_length) (hashed_bytes tag) (map hashed_bytes fields))) output;
         draft_text_at gv _P521_PROFILE_ID ___stringlit_1 profile_name;
         draft_text_at gv _P521_HASH_ID ___stringlit_2 hash_name; keccak_tables gv).

Definition challenge_spec : ident * funspec :=
  DECLARE _p521_challenge
  WITH challenge : val, challenge_share : share, nonce_point : val, nonce_share : share, nonce_bytes : list Z,
       public_key : val, key_share : share, key_bytes : list Z, message_span : val, message_span_share : share,
       message : hashed_field, gv : globals
  PRE [ tptr tuchar, tptr tuchar, tptr tuchar, tptr byte_span_type ]
    PROP (writable_share challenge_share; readable_share nonce_share; Zlength nonce_bytes = 66;
          Forall fits_byte nonce_bytes; readable_share key_share; Zlength key_bytes = 66; Forall fits_byte key_bytes;
          readable_share message_span_share; hashed_field_fits message)
    PARAMS (challenge; nonce_point; public_key; message_span) GLOBALS (gv)
    SEP (data_at_ challenge_share (tarray tuchar 32) challenge;
         data_at nonce_share (tarray tuchar 66) (byte_values nonce_bytes) nonce_point;
         data_at key_share (tarray tuchar 66) (byte_values key_bytes) public_key;
         data_at message_span_share byte_span_type (hashed_span message) message_span; hashed_bytes_at message;
         draft_texts gv; keccak_tables gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at challenge_share (tarray tuchar 32)
           (byte_values (challenge_bytes nonce_bytes key_bytes (hashed_bytes message))) challenge;
         data_at nonce_share (tarray tuchar 66) (byte_values nonce_bytes) nonce_point;
         data_at key_share (tarray tuchar 66) (byte_values key_bytes) public_key;
         data_at message_span_share byte_span_type (hashed_span message) message_span; hashed_bytes_at message;
         draft_texts gv; keccak_tables gv).

(* The promises that are assumed, then those that are proved. *)
Definition assumed_specs : funspecs := [hide_from_optimiser_spec; wipe_spec].

Definition proved_specs : funspecs :=
  [uint128_set_spec; uint128_add_word_spec; uint128_add_spec; uint128_add_product_spec;
   uint128_shift_right_spec; uint128_low_word_spec; take_limb_spec; copy_words_spec;
   store_sums_spec; field_add_spec; field_mul_spec;
   mask_from_bit_spec; mask_if_zero_spec; mask_is_yes_spec; select_word_spec; select_words_spec;
   zero_words_spec;
   field_copy_spec; field_sub_spec; field_negate_spec; field_double_spec; field_mul_small_spec;
   field_square_inlined_spec; field_square_spec; field_square_repeatedly_spec; double_run_spec;
   ripple_carry_spec; turn_prime_into_zero_spec; canonical_limbs_spec;
   field_is_zero_spec; field_is_odd_spec; field_equals_spec; field_select_spec;
   field_negate_if_spec; field_sqrt_spec; field_invert_spec; limbs_from_bytes_spec; bytes_from_limbs_spec;
   field_to_bytes_spec; is_below_prime_spec; field_from_bytes_spec;
   rotate_left_spec; keccak_theta_spec; keccak_rho_pi_spec; keccak_chi_spec; keccak_permute_spec;
   keccak_xor_byte_spec; keccak_byte_spec; shake256_init_spec; shake256_absorb_spec; shake256_squeeze_spec;
   absorb_length_spec; absorb_field_spec; start_hash_spec; hash_fields_of_profile_spec; hash_fields_spec;
   challenge_spec]
  ++ point_specs ++ encoding_specs ++ scalar_specs ++ arithmetic_specs ++ multiplication_specs ++ key_specs
  ++ verify_specs.

(* All the promises: every function is proved with this one list. *)
Definition Gprog : funspecs := assumed_specs ++ proved_specs.

(* The functions that must keep them, in the order of `proved_specs`. *)
Definition proved_functions : list (ident * Clight.fundef) :=
  [(_p521_uint128_set, Ctypes.Internal f_p521_uint128_set);
   (_p521_uint128_add_word, Ctypes.Internal f_p521_uint128_add_word);
   (_p521_uint128_add, Ctypes.Internal f_p521_uint128_add);
   (_p521_uint128_add_product, Ctypes.Internal f_p521_uint128_add_product);
   (_p521_uint128_shift_right, Ctypes.Internal f_p521_uint128_shift_right);
   (_p521_uint128_low_word, Ctypes.Internal f_p521_uint128_low_word);
   (_p521_take_limb, Ctypes.Internal f_p521_take_limb);
   (_p521_copy_words, Ctypes.Internal f_p521_copy_words);
   (_p521_field_store_sums, Ctypes.Internal f_p521_field_store_sums);
   (_p521_field_add, Ctypes.Internal f_p521_field_add);
   (_p521_field_mul, Ctypes.Internal f_p521_field_mul);
   (_p521_mask_from_bit, Ctypes.Internal f_p521_mask_from_bit);
   (_p521_mask_if_zero, Ctypes.Internal f_p521_mask_if_zero);
   (_p521_mask_is_yes, Ctypes.Internal f_p521_mask_is_yes);
   (_p521_select_word, Ctypes.Internal f_p521_select_word);
   (_p521_select_words, Ctypes.Internal f_p521_select_words);
   (_p521_zero_words, Ctypes.Internal f_p521_zero_words);
   (_p521_field_copy, Ctypes.Internal f_p521_field_copy);
   (_p521_field_sub, Ctypes.Internal f_p521_field_sub);
   (_p521_field_negate, Ctypes.Internal f_p521_field_negate);
   (_p521_field_double, Ctypes.Internal f_p521_field_double);
   (_p521_field_mul_small, Ctypes.Internal f_p521_field_mul_small);
   (_p521_field_square_inlined, Ctypes.Internal f_p521_field_square_inlined);
   (_p521_field_square, Ctypes.Internal f_p521_field_square);
   (_p521_field_square_repeatedly, Ctypes.Internal f_p521_field_square_repeatedly);
   (_p521_double_run, Ctypes.Internal f_p521_double_run);
   (_p521_field_ripple_carry, Ctypes.Internal f_p521_field_ripple_carry);
   (_p521_field_turn_prime_into_zero, Ctypes.Internal f_p521_field_turn_prime_into_zero);
   (_p521_field_canonical_limbs, Ctypes.Internal f_p521_field_canonical_limbs);
   (_p521_field_is_zero, Ctypes.Internal f_p521_field_is_zero);
   (_p521_field_is_odd, Ctypes.Internal f_p521_field_is_odd);
   (_p521_field_equals, Ctypes.Internal f_p521_field_equals);
   (_p521_field_select, Ctypes.Internal f_p521_field_select);
   (_p521_field_negate_if, Ctypes.Internal f_p521_field_negate_if);
   (_p521_field_sqrt, Ctypes.Internal f_p521_field_sqrt);
   (_p521_field_invert, Ctypes.Internal f_p521_field_invert);
   (_p521_limbs_from_bytes, Ctypes.Internal f_p521_limbs_from_bytes);
   (_p521_bytes_from_limbs, Ctypes.Internal f_p521_bytes_from_limbs);
   (_p521_field_to_bytes, Ctypes.Internal f_p521_field_to_bytes);
   (_p521_is_below_prime, Ctypes.Internal f_p521_is_below_prime);
   (_p521_field_from_bytes, Ctypes.Internal f_p521_field_from_bytes);
   (_p521_rotate_left, Ctypes.Internal f_p521_rotate_left);
   (_p521_keccak_theta, Ctypes.Internal f_p521_keccak_theta);
   (_p521_keccak_rho_pi, Ctypes.Internal f_p521_keccak_rho_pi);
   (_p521_keccak_chi, Ctypes.Internal f_p521_keccak_chi);
   (_p521_keccak_permute, Ctypes.Internal f_p521_keccak_permute);
   (_p521_keccak_xor_byte, Ctypes.Internal f_p521_keccak_xor_byte);
   (_p521_keccak_byte, Ctypes.Internal f_p521_keccak_byte);
   (_p521_shake256_init, Ctypes.Internal f_p521_shake256_init);
   (_p521_shake256_absorb, Ctypes.Internal f_p521_shake256_absorb);
   (_p521_shake256_squeeze, Ctypes.Internal f_p521_shake256_squeeze);
   (_p521_absorb_length, Ctypes.Internal f_p521_absorb_length);
   (_p521_absorb_field, Ctypes.Internal f_p521_absorb_field);
   (_p521_start_hash, Ctypes.Internal f_p521_start_hash);
   (_p521_hash_fields_of_profile, Ctypes.Internal f_p521_hash_fields_of_profile);
   (_p521_hash_fields, Ctypes.Internal f_p521_hash_fields);
   (_p521_challenge, Ctypes.Internal f_p521_challenge)]
  ++ point_functions ++ encoding_functions ++ scalar_functions ++ arithmetic_functions
  ++ multiplication_functions ++ key_functions ++ verify_functions.
