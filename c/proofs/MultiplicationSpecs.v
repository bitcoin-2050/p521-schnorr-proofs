(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the functions of `src/verify_multiply.h`: what the memory holds of a sum in progress, of a plan and
   of the tables, and which step of `MultiplicationFormulas.v` each function computes. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands MemoryValues PointFormulas PointMemory PointSpecs
  SignedDigits ScalarSpecs MultiplicationFormulas.
Local Open Scope Z_scope.

(* 257 digits, and a run of 257 places: the tactics of VST must not compute them. The digits stay open for the proof of
   the function that finds them. *)
#[global] Opaque odd_multiples run_of generator_minus_point.
Local Opaque signed_digits.

Definition sum_type : type := Tstruct _p521_running_sum noattr.
Definition plan_type : type := Tstruct _p521_multiplication_plan noattr.
Definition digits_type : type := tarray tshort 257.
Definition multiples_type : type := tarray jacobian_type 8.

(* The constants that the additions with every case and the first term of a sum read. *)
Definition point_constants (gv : globals) : mpred :=
  (field_constant gv _P521_FIELD_ONE one_limbs * field_constant gv _P521_FIELD_ZERO zero_limbs)%logic.

(* The words of a point, as lists: with the types written out, Rocq compares the structures that hold points at once. *)
Definition three_lists : Type := list val * (list val * list val).
Definition two_lists : Type := list val * list val.
#[global] Instance empty_jacobian : Inhabitant three_lists := default_val jacobian_type.
#[global] Instance empty_affine : Inhabitant two_lists := default_val affine_type.

Definition jacobian_lists (limbs : jacobian_limbs) : three_lists :=
  (words (fst (fst limbs)), (words (snd (fst limbs)), words (snd limbs))).
Definition affine_lists (limbs : affine_limbs) : two_lists := (words (fst limbs), words (snd limbs)).

(* ---- A sum in progress ---- *)

(* A sum without a term is infinity, as `p521_plan_run` writes it. *)
Definition sum_holds (limbs : jacobian_limbs) (sum : running_sum) : Prop :=
  match sum with
  | None => limbs = (one_limbs, one_limbs, zero_limbs)
  | Some numbers => jacobian_holds limbs numbers
  end.
Definition is_started (sum : running_sum) : bool := match sum with None => false | Some _ => true end.
Definition sum_words (limbs : jacobian_limbs) (sum : running_sum) : reptype sum_type :=
  (jacobian_lists limbs, answer (is_started sum)).
Notation sum_at sh limbs sum address := (data_at sh sum_type (sum_words limbs sum) address).

Definition running_double_spec : ident * funspec :=
  DECLARE _p521_running_double
  WITH sum_address : val, sh : share, limbs : jacobian_limbs, sum : running_sum
  PRE [ tptr sum_type ]
    PROP (writable_share sh; sum_holds limbs sum)
    PARAMS (sum_address)
    SEP (sum_at sh limbs sum sum_address)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (sum_holds result (doubled_sum sum)) RETURN () SEP (sum_at sh result (doubled_sum sum) sum_address).

(* The mode is `P521_ADDITION_CHECKED`, that is 1, for the additions that have every case. *)
Definition running_add_spec : ident * funspec :=
  DECLARE _p521_running_add
  WITH sum_address : val, term : val, sh : share, term_share : share, limbs : jacobian_limbs, sum : running_sum,
       term_limbs : jacobian_limbs, term_numbers : jacobian_numbers, has_every_case : bool, gv : globals
  PRE [ tptr sum_type, tptr jacobian_type, tint ]
    PROP (writable_share sh; readable_share term_share; sum_holds limbs sum; jacobian_holds term_limbs term_numbers)
    PARAMS (sum_address; term; answer has_every_case) GLOBALS (gv)
    SEP (sum_at sh limbs sum sum_address; jacobian_at term_share term_limbs term; point_constants gv)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (sum_holds result (sum_with has_every_case sum term_numbers))
    RETURN ()
    SEP (sum_at sh result (sum_with has_every_case sum term_numbers) sum_address;
         jacobian_at term_share term_limbs term; point_constants gv).

Definition running_add_affine_spec : ident * funspec :=
  DECLARE _p521_running_add_affine
  WITH sum_address : val, term : val, sh : share, term_share : share, limbs : jacobian_limbs, sum : running_sum,
       term_limbs : affine_limbs, term_numbers : affine_numbers, has_every_case : bool, gv : globals
  PRE [ tptr sum_type, tptr affine_type, tint ]
    PROP (writable_share sh; readable_share term_share; sum_holds limbs sum; affine_holds term_limbs term_numbers)
    PARAMS (sum_address; term; answer has_every_case) GLOBALS (gv)
    SEP (sum_at sh limbs sum sum_address; affine_at term_share term_limbs term; point_constants gv)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (sum_holds result (sum_with_affine has_every_case sum term_numbers))
    RETURN ()
    SEP (sum_at sh result (sum_with_affine has_every_case sum term_numbers) sum_address;
         affine_at term_share term_limbs term; point_constants gv).

(* ---- Tables of odd multiples ---- *)

(* The digits of a window of 15 bits at most, or none. *)
Definition is_small_digit (digit : Z) : Prop := - 2 ^ 15 < digit < 2 ^ 15.

Definition odd_multiple_index_spec : ident * funspec :=
  DECLARE _p521_odd_multiple_index
  WITH digit : Z
  PRE [ tshort ]
    PROP (is_small_digit digit) PARAMS (Vint (Int.repr digit)) SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (odd_multiple_index digit))) SEP ().

Definition multiples_words (multiples : list jacobian_limbs) : list three_lists := map jacobian_lists multiples.

Definition odd_multiples_spec : ident * funspec :=
  DECLARE _p521_odd_multiples
  WITH table : val, point : val, table_share : share, point_share : share, limbs : affine_limbs,
       numbers : affine_numbers, gv : globals
  PRE [ tptr jacobian_type, tptr affine_type ]
    PROP (writable_share table_share; readable_share point_share; affine_holds limbs numbers)
    PARAMS (table; point) GLOBALS (gv)
    SEP (data_at_ table_share multiples_type table; affine_at point_share limbs point;
         field_constant gv _P521_FIELD_ONE one_limbs)
  POST [ tvoid ]
    EX multiples : list jacobian_limbs,
    PROP (Forall2 jacobian_holds multiples (odd_multiples numbers))
    RETURN ()
    SEP (data_at table_share multiples_type (multiples_words multiples) table; affine_at point_share limbs point;
         field_constant gv _P521_FIELD_ONE one_limbs).

(* The three tables of the program: 256, 256 and 8 points, whatever they are. *)
Record table_limbs : Type := TableLimbs {
  lowest_limbs : list affine_limbs;
  middle_limbs : list affine_limbs;
  top_limbs : list affine_limbs
}.
Definition chunk_limbs (tables : table_limbs) (chunk : Z) : list affine_limbs :=
  if chunk =? 0 then lowest_limbs tables else if chunk =? 1 then middle_limbs tables else top_limbs tables.
Definition chunk_entries (chunk : Z) : Z := if chunk =? 2 then 8 else 256.
Definition chunk_table (gv : globals) (chunk : Z) : val :=
  if chunk =? 0 then gv _p521_lowest_chunk_table
  else if chunk =? 1 then gv _p521_middle_chunk_table else gv _p521_top_chunk_table.

Definition table_at (gv : globals) (tables : table_limbs) (chunk : Z) : mpred :=
  data_at Ers (tarray affine_type (chunk_entries chunk)) (map affine_lists (chunk_limbs tables chunk)) (chunk_table gv chunk).
Definition tables_at (gv : globals) (tables : table_limbs) : mpred :=
  (table_at gv tables 0 * table_at gv tables 1 * table_at gv tables 2)%logic.

(* The numbers of the tables. *)
Definition tables_hold (tables : table_limbs) (numbers : list (list affine_numbers)) : Prop :=
  Zlength (lowest_limbs tables) = 256 /\ Zlength (middle_limbs tables) = 256 /\ Zlength (top_limbs tables) = 8 /\
  Forall2 (Forall2 affine_holds) [lowest_limbs tables; middle_limbs tables; top_limbs tables] numbers.

Definition chunk_table_spec : ident * funspec :=
  DECLARE _p521_chunk_table
  WITH chunk : Z, gv : globals
  PRE [ tulong ]
    PROP (0 <= chunk < 3) PARAMS (Vlong (Int64.repr chunk)) GLOBALS (gv) SEP ()
  POST [ tptr affine_type ]
    PROP () RETURN (chunk_table gv chunk) SEP ().

(* ---- The plan ---- *)

(* A list of digits for each chunk of s. *)
Definition chunk_digit_values (chunks : list (list Z)) : list (list val) := map digit_values chunks.

Definition plan_words (multiples : list jacobian_limbs) (digits : list Z) (chunks : list (list Z)) (digit_count : Z)
    : reptype plan_type :=
  (multiples_words multiples, (digit_values digits, (chunk_digit_values chunks, Vlong (Int64.repr digit_count)))).

(* From this place up, the digits are zero. *)
Definition ends_at (digit_count : Z) (digits : list Z) : Prop :=
  Forall (fun digit => digit = 0) (sublist digit_count digit_places digits).

(* The digits of the chunks in a plan. The name keeps Rocq from comparing this part of the memory with every other. *)
Definition rows_at (sh : share) (rows : list (list val)) (plan : val) : mpred :=
  field_at sh plan_type (DOT _chunk_digits) rows plan.
Lemma rows_at_is : forall sh rows plan, rows_at sh rows plan = field_at sh plan_type (DOT _chunk_digits) rows plan.
Proof. reflexivity. Qed.
#[global] Opaque rows_at.

(* The row of a chunk is written, and the others are left as they are. *)
Definition plan_chunk_spec : ident * funspec :=
  DECLARE _p521_plan_chunk
  WITH plan : val, scalar : val, plan_share : share, scalar_share : share, value : Z, chunk : Z,
       rows : list (list val)
  PRE [ tptr plan_type, tptr public_number_type, tulong ]
    PROP (writable_share plan_share; readable_share scalar_share; 0 <= value < public_number_bound; 0 <= chunk < 3;
          Zlength rows = 3)
    PARAMS (plan; scalar; Vlong (Int64.repr chunk))
    SEP (rows_at plan_share rows plan;
         data_at scalar_share public_number_type (words (public_words value)) scalar)
  POST [ tulong ]
    EX digit_count : Z,
    PROP (0 <= digit_count <= digit_places; ends_at digit_count (chunk_digits value chunk))
    RETURN (Vlong (Int64.repr digit_count))
    SEP (rows_at plan_share (upd_Znth chunk rows (digit_values (chunk_digits value chunk))) plan;
         data_at scalar_share public_number_type (words (public_words value)) scalar).

Definition plan_init_spec : ident * funspec :=
  DECLARE _p521_plan_init
  WITH plan : val, generator_scalar : val, point_scalar : val, point : val, plan_share : share,
       generator_share : share, scalar_share : share, point_share : share, generator_value : Z, point_value : Z,
       limbs : affine_limbs, numbers : affine_numbers, gv : globals
  PRE [ tptr plan_type, tptr public_number_type, tptr public_number_type, tptr affine_type ]
    PROP (writable_share plan_share; readable_share generator_share; readable_share scalar_share;
          readable_share point_share; 0 <= generator_value < public_number_bound; 0 <= point_value < 2 ^ chunk_bits;
          affine_holds limbs numbers)
    PARAMS (plan; generator_scalar; point_scalar; point) GLOBALS (gv)
    SEP (data_at_ plan_share plan_type plan;
         data_at generator_share public_number_type (words (public_words generator_value)) generator_scalar;
         data_at scalar_share public_number_type (words (public_words point_value)) point_scalar;
         affine_at point_share limbs point; point_constants gv)
  POST [ tvoid ]
    EX multiples : list jacobian_limbs, EX digit_count : Z,
    PROP (Forall2 jacobian_holds multiples (odd_multiples (affine_opposite numbers)); 0 <= digit_count <= digit_places;
          ends_at digit_count (point_digits point_value);
          Forall (ends_at digit_count) (map (chunk_digits generator_value) [0; 1; 2]))
    RETURN ()
    SEP (data_at plan_share plan_type
           (plan_words multiples (point_digits point_value) (map (chunk_digits generator_value) [0; 1; 2]) digit_count) plan;
         data_at generator_share public_number_type (words (public_words generator_value)) generator_scalar;
         data_at scalar_share public_number_type (words (public_words point_value)) point_scalar;
         affine_at point_share limbs point; point_constants gv).

(* ---- The run ---- *)

(* The digits of a list ask for multiples that a table of `entries` points has. *)
Definition digits_fit (entries : Z) (digits : list Z) : Prop :=
  Zlength digits = digit_places /\
  Forall (fun digit => is_small_digit digit /\ 0 <= odd_multiple_index digit < entries) digits.

Definition running_add_multiple_spec : ident * funspec :=
  DECLARE _p521_running_add_multiple
  WITH sum_address : val, table : val, sh : share, table_share : share, limbs : jacobian_limbs, sum : running_sum,
       multiples : list jacobian_limbs, multiple_numbers : list jacobian_numbers, digit : Z, has_every_case : bool,
       gv : globals
  PRE [ tptr sum_type, tptr jacobian_type, tshort, tint ]
    PROP (writable_share sh; readable_share table_share; sum_holds limbs sum;
          Forall2 jacobian_holds multiples multiple_numbers; Zlength multiples = 8; is_small_digit digit;
          0 <= odd_multiple_index digit < 8)
    PARAMS (sum_address; table; Vint (Int.repr digit); answer has_every_case) GLOBALS (gv)
    SEP (sum_at sh limbs sum sum_address; data_at table_share multiples_type (multiples_words multiples) table;
         point_constants gv)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (sum_holds result (sum_with_multiple has_every_case multiple_numbers sum digit))
    RETURN ()
    SEP (sum_at sh result (sum_with_multiple has_every_case multiple_numbers sum digit) sum_address;
         data_at table_share multiples_type (multiples_words multiples) table; point_constants gv).

Definition plan_add_chunk_term_spec : ident * funspec :=
  DECLARE _p521_plan_add_chunk_term
  WITH plan : val, sum_address : val, plan_share : share, sh : share, multiples : list jacobian_limbs,
       digits : list Z, chunks : list (list Z), digit_count : Z, limbs : jacobian_limbs, sum : running_sum,
       tables : table_limbs, numbers : list (list affine_numbers), chunk : Z, place : Z, has_every_case : bool,
       gv : globals
  PRE [ tptr plan_type, tptr sum_type, tulong, tulong, tint ]
    PROP (readable_share plan_share; writable_share sh; sum_holds limbs sum; tables_hold tables numbers;
          0 <= chunk < 3; 0 <= place < digit_places; Zlength chunks = 3;
          digits_fit (chunk_entries chunk) (Znth chunk chunks))
    PARAMS (plan; sum_address; Vlong (Int64.repr chunk); Vlong (Int64.repr place); answer has_every_case) GLOBALS (gv)
    SEP (data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan;
         sum_at sh limbs sum sum_address; tables_at gv tables; point_constants gv)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (sum_holds result (sum_with_entry has_every_case (Znth chunk numbers) sum (Znth place (Znth chunk chunks))))
    RETURN ()
    SEP (data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan;
         sum_at sh result (sum_with_entry has_every_case (Znth chunk numbers) sum (Znth place (Znth chunk chunks)))
           sum_address;
         tables_at gv tables; point_constants gv).

(* What a run needs of a plan: the digits are in their tables, and zero from the place where the run starts. *)
Definition plan_fits (multiples : list jacobian_limbs) (digit_count : Z) (tables : table_limbs)
    (plan : multiplication_plan) : Prop :=
  Forall2 jacobian_holds multiples (plan_multiples plan) /\ Zlength multiples = 8 /\
  tables_hold tables (plan_tables plan) /\ digits_fit 8 (plan_digits plan) /\
  Zlength (plan_chunk_digits plan) = 3 /\
  (forall chunk, 0 <= chunk < 3 -> digits_fit (chunk_entries chunk) (Znth chunk (plan_chunk_digits plan))) /\
  0 <= digit_count <= digit_places /\ ends_at digit_count (plan_digits plan) /\
  Forall (ends_at digit_count) (plan_chunk_digits plan).

Definition plan_run_spec : ident * funspec :=
  DECLARE _p521_plan_run
  WITH result : val, plan : val, result_share : share, plan_share : share, multiples : list jacobian_limbs,
       digit_count : Z, tables : table_limbs, plan_numbers : multiplication_plan, has_every_case : bool, gv : globals
  PRE [ tptr jacobian_type, tptr plan_type, tint ]
    PROP (writable_share result_share; readable_share plan_share; plan_fits multiples digit_count tables plan_numbers)
    PARAMS (result; plan; answer has_every_case) GLOBALS (gv)
    SEP (data_at_ result_share jacobian_type result;
         data_at plan_share plan_type
           (plan_words multiples (plan_digits plan_numbers) (plan_chunk_digits plan_numbers) digit_count) plan;
         tables_at gv tables; point_constants gv)
  POST [ tvoid ]
    EX limbs : jacobian_limbs,
    PROP (jacobian_holds limbs (run_of has_every_case plan_numbers))
    RETURN ()
    SEP (jacobian_at result_share limbs result;
         data_at plan_share plan_type
           (plan_words multiples (plan_digits plan_numbers) (plan_chunk_digits plan_numbers) digit_count) plan;
         tables_at gv tables; point_constants gv).

(* ---- s G - e P ---- *)

Definition generator_minus_point_spec : ident * funspec :=
  DECLARE _p521_generator_minus_point
  WITH result : val, generator_scalar : val, point_scalar : val, point : val, result_share : share,
       generator_share : share, scalar_share : share, point_share : share, generator_value : Z, point_value : Z,
       limbs : affine_limbs, numbers : affine_numbers, tables : table_limbs, table_numbers : list (list affine_numbers),
       gv : globals
  PRE [ tptr jacobian_type, tptr public_number_type, tptr public_number_type, tptr affine_type ]
    PROP (writable_share result_share; readable_share generator_share; readable_share scalar_share;
          readable_share point_share; 0 <= generator_value < public_number_bound; 0 <= point_value < 2 ^ chunk_bits;
          affine_holds limbs numbers; tables_hold tables table_numbers)
    PARAMS (result; generator_scalar; point_scalar; point) GLOBALS (gv)
    SEP (data_at_ result_share jacobian_type result;
         data_at generator_share public_number_type (words (public_words generator_value)) generator_scalar;
         data_at scalar_share public_number_type (words (public_words point_value)) point_scalar;
         affine_at point_share limbs point; tables_at gv tables; point_constants gv)
  POST [ tvoid ]
    EX result_limbs : jacobian_limbs,
    PROP (jacobian_holds result_limbs (generator_minus_point table_numbers generator_value point_value numbers))
    RETURN ()
    SEP (jacobian_at result_share result_limbs result;
         data_at generator_share public_number_type (words (public_words generator_value)) generator_scalar;
         data_at scalar_share public_number_type (words (public_words point_value)) point_scalar;
         affine_at point_share limbs point; tables_at gv tables; point_constants gv).

(* ---- All of them, and the functions that must keep them, in the same order ---- *)

Definition multiplication_specs : funspecs :=
  [running_double_spec; running_add_spec; running_add_affine_spec; odd_multiple_index_spec; odd_multiples_spec;
   plan_chunk_spec; plan_init_spec; chunk_table_spec; plan_add_chunk_term_spec; running_add_multiple_spec; plan_run_spec;
   generator_minus_point_spec].

Definition multiplication_functions : list (ident * Clight.fundef) :=
  [(_p521_running_double, Ctypes.Internal f_p521_running_double);
   (_p521_running_add, Ctypes.Internal f_p521_running_add);
   (_p521_running_add_affine, Ctypes.Internal f_p521_running_add_affine);
   (_p521_odd_multiple_index, Ctypes.Internal f_p521_odd_multiple_index);
   (_p521_odd_multiples, Ctypes.Internal f_p521_odd_multiples);
   (_p521_plan_chunk, Ctypes.Internal f_p521_plan_chunk);
   (_p521_plan_init, Ctypes.Internal f_p521_plan_init);
   (_p521_chunk_table, Ctypes.Internal f_p521_chunk_table);
   (_p521_plan_add_chunk_term, Ctypes.Internal f_p521_plan_add_chunk_term);
   (_p521_running_add_multiple, Ctypes.Internal f_p521_running_add_multiple);
   (_p521_plan_run, Ctypes.Internal f_p521_plan_run);
   (_p521_generator_minus_point, Ctypes.Internal f_p521_generator_minus_point)].
