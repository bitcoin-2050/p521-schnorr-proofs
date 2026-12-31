(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the functions of `src/point.h`, and of the equation of the curve. The numbers of a point are any
   numbers that its elements hold: a promise says which formula the result holds, for them. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands MemoryValues PointFormulas PointMemory.
Local Open Scope Z_scope.

(* The elements of a point hold these numbers. *)
Definition jacobian_holds (limbs : jacobian_limbs) (numbers : jacobian_numbers) : Prop :=
  holds (fst (fst limbs)) (fst (fst numbers)) /\ holds (snd (fst limbs)) (snd (fst numbers)) /\
  holds (snd limbs) (snd numbers).
Definition affine_holds (limbs : affine_limbs) (numbers : affine_numbers) : Prop :=
  holds (fst limbs) (fst numbers) /\ holds (snd limbs) (snd numbers).

Lemma zero_holds : holds zero_limbs 0.
Proof. split; [change (is_tight [0; 0; 0; 0; 0; 0; 0; 0; 0]); nine_limbs_fit | reflexivity]. Qed.

(* ---- Copies ---- *)

Definition affine_copy_spec : ident * funspec :=
  DECLARE _p521_affine_copy
  WITH layout : unary_placement, copy : val, point : val, copy_share : share, limbs : affine_limbs,
       numbers : affine_numbers
  PRE [ tptr affine_type, tptr affine_type ]
    PROP (writable_share copy_share; placed_alone layout copy point; affine_holds limbs numbers)
    PARAMS (copy; point)
    SEP (affine_before layout copy_share copy point limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (affine_at copy_share limbs copy; kept_affine layout point limbs).

Definition jacobian_copy_spec : ident * funspec :=
  DECLARE _p521_jacobian_copy
  WITH layout : unary_placement, copy : val, point : val, copy_share : share, limbs : jacobian_limbs,
       numbers : jacobian_numbers
  PRE [ tptr jacobian_type, tptr jacobian_type ]
    PROP (writable_share copy_share; placed_alone layout copy point; jacobian_holds limbs numbers)
    PARAMS (copy; point)
    SEP (jacobian_before layout copy_share copy point limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (jacobian_at copy_share limbs copy; kept_jacobian layout point limbs).

(* ---- Constants, opposites, and three coordinates from two ---- *)

Definition affine_generator_spec : ident * funspec :=
  DECLARE _p521_affine_generator
  WITH generator : val, sh : share, gv : globals
  PRE [ tptr affine_type ]
    PROP (writable_share sh)
    PARAMS (generator) GLOBALS (gv)
    SEP (data_at_ sh affine_type generator; field_constant gv _P521_GENERATOR_X generator_x_limbs;
         field_constant gv _P521_GENERATOR_Y generator_y_limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (affine_at sh (generator_x_limbs, generator_y_limbs) generator;
         field_constant gv _P521_GENERATOR_X generator_x_limbs;
         field_constant gv _P521_GENERATOR_Y generator_y_limbs).

Definition jacobian_infinity_spec : ident * funspec :=
  DECLARE _p521_jacobian_infinity
  WITH infinity : val, sh : share, gv : globals
  PRE [ tptr jacobian_type ]
    PROP (writable_share sh)
    PARAMS (infinity) GLOBALS (gv)
    SEP (data_at_ sh jacobian_type infinity; field_constant gv _P521_FIELD_ONE one_limbs;
         field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (jacobian_at sh (one_limbs, one_limbs, zero_limbs) infinity;
         field_constant gv _P521_FIELD_ONE one_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition affine_negate_spec : ident * funspec :=
  DECLARE _p521_affine_negate
  WITH layout : unary_placement, negated : val, point : val, negated_share : share, limbs : affine_limbs,
       numbers : affine_numbers, gv : globals
  PRE [ tptr affine_type, tptr affine_type ]
    PROP (writable_share negated_share; placed_alone layout negated point; affine_holds limbs numbers)
    PARAMS (negated; point) GLOBALS (gv)
    SEP (affine_before layout negated_share negated point limbs; field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tvoid ]
    EX result : affine_limbs,
    PROP (affine_holds result (fst numbers, 0 - snd numbers))
    RETURN ()
    SEP (affine_at negated_share result negated; kept_affine layout point limbs;
         field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition jacobian_negate_spec : ident * funspec :=
  DECLARE _p521_jacobian_negate
  WITH layout : unary_placement, negated : val, point : val, negated_share : share, limbs : jacobian_limbs,
       numbers : jacobian_numbers, gv : globals
  PRE [ tptr jacobian_type, tptr jacobian_type ]
    PROP (writable_share negated_share; placed_alone layout negated point; jacobian_holds limbs numbers)
    PARAMS (negated; point) GLOBALS (gv)
    SEP (jacobian_before layout negated_share negated point limbs; field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (jacobian_holds result (fst (fst numbers), 0 - snd (fst numbers), snd numbers))
    RETURN ()
    SEP (jacobian_at negated_share result negated; kept_jacobian layout point limbs;
         field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition affine_to_jacobian_spec : ident * funspec :=
  DECLARE _p521_affine_to_jacobian
  WITH jacobian : val, affine : val, jacobian_share : share, affine_share : share, limbs : affine_limbs,
       numbers : affine_numbers, gv : globals
  PRE [ tptr jacobian_type, tptr affine_type ]
    PROP (writable_share jacobian_share; readable_share affine_share; affine_holds limbs numbers)
    PARAMS (jacobian; affine) GLOBALS (gv)
    SEP (data_at_ jacobian_share jacobian_type jacobian; affine_at affine_share limbs affine;
         field_constant gv _P521_FIELD_ONE one_limbs)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (jacobian_at jacobian_share (fst limbs, snd limbs, one_limbs) jacobian; affine_at affine_share limbs affine;
         field_constant gv _P521_FIELD_ONE one_limbs).

(* ---- The curve ---- *)

Definition curve_right_side_spec : ident * funspec :=
  DECLARE _p521_curve_right_side
  WITH right_side : val, x_coordinate : val, right_side_share : share, x_share : share, limbs : list Z, x : Z,
       gv : globals
  PRE [ tptr field_element_type, tptr field_element_type ]
    PROP (writable_share right_side_share; readable_share x_share; holds limbs x)
    PARAMS (right_side; x_coordinate) GLOBALS (gv)
    SEP (data_at_ right_side_share field_element_type right_side; element_at x_share limbs x_coordinate;
         field_constant gv _P521_CURVE_B curve_b_limbs)
  POST [ tvoid ]
    EX result : list Z,
    PROP (holds result (curve_right_side x))
    RETURN ()
    SEP (element_at right_side_share result right_side; element_at x_share limbs x_coordinate;
         field_constant gv _P521_CURVE_B curve_b_limbs).

Definition affine_is_on_curve_spec : ident * funspec :=
  DECLARE _p521_affine_is_on_curve
  WITH point : val, sh : share, limbs : affine_limbs, numbers : affine_numbers, gv : globals
  PRE [ tptr affine_type ]
    PROP (readable_share sh; affine_holds limbs numbers)
    PARAMS (point) GLOBALS (gv)
    SEP (affine_at sh limbs point; field_constant gv _P521_CURVE_B curve_b_limbs)
  POST [ tint ]
    PROP () RETURN (answer (is_on_curve numbers))
    SEP (affine_at sh limbs point; field_constant gv _P521_CURVE_B curve_b_limbs).

Definition affine_from_x_and_parity_spec : ident * funspec :=
  DECLARE _p521_affine_from_x_and_parity
  WITH point : val, x_coordinate : val, point_share : share, x_share : share, limbs : list Z, x : Z,
       y_is_odd : bool, gv : globals
  PRE [ tptr affine_type, tptr field_element_type, tint ]
    PROP (writable_share point_share; readable_share x_share; holds limbs x)
    PARAMS (point; x_coordinate; answer y_is_odd) GLOBALS (gv)
    SEP (data_at_ point_share affine_type point; element_at x_share limbs x_coordinate;
         field_constant gv _P521_CURVE_B curve_b_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tint ]
    EX y_limbs : list Z,
    PROP (forall y, y_of_parity x y_is_odd = Some y -> holds y_limbs y)
    RETURN (answer (if y_of_parity x y_is_odd then true else false))
    SEP (if y_of_parity x y_is_odd then affine_at point_share (limbs, y_limbs) point
         else data_at_ point_share affine_type point;
         element_at x_share limbs x_coordinate;
         field_constant gv _P521_CURVE_B curve_b_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

(* ---- Questions on points ---- *)

Definition jacobian_is_infinity_spec : ident * funspec :=
  DECLARE _p521_jacobian_is_infinity
  WITH point : val, sh : share, limbs : jacobian_limbs, numbers : jacobian_numbers
  PRE [ tptr jacobian_type ]
    PROP (readable_share sh; jacobian_holds limbs numbers)
    PARAMS (point)
    SEP (jacobian_at sh limbs point)
  POST [ tint ]
    PROP () RETURN (answer (is_infinity numbers))
    SEP (jacobian_at sh limbs point).

Definition jacobian_equals_affine_spec : ident * funspec :=
  DECLARE _p521_jacobian_equals_affine
  WITH point : val, affine : val, point_share : share, affine_share : share, limbs : jacobian_limbs,
       other_limbs : affine_limbs, numbers : jacobian_numbers, other_numbers : affine_numbers
  PRE [ tptr jacobian_type, tptr affine_type ]
    PROP (readable_share point_share; readable_share affine_share; jacobian_holds limbs numbers;
          affine_holds other_limbs other_numbers)
    PARAMS (point; affine)
    SEP (jacobian_at point_share limbs point; affine_at affine_share other_limbs affine)
  POST [ tint ]
    PROP () RETURN (answer (is_affine_point numbers other_numbers))
    SEP (jacobian_at point_share limbs point; affine_at affine_share other_limbs affine).

Definition jacobian_equals_spec : ident * funspec :=
  DECLARE _p521_jacobian_equals
  WITH left : val, right : val, left_share : share, right_share : share, left_limbs : jacobian_limbs,
       right_limbs : jacobian_limbs, left_numbers : jacobian_numbers, right_numbers : jacobian_numbers
  PRE [ tptr jacobian_type, tptr jacobian_type ]
    PROP (readable_share left_share; readable_share right_share; jacobian_holds left_limbs left_numbers;
          jacobian_holds right_limbs right_numbers)
    PARAMS (left; right)
    SEP (jacobian_at left_share left_limbs left; jacobian_at right_share right_limbs right)
  POST [ tint ]
    PROP () RETURN (answer (is_same_point left_numbers right_numbers))
    SEP (jacobian_at left_share left_limbs left; jacobian_at right_share right_limbs right).

(* ---- The double and the sums ---- *)

Definition jacobian_double_spec : ident * funspec :=
  DECLARE _p521_jacobian_double
  WITH layout : unary_placement, doubled_point : val, point : val, doubled_share : share, limbs : jacobian_limbs,
       numbers : jacobian_numbers
  PRE [ tptr jacobian_type, tptr jacobian_type ]
    PROP (writable_share doubled_share; placed_alone layout doubled_point point; jacobian_holds limbs numbers)
    PARAMS (doubled_point; point)
    SEP (jacobian_before layout doubled_share doubled_point point limbs)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (jacobian_holds result (doubled numbers))
    RETURN ()
    SEP (jacobian_at doubled_share result doubled_point; kept_jacobian layout point limbs).

(* Two points that are read only may be one point: the caller then reads it with two halves of its share. *)
Definition bring_to_common_denominator_spec : ident * funspec :=
  DECLARE _p521_bring_to_common_denominator
  WITH common : val, first : val, second : val, common_share : share, first_share : share, second_share : share,
       first_limbs : jacobian_limbs, second_limbs : jacobian_limbs, first_numbers : jacobian_numbers,
       second_numbers : jacobian_numbers
  PRE [ tptr common_type, tptr jacobian_type, tptr jacobian_type ]
    PROP (writable_share common_share; readable_share first_share; readable_share second_share;
          jacobian_holds first_limbs first_numbers; jacobian_holds second_limbs second_numbers)
    PARAMS (common; first; second)
    SEP (data_at_ common_share common_type common; jacobian_at first_share first_limbs first;
         jacobian_at second_share second_limbs second)
  POST [ tvoid ]
    EX first_square : list Z, EX second_square : list Z, EX first_x : list Z, EX second_x : list Z,
    EX first_y : list Z, EX second_y : list Z,
    PROP (holds first_square (snd first_numbers ^ 2); holds second_square (snd second_numbers ^ 2);
          holds first_x (common_x (fst (fst first_numbers)) (snd second_numbers));
          holds second_x (common_x (fst (fst second_numbers)) (snd first_numbers));
          holds first_y (common_y (snd (fst first_numbers)) (snd second_numbers));
          holds second_y (common_y (snd (fst second_numbers)) (snd first_numbers)))
    RETURN ()
    SEP (common_at common_share first_square second_square first_x second_x first_y second_y common;
         jacobian_at first_share first_limbs first; jacobian_at second_share second_limbs second).

(* The denominator is the caller's: this function does not touch it. *)
Definition finish_addition_spec : ident * funspec :=
  DECLARE _p521_finish_addition
  WITH sum : val, terms : val, sum_share : share, terms_share : share, first_x : list Z, first_y : list Z,
       x_gap : list Z, twice_y_gap : list Z, four_gap_squared : list Z,
       first_x_number : Z, first_y_number : Z, x_gap_number : Z, twice_y_gap_number : Z, four_gap_squared_number : Z
  PRE [ tptr jacobian_type, tptr terms_type ]
    PROP (writable_share sum_share; readable_share terms_share; holds first_x first_x_number;
          holds first_y first_y_number; holds x_gap x_gap_number; holds twice_y_gap twice_y_gap_number;
          holds four_gap_squared four_gap_squared_number)
    PARAMS (sum; terms)
    SEP (data_at_ sum_share field_element_type (x_of sum); data_at_ sum_share field_element_type (y_of sum);
         terms_at terms_share first_x first_y x_gap twice_y_gap four_gap_squared terms)
  POST [ tvoid ]
    EX sum_x : list Z, EX sum_y : list Z,
    PROP (holds sum_x (finished_x first_x_number x_gap_number twice_y_gap_number four_gap_squared_number);
          holds sum_y (finished_y first_x_number first_y_number x_gap_number twice_y_gap_number
                         four_gap_squared_number))
    RETURN ()
    SEP (element_at sum_share sum_x (x_of sum); element_at sum_share sum_y (y_of sum);
         terms_at terms_share first_x first_y x_gap twice_y_gap four_gap_squared terms).

Definition jacobian_add_affine_unchecked_spec : ident * funspec :=
  DECLARE _p521_jacobian_add_affine_unchecked
  WITH layout : unary_placement, sum : val, point : val, other : val, sum_share : share, other_share : share,
       limbs : jacobian_limbs, other_limbs : affine_limbs, numbers : jacobian_numbers, other_numbers : affine_numbers
  PRE [ tptr jacobian_type, tptr jacobian_type, tptr affine_type ]
    PROP (writable_share sum_share; placed_alone layout sum point; readable_share other_share;
          jacobian_holds limbs numbers; affine_holds other_limbs other_numbers)
    PARAMS (sum; point; other)
    SEP (jacobian_before layout sum_share sum point limbs; affine_at other_share other_limbs other)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (jacobian_holds result (unchecked_sum_with_affine numbers other_numbers))
    RETURN ()
    SEP (jacobian_at sum_share result sum; kept_jacobian layout point limbs;
         affine_at other_share other_limbs other).

Definition jacobian_add_unchecked_spec : ident * funspec :=
  DECLARE _p521_jacobian_add_unchecked
  WITH layout : placement, sum : val, point : val, other : val, sum_share : share, limbs : jacobian_limbs,
       other_limbs : jacobian_limbs, numbers : jacobian_numbers, other_numbers : jacobian_numbers
  PRE [ tptr jacobian_type, tptr jacobian_type, tptr jacobian_type ]
    PROP (writable_share sum_share; placed_values layout sum point other limbs other_limbs;
          jacobian_holds limbs numbers; jacobian_holds other_limbs other_numbers)
    PARAMS (sum; point; other)
    SEP (values_before jacobian_type layout sum_share sum point other (jacobian_words limbs)
           (jacobian_words other_limbs))
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (jacobian_holds result (unchecked_sum numbers other_numbers))
    RETURN ()
    SEP (jacobian_at sum_share result sum;
         kept_values jacobian_type layout point other (jacobian_words limbs) (jacobian_words other_limbs)).

Definition jacobian_add_checked_spec : ident * funspec :=
  DECLARE _p521_jacobian_add_checked
  WITH layout : placement, sum : val, point : val, other : val, sum_share : share, limbs : jacobian_limbs,
       other_limbs : jacobian_limbs, numbers : jacobian_numbers, other_numbers : jacobian_numbers, gv : globals
  PRE [ tptr jacobian_type, tptr jacobian_type, tptr jacobian_type ]
    PROP (writable_share sum_share; placed_values layout sum point other limbs other_limbs;
          jacobian_holds limbs numbers; jacobian_holds other_limbs other_numbers)
    PARAMS (sum; point; other) GLOBALS (gv)
    SEP (values_before jacobian_type layout sum_share sum point other (jacobian_words limbs)
           (jacobian_words other_limbs);
         field_constant gv _P521_FIELD_ONE one_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (jacobian_holds result (checked_sum numbers other_numbers))
    RETURN ()
    SEP (jacobian_at sum_share result sum;
         kept_values jacobian_type layout point other (jacobian_words limbs) (jacobian_words other_limbs);
         field_constant gv _P521_FIELD_ONE one_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

Definition jacobian_add_affine_checked_spec : ident * funspec :=
  DECLARE _p521_jacobian_add_affine_checked
  WITH layout : unary_placement, sum : val, point : val, other : val, sum_share : share, other_share : share,
       limbs : jacobian_limbs, other_limbs : affine_limbs, numbers : jacobian_numbers,
       other_numbers : affine_numbers, gv : globals
  PRE [ tptr jacobian_type, tptr jacobian_type, tptr affine_type ]
    PROP (writable_share sum_share; placed_alone layout sum point; readable_share other_share;
          jacobian_holds limbs numbers; affine_holds other_limbs other_numbers)
    PARAMS (sum; point; other) GLOBALS (gv)
    SEP (jacobian_before layout sum_share sum point limbs; affine_at other_share other_limbs other;
         field_constant gv _P521_FIELD_ONE one_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs)
  POST [ tvoid ]
    EX result : jacobian_limbs,
    PROP (jacobian_holds result (checked_sum numbers (jacobian_of_affine other_numbers)))
    RETURN ()
    SEP (jacobian_at sum_share result sum; kept_jacobian layout point limbs; affine_at other_share other_limbs other;
         field_constant gv _P521_FIELD_ONE one_limbs; field_constant gv _P521_FIELD_ZERO zero_limbs).

(* ---- All of them, and the functions that must keep them, in the same order ---- *)

Definition point_specs : funspecs :=
  [affine_copy_spec; jacobian_copy_spec; affine_generator_spec; jacobian_infinity_spec; affine_negate_spec;
   jacobian_negate_spec; affine_to_jacobian_spec; curve_right_side_spec; affine_is_on_curve_spec;
   affine_from_x_and_parity_spec; jacobian_is_infinity_spec; jacobian_equals_affine_spec; jacobian_equals_spec;
   jacobian_double_spec; bring_to_common_denominator_spec; finish_addition_spec; jacobian_add_affine_unchecked_spec;
   jacobian_add_unchecked_spec; jacobian_add_checked_spec; jacobian_add_affine_checked_spec].

Definition point_functions : list (ident * Clight.fundef) :=
  [(_p521_affine_copy, Ctypes.Internal f_p521_affine_copy);
   (_p521_jacobian_copy, Ctypes.Internal f_p521_jacobian_copy);
   (_p521_affine_generator, Ctypes.Internal f_p521_affine_generator);
   (_p521_jacobian_infinity, Ctypes.Internal f_p521_jacobian_infinity);
   (_p521_affine_negate, Ctypes.Internal f_p521_affine_negate);
   (_p521_jacobian_negate, Ctypes.Internal f_p521_jacobian_negate);
   (_p521_affine_to_jacobian, Ctypes.Internal f_p521_affine_to_jacobian);
   (_p521_curve_right_side, Ctypes.Internal f_p521_curve_right_side);
   (_p521_affine_is_on_curve, Ctypes.Internal f_p521_affine_is_on_curve);
   (_p521_affine_from_x_and_parity, Ctypes.Internal f_p521_affine_from_x_and_parity);
   (_p521_jacobian_is_infinity, Ctypes.Internal f_p521_jacobian_is_infinity);
   (_p521_jacobian_equals_affine, Ctypes.Internal f_p521_jacobian_equals_affine);
   (_p521_jacobian_equals, Ctypes.Internal f_p521_jacobian_equals);
   (_p521_jacobian_double, Ctypes.Internal f_p521_jacobian_double);
   (_p521_bring_to_common_denominator, Ctypes.Internal f_p521_bring_to_common_denominator);
   (_p521_finish_addition, Ctypes.Internal f_p521_finish_addition);
   (_p521_jacobian_add_affine_unchecked, Ctypes.Internal f_p521_jacobian_add_affine_unchecked);
   (_p521_jacobian_add_unchecked, Ctypes.Internal f_p521_jacobian_add_unchecked);
   (_p521_jacobian_add_checked, Ctypes.Internal f_p521_jacobian_add_checked);
   (_p521_jacobian_add_affine_checked, Ctypes.Internal f_p521_jacobian_add_affine_checked)].
