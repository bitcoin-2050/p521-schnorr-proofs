(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The double of a point in C, `p521_jacobian_double` of src/point.h: formula dbl-2001-b, whether the result is the
   point itself or another one. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs PointSteps.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Lemma body_jacobian_double : semax_body Vprog Gprog f_p521_jacobian_double jacobian_double_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold.
  destruct limbs as [[x_limbs y_limbs] z_limbs]. destruct numbers as [[x y] z].
  destruct limbs_hold as (x_held & y_held & z_held). cbn [fst snd] in x_held, y_held, z_held.
  pose proof (reading_share_alone_is_readable _ doubled_share _ _ ltac:(assumption) is_placed) as is_readable.
  rewrite value_can_be_read by exact is_placed. rewrite jacobian_is_its_elements. cbn [fst snd]. Intros.
  assert_PROP (field_compatible jacobian_type (DOT _x_numerator) point /\
               field_compatible jacobian_type (DOT _y_numerator) point /\
               field_compatible jacobian_type (DOT _z_denominator) point) as are_there by entailer!.
  destruct are_there as (x_there & y_there & z_there).
  set (reading := reading_share_alone layout doubled_share) in *.
  fold field_element_type.
  pose proof (holds_tight _ _ x_held). pose proof (holds_tight _ _ y_held). pose proof (holds_tight _ _ z_held).
  field_step (operand_apart reading, v_z_squared, z_of point, Tsh, z_limbs) z_squared z_squared_held.
  field_step (operand_apart reading, v_y_squared, y_of point, Tsh, y_limbs) y_squared y_squared_held.
  field_step (all_apart reading Tsh, v_x_y_squared, x_of point, v_y_squared, Tsh, x_limbs, y_squared) beta beta_held.
  field_step (all_apart reading Tsh, v_x_minus_z_squared, x_of point, v_z_squared, Tsh, x_limbs, z_squared)
    x_minus x_minus_held.
  field_step (all_apart reading Tsh, v_x_plus_z_squared, x_of point, v_z_squared, Tsh, x_limbs, z_squared)
    x_plus x_plus_held.
  field_step (all_apart Tsh Tsh, v_slope, v_x_minus_z_squared, v_x_plus_z_squared, Tsh, x_minus, x_plus)
    third_of_slope third_of_slope_held.
  field_step (in_place, v_slope, v_slope, Tsh, third_of_slope, 3) slope slope_held.
  (* The denominator. *)
  field_step (all_apart reading reading, v_doubled_z, y_of point, z_of point, Tsh, y_limbs, z_limbs) y_plus_z
    y_plus_z_held.
  field_step (in_place, v_doubled_z, v_doubled_z, Tsh, y_plus_z) sum_squared sum_squared_held.
  field_step (result_is_left Tsh, v_doubled_z, v_doubled_z, v_y_squared, Tsh, sum_squared, y_squared)
    without_y without_y_held.
  field_step (result_is_left Tsh, v_doubled_z, v_doubled_z, v_z_squared, Tsh, without_y, z_squared) new_z new_z_held.
  (* The numerator of x. *)
  field_step (operand_apart Tsh, v_eight_beta, v_x_y_squared, Tsh, beta, 8) eight_beta eight_beta_held.
  field_step (operand_apart Tsh, v_doubled_x, v_slope, Tsh, slope) slope_squared slope_squared_held.
  field_step (result_is_left Tsh, v_doubled_x, v_doubled_x, v_eight_beta, Tsh, slope_squared, eight_beta) new_x
    new_x_held.
  (* The numerator of y. *)
  field_step (operand_apart Tsh, v_four_beta_minus_x, v_x_y_squared, Tsh, beta, 4) four_beta four_beta_held.
  field_step (result_is_left Tsh, v_four_beta_minus_x, v_four_beta_minus_x, v_doubled_x, Tsh, four_beta, new_x) run
    run_held.
  field_step (operand_apart Tsh, v_eight_y_fourth, v_y_squared, Tsh, y_squared) y_fourth y_fourth_held.
  field_step (in_place, v_eight_y_fourth, v_eight_y_fourth, Tsh, y_fourth, 8) eight_y_fourth eight_y_fourth_held.
  field_step (all_apart Tsh Tsh, v_doubled_y, v_slope, v_four_beta_minus_x, Tsh, slope, run) rise rise_held.
  field_step (result_is_left Tsh, v_doubled_y, v_doubled_y, v_eight_y_fourth, Tsh, rise, eight_y_fourth) new_y
    new_y_held.
  (* The result, now that the point has been read. *)
  sep_apply (elements_make_a_jacobian reading x_limbs y_limbs z_limbs point). subst reading.
  sep_apply (value_can_be_written _ jacobian_type layout doubled_share doubled_point point
               (jacobian_words (x_limbs, y_limbs, z_limbs)) is_placed).
  rewrite empty_jacobian_is_its_elements.
  assert_PROP (field_compatible jacobian_type (DOT _x_numerator) doubled_point /\
               field_compatible jacobian_type (DOT _y_numerator) doubled_point /\
               field_compatible jacobian_type (DOT _z_denominator) doubled_point) as are_there by entailer!.
  destruct are_there as (new_x_there & new_y_there & new_z_there). Intros.
  copy_step (operand_apart Tsh, x_of doubled_point, v_doubled_x, doubled_share, new_x).
  copy_step (operand_apart Tsh, y_of doubled_point, v_doubled_y, doubled_share, new_y).
  copy_step (operand_apart Tsh, z_of doubled_point, v_doubled_z, doubled_share, new_z).
  Exists (new_x, new_y, new_z). rewrite jacobian_is_its_elements. cbn [fst snd].
  entailer!. exact (conj new_x_held (conj new_y_held new_z_held)).
Qed.
