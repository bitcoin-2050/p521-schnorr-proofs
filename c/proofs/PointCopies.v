(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The copies of points, onto another place or onto themselves; the constants of the curve, the opposites, and a point
   with three coordinates from one with two. From src/point.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs PointSteps.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Lemma body_affine_copy : semax_body Vprog Gprog f_p521_affine_copy affine_copy_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold.
  destruct limbs as [x_limbs y_limbs]. destruct limbs_hold as [x_held y_held]. cbn [fst snd] in x_held, y_held.
  rewrite affine_before_is_its_elements. cbn [fst snd].
  assert_PROP (field_compatible affine_type (DOT _x_coordinate) copy /\
               field_compatible affine_type (DOT _y_coordinate) copy /\
               field_compatible affine_type (DOT _x_coordinate) point /\
               field_compatible affine_type (DOT _y_coordinate) point) as are_there
    by (destruct layout; cbn [memory_before_alone placed_alone] in *; subst; entailer!).
  destruct are_there as (? & ? & ? & ?). Intros.
  copy_step (layout, affine_x_of copy, affine_x_of point, copy_share, x_limbs).
  copy_step (layout, affine_y_of copy, affine_y_of point, copy_share, y_limbs).
  rewrite affine_is_its_elements, kept_affine_is_its_elements. cbn [fst snd]. entailer!.
Qed.

Lemma body_jacobian_copy : semax_body Vprog Gprog f_p521_jacobian_copy jacobian_copy_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold.
  destruct limbs as [[x_limbs y_limbs] z_limbs]. destruct limbs_hold as (x_held & y_held & z_held).
  cbn [fst snd] in x_held, y_held, z_held.
  rewrite jacobian_before_is_its_elements. cbn [fst snd].
  assert_PROP (field_compatible jacobian_type (DOT _x_numerator) copy /\
               field_compatible jacobian_type (DOT _y_numerator) copy /\
               field_compatible jacobian_type (DOT _z_denominator) copy /\
               field_compatible jacobian_type (DOT _x_numerator) point /\
               field_compatible jacobian_type (DOT _y_numerator) point /\
               field_compatible jacobian_type (DOT _z_denominator) point) as are_there
    by (destruct layout; cbn [memory_before_alone placed_alone] in *; subst; entailer!).
  destruct are_there as (? & ? & ? & ? & ? & ?). Intros.
  copy_step (layout, x_of copy, x_of point, copy_share, x_limbs).
  copy_step (layout, y_of copy, y_of point, copy_share, y_limbs).
  copy_step (layout, z_of copy, z_of point, copy_share, z_limbs).
  rewrite jacobian_is_its_elements, kept_jacobian_is_its_elements. cbn [fst snd]. entailer!.
Qed.
Lemma body_affine_generator : semax_body Vprog Gprog f_p521_affine_generator affine_generator_spec.
Proof.
  start_function. rewrite empty_affine_is_its_elements. elements_are_there affine_type generator.
  unfold field_constant. Intros.
  copy_step (operand_apart Ers, affine_x_of generator, gv _P521_GENERATOR_X, sh, generator_x_limbs).
  { split; [auto | apply (holds_words _ _ (holds_itself _ generator_x_is_tight))]. }
  copy_step (operand_apart Ers, affine_y_of generator, gv _P521_GENERATOR_Y, sh, generator_y_limbs).
  { split; [auto | apply (holds_words _ _ (holds_itself _ generator_y_is_tight))]. }
  rewrite affine_is_its_elements. cbn [fst snd]. entailer!.
Qed.

Lemma body_jacobian_infinity : semax_body Vprog Gprog f_p521_jacobian_infinity jacobian_infinity_spec.
Proof.
  start_function. rewrite empty_jacobian_is_its_elements. elements_are_there jacobian_type infinity.
  pose proof one_holds. pose proof zero_holds.
  unfold field_constant. Intros.
  copy_step (operand_apart Ers, x_of infinity, gv _P521_FIELD_ONE, sh, one_limbs).
  copy_step (operand_apart Ers, y_of infinity, gv _P521_FIELD_ONE, sh, one_limbs).
  copy_step (operand_apart Ers, z_of infinity, gv _P521_FIELD_ZERO, sh, zero_limbs).
  rewrite jacobian_is_its_elements. cbn [fst snd]. entailer!.
Qed.

Lemma body_affine_to_jacobian : semax_body Vprog Gprog f_p521_affine_to_jacobian affine_to_jacobian_spec.
Proof.
  start_function. rename H into limbs_hold.
  destruct limbs as [x_limbs y_limbs]. destruct limbs_hold as [x_held y_held]. cbn [fst snd] in *.
  rewrite empty_jacobian_is_its_elements, affine_is_its_elements. cbn [fst snd].
  elements_are_there jacobian_type jacobian. elements_are_there affine_type affine.
  pose proof one_holds. unfold field_constant. Intros.
  copy_step (operand_apart affine_share, x_of jacobian, affine_x_of affine, jacobian_share, x_limbs).
  copy_step (operand_apart affine_share, y_of jacobian, affine_y_of affine, jacobian_share, y_limbs).
  copy_step (operand_apart Ers, z_of jacobian, gv _P521_FIELD_ONE, jacobian_share, one_limbs).
  rewrite jacobian_is_its_elements, affine_is_its_elements. cbn [fst snd]. entailer!.
Qed.

Lemma body_affine_negate : semax_body Vprog Gprog f_p521_affine_negate affine_negate_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold.
  destruct limbs as [x_limbs y_limbs]. destruct numbers as [x y]. destruct limbs_hold as [x_held y_held].
  cbn [fst snd] in x_held, y_held.
  rewrite affine_before_is_its_elements. cbn [fst snd].
  assert_PROP (field_compatible affine_type (DOT _x_coordinate) negated /\
               field_compatible affine_type (DOT _y_coordinate) negated /\
               field_compatible affine_type (DOT _x_coordinate) point /\
               field_compatible affine_type (DOT _y_coordinate) point) as are_there
    by (destruct layout; cbn [memory_before_alone placed_alone] in *; subst; entailer!).
  destruct are_there as (? & ? & ? & ?).
  pose proof zero_holds. pose proof (holds_tight _ _ y_held). Intros.
  copy_step (layout, affine_x_of negated, affine_x_of point, negated_share, x_limbs).
  field_step (layout, affine_y_of negated, affine_y_of point, negated_share, y_limbs, gv) opposite opposite_held.
  Exists (x_limbs, opposite).
  rewrite affine_is_its_elements, kept_affine_is_its_elements. cbn [fst snd]. entailer!.
  exact (conj x_held opposite_held).
Qed.

Lemma body_jacobian_negate : semax_body Vprog Gprog f_p521_jacobian_negate jacobian_negate_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold.
  forward_call (layout, negated, point, negated_share, limbs, numbers).
  destruct limbs as [[x_limbs y_limbs] z_limbs]. destruct numbers as [[x y] z].
  destruct limbs_hold as (x_held & y_held & z_held). cbn [fst snd] in x_held, y_held, z_held.
  rewrite jacobian_is_its_elements. cbn [fst snd]. elements_are_there jacobian_type negated.
  pose proof zero_holds. pose proof (holds_tight _ _ y_held). Intros.
  field_step (in_place, y_of negated, y_of negated, negated_share, y_limbs, gv) opposite opposite_held.
  Exists (x_limbs, opposite, z_limbs).
  rewrite jacobian_is_its_elements. cbn [fst snd]. entailer!.
  exact (conj x_held (conj opposite_held z_held)).
Qed.
