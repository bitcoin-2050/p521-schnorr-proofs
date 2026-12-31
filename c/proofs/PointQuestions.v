(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The equation of the curve and the questions on points: is it on the curve, is it infinity, are two of them equal,
   and which y goes with an x. From src/curve.h and src/point.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs PointSteps.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Lemma body_curve_right_side : semax_body Vprog Gprog f_p521_curve_right_side curve_right_side_spec.
Proof.
  start_function. rename H into x_held.
  pose proof (holds_tight _ _ x_held). pose proof (holds_itself _ curve_b_is_tight) as b_held.
  pose proof curve_b_is_tight. unfold field_constant. fold field_element_type.
  field_step (operand_apart x_share, v_x_cubed, x_coordinate, Tsh, limbs) x_squared x_squared_held.
  field_step (result_is_left x_share, v_x_cubed, v_x_cubed, x_coordinate, Tsh, x_squared, limbs) x_cubed x_cubed_held.
  field_step (operand_apart x_share, v_three_x, x_coordinate, Tsh, limbs, 3) three_x three_x_held.
  field_step (result_is_left Tsh, v_x_cubed, v_x_cubed, v_three_x, Tsh, x_cubed, three_x) without_b without_b_held.
  field_step (all_apart Tsh Ers, right_side, v_x_cubed, gv _P521_CURVE_B, right_side_share, without_b, curve_b_limbs)
    result result_held.
  Exists result. entailer!.
Qed.

Lemma body_jacobian_is_infinity :
  semax_body Vprog Gprog f_p521_jacobian_is_infinity jacobian_is_infinity_spec.
Proof.
  start_function. rename H into limbs_hold.
  destruct limbs as [[x_limbs y_limbs] z_limbs]. destruct numbers as [[x y] z].
  destruct limbs_hold as (x_held & y_held & z_held). cbn [fst snd] in x_held, y_held, z_held.
  rewrite jacobian_is_its_elements. cbn [fst snd]. elements_are_there jacobian_type point.
  pose proof (holds_tight _ _ z_held). Intros.
  forward_call (z_of point, sh, z_limbs).
  rewrite (holds_is_zero _ _ z_held).
  forward. rewrite jacobian_is_its_elements. cbn [fst snd is_infinity]. entailer!.
Qed.

Lemma body_affine_is_on_curve : semax_body Vprog Gprog f_p521_affine_is_on_curve affine_is_on_curve_spec.
Proof.
  start_function. rename H into limbs_hold.
  destruct limbs as [x_limbs y_limbs]. destruct numbers as [x y]. destruct limbs_hold as [x_held y_held].
  cbn [fst snd] in x_held, y_held.
  rewrite affine_is_its_elements. cbn [fst snd]. elements_are_there affine_type point.
  pose proof (holds_tight _ _ x_held). pose proof (holds_tight _ _ y_held). fold field_element_type. Intros.
  field_step (operand_apart sh, v_y_squared, affine_y_of point, Tsh, y_limbs) y_squared y_squared_held.
  forward_call (v_right_side, affine_x_of point, Tsh, sh, x_limbs, x, gv); finish_call.
  Intros right_side. name_held right_side right_side_held.
  forward_call (v_y_squared, v_right_side, Tsh, Tsh, y_squared, right_side).
  rewrite (holds_is_same _ _ _ _ y_squared_held right_side_held).
  forward. rewrite affine_is_its_elements. cbn [fst snd is_on_curve]. entailer!.
Qed.

Lemma body_jacobian_equals_affine :
  semax_body Vprog Gprog f_p521_jacobian_equals_affine jacobian_equals_affine_spec.
Proof.
  start_function. rename H into limbs_hold. rename H0 into other_limbs_hold.
  destruct limbs as [[x_limbs y_limbs] z_limbs]. destruct numbers as [[x y] z].
  destruct other_limbs as [other_x_limbs other_y_limbs]. destruct other_numbers as [other_x other_y].
  forward_call (point, point_share, (x_limbs, y_limbs, z_limbs), (x, y, z)). cbn [is_infinity].
  forward_if (is_zero z = false).
  { know_the_answer z_is_zero. forward. cbn [is_affine_point]. rewrite z_is_zero. entailer!. }
  { know_the_answer z_is_zero. forward. entailer!. }
  Intros. rename H into z_is_not_zero.
  destruct limbs_hold as (x_held & y_held & z_held). destruct other_limbs_hold as [other_x_held other_y_held].
  cbn [fst snd] in x_held, y_held, z_held, other_x_held, other_y_held.
  pose proof (holds_tight _ _ x_held). pose proof (holds_tight _ _ y_held). pose proof (holds_tight _ _ z_held).
  pose proof (holds_tight _ _ other_x_held). pose proof (holds_tight _ _ other_y_held).
  rewrite jacobian_is_its_elements, affine_is_its_elements. cbn [fst snd]. fold field_element_type.
  elements_are_there jacobian_type point. elements_are_there affine_type affine. Intros.
  field_step (operand_apart point_share, v_z_squared, z_of point, Tsh, z_limbs) z_squared z_squared_held.
  field_step (all_apart affine_share Tsh, v_scaled_x, affine_x_of affine, v_z_squared, Tsh, other_x_limbs, z_squared)
    scaled_x scaled_x_held.
  forward_call (x_of point, v_scaled_x, point_share, Tsh, x_limbs, scaled_x); finish_call.
  rewrite (holds_is_same _ _ _ _ x_held scaled_x_held).
  forward_if (is_same x (other_x * z ^ 2) = true).
  { know_the_answer x_is_same. forward. rewrite jacobian_is_its_elements, affine_is_its_elements.
    cbn [fst snd is_affine_point]. unfold common_x. rewrite z_is_not_zero, x_is_same. entailer!. }
  { know_the_answer x_is_same. forward. entailer!. }
  Intros. rename H11 into x_is_same.
  field_step (all_apart Tsh point_share, v_z_cubed, v_z_squared, z_of point, Tsh, z_squared, z_limbs) z_cubed
    z_cubed_held.
  field_step (all_apart affine_share Tsh, v_scaled_y, affine_y_of affine, v_z_cubed, Tsh, other_y_limbs, z_cubed)
    scaled_y scaled_y_held.
  forward_call (y_of point, v_scaled_y, point_share, Tsh, y_limbs, scaled_y); finish_call.
  rewrite (holds_is_same _ _ _ _ y_held scaled_y_held).
  replace (other_y * (z ^ 2 * z)) with (common_y other_y z) by (unfold common_y; ring).
  forward. rewrite jacobian_is_its_elements, affine_is_its_elements.
  cbn [fst snd is_affine_point]. unfold common_x. rewrite z_is_not_zero, x_is_same. entailer!.
Qed.

Lemma root_found : forall element root number,
  holds element number -> is_field_power square_root_exponent element root ->
  is_congruent field_prime (limbs_value root ^ 2) (limbs_value element) ->
  holds root (number ^ square_root_exponent) /\ is_same ((number ^ square_root_exponent) ^ 2) number = true.
Proof.
  intros element root number is_held is_power is_root.
  assert (root_held : holds root (number ^ square_root_exponent))
    by (apply (holds_power _ element); [vm_compute; discriminate | exact is_held | exact is_power]).
  split; [exact root_held|]. unfold is_same. apply Z.eqb_eq.
  rewrite <- (congruent_power _ _ _ 2 ltac:(lia) (proj2 root_held)), <- (proj2 is_held). exact is_root.
Qed.

Lemma root_missing : forall element number, holds element number ->
  ~ is_congruent field_prime ((limbs_value element ^ square_root_exponent) ^ 2) (limbs_value element) ->
  is_same ((number ^ square_root_exponent) ^ 2) number = false.
Proof.
  intros element number is_held is_not_root. apply Z.eqb_neq. intros is_root. apply is_not_root.
  unfold is_congruent. rewrite (proj2 is_held), <- is_root.
  apply congruent_power; [lia|]. apply congruent_power; [vm_compute; discriminate | exact (proj2 is_held)].
Qed.

Local Opaque square_root_exponent curve_right_side.

Lemma no_y_without_root : forall x y_is_odd,
  is_same ((curve_right_side x ^ square_root_exponent) ^ 2) (curve_right_side x) = false ->
  y_of_parity x y_is_odd = None.
Proof. intros x y_is_odd no_root. unfold y_of_parity. now rewrite no_root. Qed.

(* The root, or its opposite when it does not have the parity asked for. *)
Definition y_candidate (x : Z) (y_is_odd : bool) : Z :=
  let root := curve_right_side x ^ square_root_exponent in
  if Bool.eqb (is_odd root) y_is_odd then root else 0 - root.

Lemma y_is_the_candidate : forall x y_is_odd,
  is_same ((curve_right_side x ^ square_root_exponent) ^ 2) (curve_right_side x) = true ->
  y_of_parity x y_is_odd =
  if Bool.eqb (is_odd (y_candidate x y_is_odd)) y_is_odd then Some (y_candidate x y_is_odd) else None.
Proof. intros x y_is_odd is_root. unfold y_of_parity. now rewrite is_root. Qed.

(* Two answers of the C that are compared. *)
Lemma answers_differ : forall first second : bool,
  Int.repr (if first then 1 else 0) <> Int.repr (if second then 1 else 0) -> Bool.eqb first second = false.
Proof. intros [] [] differ; try reflexivity; now elim differ. Qed.

Lemma answers_agree : forall first second : bool,
  Int.repr (if first then 1 else 0) = Int.repr (if second then 1 else 0) -> Bool.eqb first second = true.
Proof. intros [] [] agree; try reflexivity; discriminate agree. Qed.

Lemma candidate_is_root : forall x y_is_odd,
  Bool.eqb (is_odd (curve_right_side x ^ square_root_exponent)) y_is_odd = true ->
  y_candidate x y_is_odd = curve_right_side x ^ square_root_exponent.
Proof. intros x y_is_odd has_parity. unfold y_candidate. now rewrite has_parity. Qed.

Lemma candidate_is_opposite : forall x y_is_odd,
  Bool.eqb (is_odd (curve_right_side x ^ square_root_exponent)) y_is_odd = false ->
  y_candidate x y_is_odd = 0 - curve_right_side x ^ square_root_exponent.
Proof. intros x y_is_odd other_parity. unfold y_candidate. now rewrite other_parity. Qed.

Local Opaque y_of_parity y_candidate.

Lemma body_affine_from_x_and_parity :
  semax_body Vprog Gprog f_p521_affine_from_x_and_parity affine_from_x_and_parity_spec.
Proof.
  start_function. rename H into x_held. fold field_element_type.
  forward_call (v_y_squared, x_coordinate, Tsh, x_share, limbs, x, gv).
  Intros right_side. name_held right_side right_side_held.
  forward_call (v_y_coordinate, v_y_squared, Tsh, Tsh, right_side).
  Intros found_and_root. destruct found_and_root as [found root]. cbn [fst snd] in *.
  forward_if (found = true).
  { know_the_answer is_found. forward. Exists zero_limbs.
    rewrite (no_y_without_root x y_is_odd (root_missing _ _ right_side_held H0)). entailer!. }
  { know_the_answer is_found. forward. entailer!. }
  Intros. subst found. destruct H0 as [is_power is_root].
  destruct (root_found _ _ _ right_side_held is_power is_root) as [root_held root_is_same].
  pose proof (y_is_the_candidate x y_is_odd root_is_same) as y_is. pose proof (holds_tight _ _ root_held).
  pose proof zero_holds.
  forward_call (v_y_coordinate, Tsh, root). rewrite (holds_is_odd _ _ root_held).
  forward_if (EX y_limbs : list Z,
    PROP (holds y_limbs (y_candidate x y_is_odd))
    LOCAL (lvar _y_coordinate field_element_type v_y_coordinate; lvar _y_squared field_element_type v_y_squared;
           gvars gv; temp _point point; temp _x_coordinate x_coordinate; temp _y_is_odd (answer y_is_odd))
    SEP (element_at Tsh y_limbs v_y_coordinate; element_at Tsh right_side v_y_squared;
         element_at x_share limbs x_coordinate; field_constant gv _P521_CURVE_B curve_b_limbs;
         data_at_ point_share affine_type point; field_constant gv _P521_FIELD_ZERO zero_limbs))%assert.
  { match goal with differ : _ <> _ |- _ => apply answers_differ in differ as other_parity end.
    field_step (in_place, v_y_coordinate, v_y_coordinate, Tsh, root, gv) opposite opposite_held.
    Exists opposite. rewrite (candidate_is_opposite x y_is_odd other_parity). entailer!. }
  { match goal with agree : _ = Int.repr (if y_is_odd then 1 else 0) |- _ =>
      apply answers_agree in agree as has_parity end.
    forward. Exists root. rewrite (candidate_is_root x y_is_odd has_parity). entailer!. }
  Intros y_limbs. name_held y_limbs y_held.
  forward_call (v_y_coordinate, Tsh, y_limbs). rewrite (holds_is_odd _ _ y_held).
  forward_if (Bool.eqb (is_odd (y_candidate x y_is_odd)) y_is_odd = true).
  { match goal with differ : _ <> _ |- _ => apply answers_differ in differ as other_parity end.
    rewrite other_parity in y_is. forward. Exists zero_limbs. rewrite y_is. entailer!. }
  { match goal with agree : _ = Int.repr (if y_is_odd then 1 else 0) |- _ =>
      apply answers_agree in agree as has_parity end.
    forward. entailer!. }
  Intros. match goal with known : Bool.eqb _ _ = true |- _ => rewrite known in y_is end.
  rewrite empty_affine_is_its_elements. elements_are_there affine_type point. Intros.
  copy_step (operand_apart x_share, affine_x_of point, x_coordinate, point_share, limbs).
  copy_step (operand_apart Tsh, affine_y_of point, v_y_coordinate, point_share, y_limbs).
  forward. Exists y_limbs. rewrite y_is, affine_is_its_elements. cbn [fst snd]. entailer!.
Qed.
