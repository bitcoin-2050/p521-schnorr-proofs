(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The sums of two points in C, unchecked and checked, wherever the result is; and the equality of two points, which
   brings them to the same denominator as the sums do. Formulas add-2007-bl and madd-2007-bl, from src/point.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs PointSteps.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

(* The parts of the two structures are where the C looks for them. *)
Ltac common_is_there common :=
  let are_there := fresh "are_there" in
  assert_PROP (field_compatible common_type (DOT _first_z_squared) common /\
               field_compatible common_type (DOT _second_z_squared) common /\
               field_compatible common_type (DOT _first_x) common /\
               field_compatible common_type (DOT _second_x) common /\
               field_compatible common_type (DOT _first_y) common /\
               field_compatible common_type (DOT _second_y) common) as are_there by entailer!;
  destruct are_there as (? & ? & ? & ? & ? & ?).
Ltac terms_are_there terms :=
  let are_there := fresh "are_there" in
  assert_PROP (field_compatible terms_type (DOT _first_x) terms /\
               field_compatible terms_type (DOT _first_y) terms /\
               field_compatible terms_type (DOT _x_gap) terms /\
               field_compatible terms_type (DOT _twice_y_gap) terms /\
               field_compatible terms_type (DOT _four_gap_squared) terms) as are_there by entailer!;
  destruct are_there as (? & ? & ? & ? & ?).

Lemma body_bring_to_common_denominator :
  semax_body Vprog Gprog f_p521_bring_to_common_denominator bring_to_common_denominator_spec.
Proof.
  start_function. rename H into first_hold. rename H0 into second_hold.
  destruct first_limbs as [[x1_limbs y1_limbs] z1_limbs]. destruct first_numbers as [[x1 y1] z1].
  destruct second_limbs as [[x2_limbs y2_limbs] z2_limbs]. destruct second_numbers as [[x2 y2] z2].
  destruct first_hold as (x1_held & y1_held & z1_held). destruct second_hold as (x2_held & y2_held & z2_held).
  cbn [fst snd] in *.
  pose proof (holds_tight _ _ x1_held). pose proof (holds_tight _ _ y1_held). pose proof (holds_tight _ _ z1_held).
  pose proof (holds_tight _ _ x2_held). pose proof (holds_tight _ _ y2_held). pose proof (holds_tight _ _ z2_held).
  rewrite empty_common_is_its_elements, !jacobian_is_its_elements. cbn [fst snd]. fold field_element_type.
  common_is_there common. elements_are_there jacobian_type first. elements_are_there jacobian_type second. Intros.
  field_step (operand_apart first_share, common_part _first_z_squared common, z_of first, common_share, z1_limbs)
    first_square first_square_held.
  field_step (operand_apart second_share, common_part _second_z_squared common, z_of second, common_share, z2_limbs)
    second_square second_square_held.
  field_step (all_apart first_share common_share, common_part _first_x common, x_of first,
              common_part _second_z_squared common, common_share, x1_limbs, second_square) first_x first_x_held.
  field_step (all_apart second_share common_share, common_part _second_x common, x_of second,
              common_part _first_z_squared common, common_share, x2_limbs, first_square) second_x second_x_held.
  field_step (all_apart second_share common_share, v_z_cubed, z_of second, common_part _second_z_squared common, Tsh,
              z2_limbs, second_square) second_cube second_cube_held.
  field_step (all_apart first_share Tsh, common_part _first_y common, y_of first, v_z_cubed, common_share, y1_limbs,
              second_cube) first_y first_y_held.
  field_step (all_apart first_share common_share, v_z_cubed, z_of first, common_part _first_z_squared common, Tsh,
              z1_limbs, first_square) first_cube first_cube_held.
  field_step (all_apart second_share Tsh, common_part _second_y common, y_of second, v_z_cubed, common_share, y2_limbs,
              first_cube) second_y second_y_held.
  Exists first_square second_square first_x second_x first_y second_y.
  rewrite !jacobian_is_its_elements. cbn [fst snd]. unfold common_at. entailer!.
Qed.

Lemma body_finish_addition : semax_body Vprog Gprog f_p521_finish_addition finish_addition_spec.
Proof.
  start_function.
  rename H into first_x_held. rename H0 into first_y_held. rename H1 into x_gap_held. rename H2 into twice_y_gap_held.
  rename H3 into four_gap_squared_held.
  pose proof (holds_tight _ _ first_x_held). pose proof (holds_tight _ _ first_y_held).
  pose proof (holds_tight _ _ x_gap_held). pose proof (holds_tight _ _ twice_y_gap_held).
  pose proof (holds_tight _ _ four_gap_squared_held).
  unfold terms_at. fold field_element_type. terms_are_there terms.
  assert_PROP (field_compatible jacobian_type (DOT _x_numerator) sum /\
               field_compatible jacobian_type (DOT _y_numerator) sum) as are_there by entailer!.
  destruct are_there as [? ?]. Intros.
  field_step (all_apart terms_share terms_share, v_gap_cubed, terms_part _x_gap terms,
              terms_part _four_gap_squared terms, Tsh, x_gap, four_gap_squared) gap_cubed gap_cubed_held.
  field_step (all_apart terms_share terms_share, v_scaled_x, terms_part _first_x terms,
              terms_part _four_gap_squared terms, Tsh, first_x, four_gap_squared) scaled_x scaled_x_held.
  field_step (operand_apart Tsh, v_twice_scaled_x, v_scaled_x, Tsh, scaled_x) twice_scaled_x twice_scaled_x_held.
  field_step (operand_apart terms_share, v_sum_x, terms_part _twice_y_gap terms, Tsh, twice_y_gap)
    slope_squared slope_squared_held.
  field_step (result_is_left Tsh, v_sum_x, v_sum_x, v_gap_cubed, Tsh, slope_squared, gap_cubed)
    without_cube without_cube_held.
  field_step (result_is_left Tsh, v_sum_x, v_sum_x, v_twice_scaled_x, Tsh, without_cube, twice_scaled_x) sum_x
    sum_x_held.
  field_step (all_apart terms_share Tsh, v_twice_y_cube, terms_part _first_y terms, v_gap_cubed, Tsh, first_y,
    gap_cubed)
    y_cube y_cube_held.
  field_step (in_place, v_twice_y_cube, v_twice_y_cube, Tsh, y_cube) twice_y_cube twice_y_cube_held.
  field_step (all_apart Tsh Tsh, v_scaled_x_minus_sum_x, v_scaled_x, v_sum_x, Tsh, scaled_x, sum_x) run run_held.
  field_step (all_apart terms_share Tsh, v_sum_y, terms_part _twice_y_gap terms, v_scaled_x_minus_sum_x, Tsh,
    twice_y_gap,
              run) rise rise_held.
  field_step (result_is_left Tsh, v_sum_y, v_sum_y, v_twice_y_cube, Tsh, rise, twice_y_cube) sum_y sum_y_held.
  copy_step (operand_apart Tsh, x_of sum, v_sum_x, sum_share, sum_x).
  copy_step (operand_apart Tsh, y_of sum, v_sum_y, sum_share, sum_y).
  Exists sum_x sum_y. unfold terms_at. entailer!.
Qed.

Lemma body_jacobian_add_affine_unchecked :
  semax_body Vprog Gprog f_p521_jacobian_add_affine_unchecked jacobian_add_affine_unchecked_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold. rename H1 into other_limbs_hold.
  destruct limbs as [[x_limbs y_limbs] z_limbs]. destruct numbers as [[x y] z].
  destruct other_limbs as [other_x_limbs other_y_limbs]. destruct other_numbers as [other_x other_y].
  destruct limbs_hold as (x_held & y_held & z_held). destruct other_limbs_hold as [other_x_held other_y_held].
  cbn [fst snd] in x_held, y_held, z_held, other_x_held, other_y_held.
  pose proof (holds_tight _ _ x_held). pose proof (holds_tight _ _ y_held). pose proof (holds_tight _ _ z_held).
  pose proof (holds_tight _ _ other_x_held). pose proof (holds_tight _ _ other_y_held).
  pose proof (reading_share_alone_is_readable _ sum_share _ _ ltac:(assumption) is_placed) as is_readable.
  rewrite value_can_be_read by exact is_placed.
  rewrite jacobian_is_its_elements, affine_is_its_elements. cbn [fst snd].
  fold field_element_type terms_type. rewrite empty_terms_is_its_elements.
  elements_are_there jacobian_type point. elements_are_there affine_type other. terms_are_there v_terms.
  set (reading := reading_share_alone layout sum_share) in *. Intros.
  copy_step (operand_apart reading, terms_part _first_x v_terms, x_of point, Tsh, x_limbs).
  copy_step (operand_apart reading, terms_part _first_y v_terms, y_of point, Tsh, y_limbs).
  field_step (operand_apart reading, v_z_squared, z_of point, Tsh, z_limbs) z_squared z_squared_held.
  field_step (all_apart other_share Tsh, v_other_x, affine_x_of other, v_z_squared, Tsh, other_x_limbs, z_squared)
    second_x second_x_held.
  field_step (all_apart Tsh reading, terms_part _x_gap v_terms, v_other_x, x_of point, Tsh, second_x, x_limbs)
    x_gap x_gap_held.
  field_step (all_apart reading Tsh, v_z_cubed, z_of point, v_z_squared, Tsh, z_limbs, z_squared) z_cubed z_cubed_held.
  field_step (all_apart other_share Tsh, v_other_y, affine_y_of other, v_z_cubed, Tsh, other_y_limbs, z_cubed)
    second_y second_y_held.
  field_step (all_apart Tsh reading, terms_part _twice_y_gap v_terms, v_other_y, y_of point, Tsh, second_y, y_limbs)
    y_gap y_gap_held.
  field_step (in_place, terms_part _twice_y_gap v_terms, terms_part _twice_y_gap v_terms, Tsh, y_gap)
    twice_y_gap twice_y_gap_held.
  field_step (operand_apart Tsh, v_gap_squared, terms_part _x_gap v_terms, Tsh, x_gap) gap_squared gap_squared_held.
  field_step (operand_apart Tsh, terms_part _four_gap_squared v_terms, v_gap_squared, Tsh, gap_squared, 4)
    four_gap_squared four_gap_squared_held.
  (* The denominator. *)
  field_step (all_apart reading Tsh, v_sum_z, z_of point, terms_part _x_gap v_terms, Tsh, z_limbs, x_gap)
    z_plus_gap z_plus_gap_held.
  field_step (in_place, v_sum_z, v_sum_z, Tsh, z_plus_gap) sum_squared sum_squared_held.
  field_step (result_is_left Tsh, v_sum_z, v_sum_z, v_z_squared, Tsh, sum_squared, z_squared) without_z without_z_held.
  field_step (result_is_left Tsh, v_sum_z, v_sum_z, v_gap_squared, Tsh, without_z, gap_squared) sum_z sum_z_held.
  (* The result, now that the point has been read. *)
  sep_apply (elements_make_a_jacobian reading x_limbs y_limbs z_limbs point). subst reading.
  sep_apply (value_can_be_written _ jacobian_type layout sum_share sum point
               (jacobian_words (x_limbs, y_limbs, z_limbs)) is_placed).
  rewrite empty_jacobian_is_its_elements. elements_are_there jacobian_type sum. Intros.
  forward_call (sum, v_terms, sum_share, Tsh, x_limbs, y_limbs, x_gap, twice_y_gap, four_gap_squared, x, y,
                common_x other_x z - x, 2 * (common_y other_y z - y), 4 * (common_x other_x z - x) ^ 2).
  { unfold terms_at. cancel. }
  Intros sums. destruct sums as [sum_x sum_y]. cbn [fst snd] in *.
  name_held sum_x sum_x_held. name_held sum_y sum_y_held.
  copy_step (operand_apart Tsh, z_of sum, v_sum_z, sum_share, sum_z).
  sep_apply (terms_can_be_forgotten Tsh x_limbs y_limbs x_gap twice_y_gap four_gap_squared v_terms).
  Exists (sum_x, sum_y, sum_z). rewrite jacobian_is_its_elements, affine_is_its_elements. cbn [fst snd]. entailer!.
  exact (conj sum_x_held (conj sum_y_held sum_z_held)).
Qed.

Lemma body_jacobian_add_unchecked :
  semax_body Vprog Gprog f_p521_jacobian_add_unchecked jacobian_add_unchecked_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold. rename H1 into other_limbs_hold.
  pose proof (values_shares_are_readable _ _ sum_share _ _ _ _ _ ltac:(assumption) is_placed) as
    [left_readable right_readable].
  pose proof (placed_values_map _ _ jacobian_words _ _ _ _ _ _ is_placed) as words_placed.
  rewrite values_can_be_read by exact words_placed.
  set (left_reading := reading_share_of_left layout sum_share) in *.
  set (right_reading := reading_share_of_right layout sum_share) in *.
  fold field_element_type terms_type common_type. Intros.
  forward_call (v_common, point, other, Tsh, left_reading, right_reading, limbs, other_limbs, numbers, other_numbers).
  Intros parts. destruct parts as [[[[[z_squared other_z_squared] first_x] second_x] first_y] second_y].
  cbn [fst snd] in *.
  name_held z_squared z_squared_held. name_held other_z_squared other_z_squared_held.
  name_held first_x first_x_held. name_held second_x second_x_held.
  name_held first_y first_y_held. name_held second_y second_y_held.
  destruct limbs as [[x_limbs y_limbs] z_limbs]. destruct numbers as [[x y] z].
  destruct other_limbs as [[other_x_limbs other_y_limbs] other_z_limbs]. destruct other_numbers as
    [[other_x other_y] other_z].
  pose proof (proj2 (proj2 limbs_hold)) as z_held. pose proof (proj2 (proj2 other_limbs_hold)) as other_z_held.
  cbn [fst snd] in *. pose proof (holds_tight _ _ z_held). pose proof (holds_tight _ _ other_z_held).
  rewrite !jacobian_is_its_elements. rewrite empty_terms_is_its_elements. unfold common_at. cbn [fst snd].
  elements_are_there jacobian_type point. elements_are_there jacobian_type other.
  terms_are_there v_terms. common_is_there v_common. Intros.
  copy_step (operand_apart Tsh, terms_part _first_x v_terms, common_part _first_x v_common, Tsh, first_x).
  copy_step (operand_apart Tsh, terms_part _first_y v_terms, common_part _first_y v_common, Tsh, first_y).
  field_step (all_apart Tsh Tsh, terms_part _x_gap v_terms, common_part _second_x v_common,
              common_part _first_x v_common, Tsh, second_x, first_x) x_gap x_gap_held.
  field_step (all_apart Tsh Tsh, terms_part _twice_y_gap v_terms, common_part _second_y v_common,
              common_part _first_y v_common, Tsh, second_y, first_y) y_gap y_gap_held.
  field_step (in_place, terms_part _twice_y_gap v_terms, terms_part _twice_y_gap v_terms, Tsh, y_gap)
    twice_y_gap twice_y_gap_held.
  field_step (operand_apart Tsh, terms_part _four_gap_squared v_terms, terms_part _x_gap v_terms, Tsh, x_gap)
    twice_gap twice_gap_held.
  field_step (in_place, terms_part _four_gap_squared v_terms, terms_part _four_gap_squared v_terms, Tsh, twice_gap)
    four_gap_squared four_gap_squared_held.
  (* The denominator. *)
  field_step (all_apart left_reading right_reading, v_sum_z, z_of point, z_of other, Tsh, z_limbs, other_z_limbs)
    both_z both_z_held.
  field_step (in_place, v_sum_z, v_sum_z, Tsh, both_z) sum_squared sum_squared_held.
  field_step (result_is_left Tsh, v_sum_z, v_sum_z, common_part _first_z_squared v_common, Tsh, sum_squared, z_squared)
    without_z without_z_held.
  field_step (result_is_left Tsh, v_sum_z, v_sum_z, common_part _second_z_squared v_common, Tsh, without_z,
              other_z_squared) twice_product twice_product_held.
  field_step (result_is_left Tsh, v_sum_z, v_sum_z, terms_part _x_gap v_terms, Tsh, twice_product, x_gap)
    sum_z sum_z_held.
  (* The result, now that both points have been read. *)
  sep_apply (elements_make_a_jacobian left_reading x_limbs y_limbs z_limbs point).
  sep_apply (elements_make_a_jacobian right_reading other_x_limbs other_y_limbs other_z_limbs other).
  subst left_reading right_reading.
  sep_apply (values_can_be_written _ jacobian_type layout sum_share sum point other
               (jacobian_words (x_limbs, y_limbs, z_limbs))
               (jacobian_words (other_x_limbs, other_y_limbs, other_z_limbs)) words_placed).
  rewrite empty_jacobian_is_its_elements. elements_are_there jacobian_type sum. Intros.
  forward_call (sum, v_terms, sum_share, Tsh, first_x, first_y, x_gap, twice_y_gap, four_gap_squared,
                common_x x other_z, common_y y other_z, common_x other_x z - common_x x other_z,
                2 * (common_y other_y z - common_y y other_z), (2 * (common_x other_x z - common_x x other_z)) ^ 2).
  { unfold terms_at. cancel. }
  Intros sums. destruct sums as [sum_x sum_y]. cbn [fst snd] in *.
  name_held sum_x sum_x_held. name_held sum_y sum_y_held.
  copy_step (operand_apart Tsh, z_of sum, v_sum_z, sum_share, sum_z).
  sep_apply (terms_can_be_forgotten Tsh first_x first_y x_gap twice_y_gap four_gap_squared v_terms).
  pose proof (common_can_be_forgotten Tsh z_squared other_z_squared first_x second_x first_y second_y v_common)
    as common_forgotten.
  unfold common_at in common_forgotten. sep_apply common_forgotten.
  Exists (sum_x, sum_y, sum_z). rewrite jacobian_is_its_elements. cbn [fst snd]. entailer!.
  exact (conj sum_x_held (conj sum_y_held sum_z_held)).
Qed.

Lemma body_jacobian_add_checked :
  semax_body Vprog Gprog f_p521_jacobian_add_checked jacobian_add_checked_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold. rename H1 into other_limbs_hold.
  pose proof (values_shares_are_readable _ _ sum_share _ _ _ _ _ ltac:(assumption) is_placed) as
    [left_readable right_readable].
  pose proof (placed_values_map _ _ jacobian_words _ _ _ _ _ _ is_placed) as words_placed.
  pose proof (placed_left _ _ _ _ _ _ _ is_placed) as left_placed.
  pose proof (placed_right _ _ _ _ _ _ _ is_placed) as right_placed.
  pose proof (values_can_be_read _ jacobian_type layout sum_share sum point other (jacobian_words limbs)
                (jacobian_words other_limbs) words_placed) as reading.
  pose proof (derives_refl' _ _ (eq_sym reading)) as read_again.
  rewrite reading. clear reading. fold field_element_type terms_type common_type. Intros.
  forward_call (point, reading_share_of_left layout sum_share, limbs, numbers).
  forward_if (is_infinity numbers = false).
  { know_the_answer point_is_infinity. sep_apply read_again.
    sep_apply (right_alone_before _ jacobian_type _ sum_share _ _ _ _ _ words_placed). Intros.
    forward_call (placement_of_right layout, sum, other, sum_share, other_limbs, other_numbers).
    forward. Exists other_limbs. rewrite (sum_after_infinity _ _ point_is_infinity).
    sep_apply (right_alone_kept _ jacobian_type _ _ _ _ _ _ words_placed). entailer!. }
  { know_the_answer point_is_infinity. forward. entailer!. }
  Intros. rename H into point_is_finite.
  forward_call (other, reading_share_of_right layout sum_share, other_limbs, other_numbers).
  forward_if (is_infinity other_numbers = false).
  { know_the_answer other_is_infinity. sep_apply read_again.
    sep_apply (left_alone_before _ jacobian_type _ sum_share _ _ _ _ _ words_placed). Intros.
    forward_call (placement_of_left layout, sum, point, sum_share, limbs, numbers).
    forward. Exists limbs. rewrite (sum_before_infinity _ _ point_is_finite other_is_infinity).
    sep_apply (left_alone_kept _ jacobian_type _ _ _ _ _ _ words_placed). entailer!. }
  { know_the_answer other_is_infinity. forward. entailer!. }
  Intros. rename H into other_is_finite.
  forward_call (v_common, point, other, Tsh, reading_share_of_left layout sum_share,
                reading_share_of_right layout sum_share, limbs, other_limbs, numbers, other_numbers).
  Intros parts. destruct parts as [[[[[z_squared other_z_squared] first_x] second_x] first_y] second_y].
  cbn [fst snd] in *.
  name_held first_x first_x_held. name_held second_x second_x_held.
  name_held first_y first_y_held. name_held second_y second_y_held.
  pose proof (common_can_be_forgotten Tsh z_squared other_z_squared first_x second_x first_y second_y v_common)
    as common_forgotten.
  unfold common_at in *. common_is_there v_common. Intros.
  forward_call (common_part _first_x v_common, common_part _second_x v_common, Tsh, Tsh, first_x, second_x);
    finish_call.
  rewrite (holds_is_same _ _ _ _ first_x_held second_x_held). fold (have_same_x numbers other_numbers).
  forward_if (have_same_x numbers other_numbers = true).
  { know_the_answer x_is_same. sep_apply common_forgotten. sep_apply read_again. Intros.
    forward_call (layout, sum, point, other, sum_share, limbs, other_limbs, numbers, other_numbers).
    Intros result. forward. Exists result.
    rewrite (sum_of_other_x _ _ point_is_finite other_is_finite x_is_same). entailer!. }
  { know_the_answer x_is_same. forward. entailer!. }
  Intros. match goal with known : have_same_x _ _ = true |- _ => rename known into same_x end.
  forward_call (common_part _first_y v_common, common_part _second_y v_common, Tsh, Tsh, first_y, second_y);
    finish_call.
  rewrite (holds_is_same _ _ _ _ first_y_held second_y_held). fold (have_same_y numbers other_numbers).
  sep_apply common_forgotten. sep_apply read_again. Intros.
  forward_if (have_same_y numbers other_numbers = false).
  { know_the_answer y_is_same.
    sep_apply (left_alone_before _ jacobian_type _ sum_share _ _ _ _ _ words_placed). Intros.
    forward_call (placement_of_left layout, sum, point, sum_share, limbs, numbers).
    Intros result. forward. Exists result.
    rewrite (sum_of_equals _ _ point_is_finite other_is_finite same_x y_is_same).
    sep_apply (left_alone_kept _ jacobian_type _ _ _ _ _ _ words_placed). entailer!. }
  { know_the_answer y_is_same. forward. entailer!. }
  Intros. match goal with known : have_same_y _ _ = false |- _ => rename known into other_y end.
  rewrite values_can_be_read by exact words_placed.
  sep_apply (values_can_be_written _ jacobian_type layout sum_share sum point other _ _ words_placed). Intros.
  forward_call (sum, sum_share, gv).
  Exists (one_limbs, one_limbs, zero_limbs).
  rewrite (sum_of_opposites _ _ point_is_finite other_is_finite same_x other_y). entailer!.
  exact (conj one_holds (conj one_holds zero_holds)).
Qed.

Lemma body_jacobian_equals : semax_body Vprog Gprog f_p521_jacobian_equals jacobian_equals_spec.
Proof.
  start_function. rename H into left_holds. rename H0 into right_holds. fold field_element_type common_type.
  forward_call (left, left_share, left_limbs, left_numbers).
  forward_if (temp _t'2 (answer (is_infinity left_numbers || is_infinity right_numbers)%bool)).
  { know_the_answer left_is_infinity. forward. entailer!. }
  { know_the_answer left_is_infinity. forward_call (right, right_share, right_limbs, right_numbers).
    forward. entailer!. destruct (is_infinity right_numbers); reflexivity. }
  forward_if ((is_infinity left_numbers || is_infinity right_numbers)%bool = false).
  { know_the_answer one_is_infinity. forward. rewrite same_point_is, one_is_infinity. entailer!. }
  { know_the_answer one_is_infinity. forward. entailer!. }
  Intros. match goal with known : (_ || _)%bool = false |- _ => rename known into both_finite end.
  forward_call (v_common, left, right, Tsh, left_share, right_share, left_limbs, right_limbs, left_numbers,
    right_numbers).
  Intros parts. destruct parts as [[[[[left_z_squared right_z_squared] first_x] second_x] first_y] second_y].
  cbn [fst snd] in *.
  name_held first_x first_x_held. name_held second_x second_x_held.
  name_held first_y first_y_held. name_held second_y second_y_held.
  pose proof (common_can_be_forgotten Tsh left_z_squared right_z_squared first_x second_x first_y second_y v_common)
    as common_forgotten.
  unfold common_at in *. common_is_there v_common. Intros.
  forward_call (common_part _first_x v_common, common_part _second_x v_common, Tsh, Tsh, first_x, second_x);
    finish_call.
  rewrite (holds_is_same _ _ _ _ first_x_held second_x_held). fold (have_same_x left_numbers right_numbers).
  forward_if (temp _t'5 (answer (have_same_x left_numbers right_numbers && have_same_y left_numbers
    right_numbers)%bool)).
  { know_the_answer x_is_same.
    forward_call (common_part _first_y v_common, common_part _second_y v_common, Tsh, Tsh, first_y, second_y);
      finish_call.
    rewrite (holds_is_same _ _ _ _ first_y_held second_y_held). fold (have_same_y left_numbers right_numbers).
    forward. entailer!. destruct (have_same_y left_numbers right_numbers); reflexivity. }
  { know_the_answer x_is_same. forward. entailer!. }
  sep_apply common_forgotten. forward. rewrite same_point_is, both_finite. entailer!.
Qed.

Lemma body_jacobian_add_affine_checked :
  semax_body Vprog Gprog f_p521_jacobian_add_affine_checked jacobian_add_affine_checked_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_hold. rename H1 into other_limbs_hold.
  fold jacobian_type.
  forward_call (v_other_jacobian, other, Tsh, other_share, other_limbs, other_numbers, gv).
  set (other_with_z := (fst other_limbs, snd other_limbs, one_limbs)).
  assert (other_holds : jacobian_holds other_with_z (jacobian_of_affine other_numbers))
    by exact (conj (proj1 other_limbs_hold) (conj (proj2 other_limbs_hold) one_holds)).
  destruct layout as [point_share|]; cbn [placed_alone value_before kept_value] in *.
  - forward_call (all_apart point_share Tsh, sum, point, v_other_jacobian, sum_share, limbs, other_with_z, numbers,
                  jacobian_of_affine other_numbers, gv); cbn [placed_values values_before kept_values].
    { cancel. }
    { split; [assumption | auto]. }
    Intros result. Exists result. entailer!.
  - subst point.
    forward_call (result_is_left Tsh, sum, sum, v_other_jacobian, sum_share, limbs, other_with_z, numbers,
                  jacobian_of_affine other_numbers, gv); cbn [placed_values values_before kept_values].
    { cancel. }
    { split; [auto | reflexivity]. }
    Intros result. Exists result. entailer!.
Qed.
