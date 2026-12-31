(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The formulas of the points with three coordinates, in whole numbers: `dbl-2001-b`, `add-2007-bl` and `madd-2007-bl`
   of the Explicit-Formulas Database. That they give the sum of the points is proved in Lean, on the same formulas. Here
   is how the functions of the field compute them: an element holds a number modulo p, and each function gives an
   element that holds the number its name says. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* ---- The formulas ---- *)

Definition doubled_slope (x z : Z) : Z := 3 * ((x - z ^ 2) * (x + z ^ 2)).
Definition doubled_x (x y z : Z) : Z := doubled_slope x z ^ 2 - 8 * (x * y ^ 2).
Definition doubled_y (x y z : Z) : Z :=
  doubled_slope x z * (4 * (x * y ^ 2) - doubled_x x y z) - 8 * (y ^ 2) ^ 2.
Definition doubled_z (y z : Z) : Z := (y + z) ^ 2 - y ^ 2 - z ^ 2.

(* A point with three coordinates, in whole numbers: they count modulo p. *)
Definition jacobian_numbers : Type := (Z * Z * Z)%type.
Definition affine_numbers : Type := (Z * Z)%type.

Definition doubled (point : jacobian_numbers) : jacobian_numbers :=
  let '(x, y, z) := point in (doubled_x x y z, doubled_y x y z, doubled_z y z).

(* The numerators of a point, brought to the denominator it shares with another one. *)
Definition common_x (x other_z : Z) : Z := x * other_z ^ 2.
Definition common_y (y other_z : Z) : Z := y * (other_z * other_z ^ 2).

(* The last steps of both sums, from the coordinates brought to the same denominator. *)
Definition finished_x (first_x x_gap twice_y_gap four_gap_squared : Z) : Z :=
  twice_y_gap ^ 2 - x_gap * four_gap_squared - 2 * (first_x * four_gap_squared).
Definition finished_y (first_x first_y x_gap twice_y_gap four_gap_squared : Z) : Z :=
  twice_y_gap * (first_x * four_gap_squared - finished_x first_x x_gap twice_y_gap four_gap_squared)
  - 2 * (first_y * (x_gap * four_gap_squared)).

(* The sum of two points that are neither equal, nor opposite, nor infinity. *)
Definition unchecked_sum (first second : jacobian_numbers) : jacobian_numbers :=
  let '(x1, y1, z1) := first in
  let '(x2, y2, z2) := second in
  let first_x := common_x x1 z2 in
  let first_y := common_y y1 z2 in
  let x_gap := common_x x2 z1 - first_x in
  let twice_y_gap := 2 * (common_y y2 z1 - first_y) in
  let four_gap_squared := (2 * x_gap) ^ 2 in
  (finished_x first_x x_gap twice_y_gap four_gap_squared,
   finished_y first_x first_y x_gap twice_y_gap four_gap_squared,
   ((z1 + z2) ^ 2 - z1 ^ 2 - z2 ^ 2) * x_gap).

(* The same sum when the second point has two coordinates. *)
Definition unchecked_sum_with_affine (first : jacobian_numbers) (second : affine_numbers) : jacobian_numbers :=
  let '(x1, y1, z1) := first in
  let '(x2, y2) := second in
  let x_gap := common_x x2 z1 - x1 in
  let twice_y_gap := 2 * (common_y y2 z1 - y1) in
  let four_gap_squared := 4 * x_gap ^ 2 in
  (finished_x x1 x_gap twice_y_gap four_gap_squared,
   finished_y x1 y1 x_gap twice_y_gap four_gap_squared,
   (z1 + x_gap) ^ 2 - z1 ^ 2 - x_gap ^ 2).

(* ---- Questions on numbers modulo p ---- *)

Definition is_zero (number : Z) : bool := number mod field_prime =? 0.
Definition is_odd (number : Z) : bool := number mod field_prime mod 2 =? 1.
Definition is_same (left right : Z) : bool := left mod field_prime =? right mod field_prime.

Definition is_infinity (point : jacobian_numbers) : bool := let '(_, _, z) := point in is_zero z.

(* Whether a point with three coordinates is this point with two. *)
Definition is_affine_point (point : jacobian_numbers) (affine : affine_numbers) : bool :=
  let '(x, y, z) := point in
  let '(affine_x, affine_y) := affine in
  negb (is_zero z) && is_same x (common_x affine_x z) && is_same y (common_y affine_y z).

(* Whether two points are equal, and not infinity. *)
Definition is_same_point (left right : jacobian_numbers) : bool :=
  let '(x1, y1, z1) := left in
  let '(x2, y2, z2) := right in
  negb (is_zero z1) && negb (is_zero z2) &&
  is_same (common_x x1 z2) (common_x x2 z1) && is_same (common_y y1 z2) (common_y y2 z1).

(* The sum of any two points. *)
Definition checked_sum (first second : jacobian_numbers) : jacobian_numbers :=
  let '(x1, y1, z1) := first in
  let '(x2, y2, z2) := second in
  if is_zero z1 then second
  else if is_zero z2 then first
  else if negb (is_same (common_x x1 z2) (common_x x2 z1)) then unchecked_sum first second
  else if is_same (common_y y1 z2) (common_y y2 z1) then doubled first
  else (1, 1, 0).

(* ---- The five cases of the sum of any two points, as the C tells them apart ---- *)

Definition have_same_x (first second : jacobian_numbers) : bool :=
  is_same (common_x (fst (fst first)) (snd second)) (common_x (fst (fst second)) (snd first)).
Definition have_same_y (first second : jacobian_numbers) : bool :=
  is_same (common_y (snd (fst first)) (snd second)) (common_y (snd (fst second)) (snd first)).

Lemma sum_after_infinity : forall first second, is_infinity first = true -> checked_sum first second = second.
Proof. intros [[x1 y1] z1] [[x2 y2] z2] is_infinite. cbn in *. now rewrite is_infinite. Qed.

Lemma sum_before_infinity : forall first second,
  is_infinity first = false -> is_infinity second = true -> checked_sum first second = first.
Proof. intros [[x1 y1] z1] [[x2 y2] z2] is_finite is_infinite. cbn in *. now rewrite is_finite, is_infinite. Qed.

Lemma sum_of_other_x : forall first second,
  is_infinity first = false -> is_infinity second = false -> have_same_x first second = false ->
  checked_sum first second = unchecked_sum first second.
Proof.
  intros [[x1 y1] z1] [[x2 y2] z2] first_finite second_finite other_x.
  unfold checked_sum, have_same_x, is_infinity in *. cbn [fst snd] in *.
  now rewrite first_finite, second_finite, other_x.
Qed.

Lemma sum_of_equals : forall first second,
  is_infinity first = false -> is_infinity second = false -> have_same_x first second = true ->
  have_same_y first second = true -> checked_sum first second = doubled first.
Proof.
  intros [[x1 y1] z1] [[x2 y2] z2] first_finite second_finite same_x same_y.
  unfold checked_sum, have_same_x, have_same_y, is_infinity in *. cbn [fst snd] in *.
  now rewrite first_finite, second_finite, same_x, same_y.
Qed.

Lemma sum_of_opposites : forall first second,
  is_infinity first = false -> is_infinity second = false -> have_same_x first second = true ->
  have_same_y first second = false -> checked_sum first second = (1, 1, 0).
Proof.
  intros [[x1 y1] z1] [[x2 y2] z2] first_finite second_finite same_x other_y.
  unfold checked_sum, have_same_x, have_same_y, is_infinity in *. cbn [fst snd] in *.
  now rewrite first_finite, second_finite, same_x, other_y.
Qed.

Lemma same_point_is : forall left right,
  is_same_point left right =
  negb (is_infinity left || is_infinity right) && (have_same_x left right && have_same_y left right).
Proof.
  intros [[x1 y1] z1] [[x2 y2] z2]. unfold is_same_point, is_infinity, have_same_x, have_same_y. cbn [fst snd].
  destruct (is_zero z1), (is_zero z2); reflexivity.
Qed.

Definition jacobian_of_affine (point : affine_numbers) : jacobian_numbers := (fst point, snd point, 1).

(* ---- The curve: the limbs of its constants, as the library writes them ---- *)

Definition one_limbs : list Z := [1; 0; 0; 0; 0; 0; 0; 0; 0].
Definition curve_b_limbs : list Z :=
  [0x3451fd46b503f00; 0x0f7e20f4b0d3c7b; 0x00bd3bb1bf07357; 0x147b1fa4dec594b; 0x18ef109e1561939;
   0x26cc57cee2d2264; 0x0540eea2da725b9; 0x2687e4a688682da; 0x051953eb9618e1c].
Definition generator_x_limbs : list Z :=
  [0x17e7e31c2e5bd66; 0x22cf0615a90a6fe; 0x0127a2ffa8de334; 0x1dfbf9d64a3f877; 0x06b4d3dbaa14b5e;
   0x14fed487e0a2bd8; 0x15b4429c6481390; 0x3a73678fb2d988e; 0x0c6858e06b70404].
Definition generator_y_limbs : list Z :=
  [0x0be94769fd16650; 0x31c21a89cb09022; 0x39013fad0761353; 0x2657bd099031542; 0x3273e662c97ee72;
   0x1e6d11a05ebef45; 0x3d1bd998f544495; 0x3001172297ed0b1; 0x11839296a789a3b].

(* x^3 - 3x + b, the square of y for a point with this x. *)
Definition curve_right_side (x : Z) : Z := x ^ 2 * x - 3 * x + limbs_value curve_b_limbs.

Definition is_on_curve (point : affine_numbers) : bool := is_same (snd point ^ 2) (curve_right_side (fst point)).

(* The y of this parity for this x: the root is a power, since p is 3 modulo 4. *)
Definition y_of_parity (x : Z) (y_is_odd : bool) : option Z :=
  let root := curve_right_side x ^ square_root_exponent in
  if is_same (root ^ 2) (curve_right_side x) then
    let y := if Bool.eqb (is_odd root) y_is_odd then root else 0 - root in
    if Bool.eqb (is_odd y) y_is_odd then Some y else None
  else None.

(* ---- What an element holds ---- *)

Definition holds (limbs : list Z) (number : Z) : Prop :=
  is_tight limbs /\ is_congruent field_prime (limbs_value limbs) number.

Lemma congruent_plus : forall modulus a b c d,
  is_congruent modulus a b -> is_congruent modulus c d -> is_congruent modulus (a + c) (b + d).
Proof.
  unfold is_congruent. intros modulus a b c d same_first same_second.
  rewrite Zplus_mod, same_first, same_second, <- Zplus_mod. reflexivity.
Qed.

Lemma congruent_minus : forall modulus a b c d,
  is_congruent modulus a b -> is_congruent modulus c d -> is_congruent modulus (a - c) (b - d).
Proof.
  unfold is_congruent. intros modulus a b c d same_first same_second.
  rewrite Zminus_mod, same_first, same_second, <- Zminus_mod. reflexivity.
Qed.

Lemma congruent_mult : forall modulus a b c d,
  is_congruent modulus a b -> is_congruent modulus c d -> is_congruent modulus (a * c) (b * d).
Proof.
  unfold is_congruent. intros modulus a b c d same_first same_second.
  rewrite Zmult_mod, same_first, same_second, <- Zmult_mod. reflexivity.
Qed.

Lemma holds_tight : forall limbs number, holds limbs number -> is_tight limbs.
Proof. intros limbs number [is_tight_element _]. exact is_tight_element. Qed.

Lemma holds_itself : forall limbs, is_tight limbs -> holds limbs (limbs_value limbs).
Proof. intros limbs is_tight_element. split; [exact is_tight_element | reflexivity]. Qed.

(* The number an element holds, written another way. *)
Lemma holds_same : forall limbs first second, holds limbs first -> first = second -> holds limbs second.
Proof. intros limbs first second is_held same. subst. exact is_held. Qed.

Lemma holds_sum : forall left right result x y,
  holds left x -> holds right y -> is_field_sum left right result -> holds result (x + y).
Proof.
  intros left right result x y [_ left_is] [_ right_is] [result_tight is_sum]. split; [exact result_tight|].
  eapply eq_trans; [exact is_sum | exact (congruent_plus _ _ _ _ _ left_is right_is)].
Qed.

Lemma holds_product : forall left right result x y,
  holds left x -> holds right y -> is_field_product left right result -> holds result (x * y).
Proof.
  intros left right result x y [_ left_is] [_ right_is] [result_tight is_product]. split; [exact result_tight|].
  eapply eq_trans; [exact is_product | exact (congruent_mult _ _ _ _ _ left_is right_is)].
Qed.

Lemma holds_difference : forall left right result x y,
  holds left x -> holds right y -> is_field_difference left right result -> holds result (x - y).
Proof.
  intros left right result x y [_ left_is] [_ right_is] [result_tight is_difference]. split; [exact result_tight|].
  replace (limbs_value result) with (limbs_value result + limbs_value right - limbs_value right) by ring.
  apply congruent_minus; [|exact right_is]. eapply eq_trans; [exact is_difference | exact left_is].
Qed.

Lemma holds_multiple : forall factor element result x,
  holds element x -> is_field_multiple factor element result -> holds result (factor * x).
Proof.
  intros factor element result x [_ element_is] [result_tight is_multiple]. split; [exact result_tight|].
  eapply eq_trans; [exact is_multiple | exact (congruent_mult _ _ _ _ _ eq_refl element_is)].
Qed.

Lemma congruent_power : forall modulus a b exponent, 0 <= exponent ->
  is_congruent modulus a b -> is_congruent modulus (a ^ exponent) (b ^ exponent).
Proof.
  intros modulus a b exponent is_natural same. revert exponent is_natural.
  apply natlike_ind; [reflexivity|]. intros exponent is_natural same_power.
  rewrite !Z.pow_succ_r by exact is_natural. now apply congruent_mult.
Qed.

Lemma holds_power : forall exponent element result x, 0 <= exponent ->
  holds element x -> is_field_power exponent element result -> holds result (x ^ exponent).
Proof.
  intros exponent element result x is_natural [_ element_is] [result_tight is_power]. split; [exact result_tight|].
  eapply eq_trans; [exact is_power | now apply congruent_power].
Qed.

(* ---- What the questions on elements say of the numbers they hold ---- *)

Lemma holds_is_zero : forall limbs number, holds limbs number ->
  (limbs_value limbs mod field_prime =? 0) = is_zero number.
Proof. intros limbs number [_ same]. unfold is_zero. now rewrite <- same. Qed.

Lemma holds_is_odd : forall limbs number, holds limbs number ->
  (limbs_value limbs mod field_prime mod 2 =? 1) = is_odd number.
Proof. intros limbs number [_ same]. unfold is_odd. now rewrite <- same. Qed.

Lemma holds_is_same : forall left right x y, holds left x -> holds right y ->
  (limbs_value left mod field_prime =? limbs_value right mod field_prime) = is_same x y.
Proof. intros left right x y [_ left_is] [_ right_is]. unfold is_same. now rewrite <- left_is, <- right_is. Qed.

(* ---- The constants are tight elements ---- *)

Ltac nine_limbs_fit :=
  split; [reflexivity|]; intros place is_place;
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/ place = 7 \/
          place = 8) as cases by (unfold limb_count in is_place; lia);
  destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; vm_compute; split; congruence.

Lemma one_is_tight : is_tight one_limbs.
Proof. nine_limbs_fit. Qed.
Lemma curve_b_is_tight : is_tight curve_b_limbs.
Proof. nine_limbs_fit. Qed.
Lemma generator_x_is_tight : is_tight generator_x_limbs.
Proof. nine_limbs_fit. Qed.
Lemma generator_y_is_tight : is_tight generator_y_limbs.
Proof. nine_limbs_fit. Qed.

Lemma one_holds : holds one_limbs 1.
Proof. split; [exact one_is_tight | reflexivity]. Qed.
