(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What the tables of a verification must be, as a test on numbers: the odd multiples of G, 2^256 G and 2^512 G. That a
   table which passes it holds these multiples is proved in Lean, on the same test. Here is also a quick way to compute
   the test, and that it gives the same answer. *)

From Stdlib Require Import List ZArith Lia Bool.
From P521SchnorrC Require Import Specification PointFormulas MultiplicationFormulas.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* ---- The test ---- *)

(* Each point is the one before it and `step`. *)
Fixpoint are_spaced (step : jacobian_numbers) (before : affine_numbers) (others : list affine_numbers) : bool :=
  match others with
  | [] => true
  | next :: rest => is_affine_point (unchecked_sum (jacobian_of_affine before) step) next && are_spaced step next rest
  end.

(* `count` points, the odd multiples of the first one. *)
Definition are_odd_multiples (count : nat) (table : list affine_numbers) : bool :=
  match table with
  | [] => false
  | first :: others =>
    Nat.eqb (length others + 1) count && are_spaced (doubled (jacobian_of_affine first)) first others
  end.

Fixpoint doubled_times (count : nat) (point : jacobian_numbers) : jacobian_numbers :=
  match count with O => point | S before => doubled (doubled_times before point) end.

(* The base of a table is 2^256 times the base of the one before. *)
Definition is_next_base (table next : list affine_numbers) : bool :=
  is_affine_point (doubled_times 256 (jacobian_of_affine (entry_at (0, 0) table 0))) (entry_at (0, 0) next 0).

Definition generator_numbers : affine_numbers := (limbs_value generator_x_limbs, limbs_value generator_y_limbs).

Definition are_tables (tables : list (list affine_numbers)) : bool :=
  match tables with
  | [lowest; middle; top] =>
    is_affine_point (jacobian_of_affine generator_numbers) (entry_at (0, 0) lowest 0) && is_next_base lowest middle &&
    is_next_base middle top && are_odd_multiples 256 lowest && are_odd_multiples 256 middle && are_odd_multiples 8 top
  | _ => false
  end.

(* ---- The same numbers modulo p, kept short ---- *)

(* The bits from 521 up come back at the bottom: 2^521 is 1 modulo p. *)
Definition shortened (number : Z) : Z := Z.land number (Z.ones 521) + Z.shiftr number 521.

Lemma shortened_is : forall number, is_congruent field_prime (shortened number) number.
Proof.
  intros number. unfold shortened, is_congruent. rewrite Z.land_ones, Z.shiftr_div_pow2 by lia.
  rewrite (Z.div_mod number (2 ^ 521)) at 3 by lia.
  replace (2 ^ 521 * (number / 2 ^ 521) + number mod 2 ^ 521)
    with (number mod 2 ^ 521 + number / 2 ^ 521 + number / 2 ^ 521 * field_prime)
    by (change field_prime with (2 ^ 521 - 1); ring).
  rewrite Z.mod_add; [reflexivity | discriminate].
Qed.

Definition same_numbers (first second : jacobian_numbers) : Prop :=
  is_congruent field_prime (fst (fst first)) (fst (fst second)) /\
  is_congruent field_prime (snd (fst first)) (snd (fst second)) /\ is_congruent field_prime (snd first) (snd second).

Lemma congruent_short : forall number other, is_congruent field_prime number other ->
  is_congruent field_prime (shortened number) other.
Proof. intros number other same. exact (eq_trans (shortened_is number) same). Qed.

(* A formula and the same one with some numbers shortened. *)
Ltac same_formula :=
  repeat first
    [ assumption
    | match goal with
      | |- is_congruent _ (shortened _) _ => apply congruent_short
      | |- is_congruent _ (_ - _) (_ - _) => apply congruent_minus
      | |- is_congruent _ (_ + _) (_ + _) => apply congruent_plus
      | |- is_congruent _ (_ * _) (_ * _) => apply congruent_mult
      | |- is_congruent _ (_ ^ _) (_ ^ _) => apply congruent_power; [lia |]
      end
    | reflexivity ].

Definition short_double (point : jacobian_numbers) : jacobian_numbers :=
  let '(x, y, z) := point in
  let z_squared := shortened (z * z) in
  let y_squared := shortened (y * y) in
  let scaled_x := shortened (x * y_squared) in
  let slope := shortened (3 * shortened ((x - z_squared) * (x + z_squared))) in
  let double_x := shortened (shortened (slope * slope) - 8 * scaled_x) in
  let double_y := shortened (shortened (slope * (4 * scaled_x - double_x)) - 8 * shortened (y_squared * y_squared)) in
  (double_x, double_y, shortened (shortened ((y + z) * (y + z)) - y_squared - z_squared)).

Lemma short_double_is : forall short point, same_numbers short point -> same_numbers (short_double short) (doubled point).
Proof.
  intros [[short_x short_y] short_z] [[x y] z] (same_x & same_y & same_z). cbn [fst snd] in *.
  unfold short_double, doubled, doubled_x, doubled_y, doubled_x, doubled_slope, doubled_z, same_numbers. cbn [fst snd].
  rewrite !Z.pow_2_r. repeat split; same_formula.
Qed.

(* The sum of a point with two coordinates and one with three. *)
Definition short_sum (first : affine_numbers) (second : jacobian_numbers) : jacobian_numbers :=
  let '(x1, y1) := first in
  let '(x2, y2, z2) := second in
  let z_squared := shortened (z2 * z2) in
  let first_x := shortened (x1 * z_squared) in
  let first_y := shortened (y1 * shortened (z2 * z_squared)) in
  let x_gap := shortened (x2 - first_x) in
  let twice_y_gap := 2 * shortened (y2 - first_y) in
  let four_gap_squared := shortened (shortened (2 * x_gap) * shortened (2 * x_gap)) in
  let gap_cubed := shortened (x_gap * four_gap_squared) in
  let scaled_x := shortened (first_x * four_gap_squared) in
  let sum_x := shortened (shortened (twice_y_gap * twice_y_gap) - gap_cubed - 2 * scaled_x) in
  let sum_y := shortened (shortened (twice_y_gap * shortened (scaled_x - sum_x)) - 2 * shortened (first_y * gap_cubed)) in
  (sum_x, sum_y, shortened (shortened (shortened ((1 + z2) * (1 + z2)) - 1 - z_squared) * x_gap)).

Lemma short_sum_is : forall first short second, same_numbers short second ->
  same_numbers (short_sum first short) (unchecked_sum (jacobian_of_affine first) second).
Proof.
  intros [x1 y1] [[short_x short_y] short_z] [[x y] z] (same_x & same_y & same_z). cbn [fst snd] in *.
  unfold short_sum, unchecked_sum, jacobian_of_affine, finished_x, finished_y, finished_x, common_x, common_y, same_numbers.
  cbn [fst snd]. rewrite !Z.pow_2_r, !Z.mul_1_r. repeat split; same_formula.
Qed.

(* The question asked to numbers that are the same modulo p. *)
Lemma same_question : forall first second affine, same_numbers first second ->
  is_affine_point first affine = is_affine_point second affine.
Proof.
  intros [[x1 y1] z1] [[x2 y2] z2] [affine_x affine_y] (same_x & same_y & same_z). cbn [fst snd] in *.
  unfold is_affine_point, is_zero, is_same, common_x, common_y.
  assert (same_square : is_congruent field_prime (affine_x * z1 ^ 2) (affine_x * z2 ^ 2)) by same_formula.
  assert (same_cube : is_congruent field_prime (affine_y * (z1 * z1 ^ 2)) (affine_y * (z2 * z2 ^ 2))) by same_formula.
  unfold is_congruent in *. now rewrite same_x, same_y, same_z, same_square, same_cube.
Qed.

Fixpoint are_spaced_quickly (step : jacobian_numbers) (before : affine_numbers) (others : list affine_numbers) : bool :=
  match others with
  | [] => true
  | next :: rest => is_affine_point (short_sum before step) next && are_spaced_quickly step next rest
  end.

Lemma are_spaced_is : forall others short step before, same_numbers short step ->
  are_spaced_quickly short before others = are_spaced step before others.
Proof.
  induction others as [| next others same_rest]; intros short step before same; [reflexivity |].
  cbn [are_spaced_quickly are_spaced]. rewrite (same_rest short step next same). f_equal.
  apply same_question, short_sum_is, same.
Qed.

Definition are_odd_multiples_quickly (count : nat) (table : list affine_numbers) : bool :=
  match table with
  | [] => false
  | first :: others =>
    Nat.eqb (length others + 1) count && are_spaced_quickly (short_double (jacobian_of_affine first)) first others
  end.

Lemma same_itself : forall point, same_numbers point point.
Proof. repeat split. Qed.

Lemma are_odd_multiples_is : forall count table, are_odd_multiples_quickly count table = are_odd_multiples count table.
Proof.
  intros count [| first others]; [reflexivity |]. cbn [are_odd_multiples_quickly are_odd_multiples]. f_equal.
  apply are_spaced_is, short_double_is, same_itself.
Qed.

Fixpoint doubled_quickly (count : nat) (point : jacobian_numbers) : jacobian_numbers :=
  match count with O => point | S before => short_double (doubled_quickly before point) end.

Lemma doubled_quickly_is : forall count point, same_numbers (doubled_quickly count point) (doubled_times count point).
Proof.
  induction count as [| count same]; intros point; [apply same_itself |]. apply short_double_is, same.
Qed.

Definition is_next_base_quickly (table next : list affine_numbers) : bool :=
  is_affine_point (doubled_quickly 256 (jacobian_of_affine (entry_at (0, 0) table 0))) (entry_at (0, 0) next 0).

Definition are_tables_quickly (tables : list (list affine_numbers)) : bool :=
  match tables with
  | [lowest; middle; top] =>
    is_affine_point (jacobian_of_affine generator_numbers) (entry_at (0, 0) lowest 0) &&
    is_next_base_quickly lowest middle && is_next_base_quickly middle top && are_odd_multiples_quickly 256 lowest &&
    are_odd_multiples_quickly 256 middle && are_odd_multiples_quickly 8 top
  | _ => false
  end.

Lemma are_tables_is : forall tables, are_tables_quickly tables = are_tables tables.
Proof.
  intros [| lowest [| middle [| top [| other others]]]]; try reflexivity.
  unfold are_tables_quickly, are_tables, is_next_base_quickly, is_next_base. rewrite !are_odd_multiples_is.
  now rewrite !(same_question _ _ _ (doubled_quickly_is 256 _)).
Qed.
