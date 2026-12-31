(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The test that Lean asks of the tables is the one that Rocq computes, and the 520 points that the source of the C
   writes pass it. *)

From P521SchnorrC Require Import Specification PointFormulas MultiplicationFormulas TableNumbers TableConstants.
From Stdlib Require Import List ZArith Lia.
Require Import ImportSpecification SameNumbers SamePoints SameEncodings SameProduct.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation literal value := (OfNat_ofNat_inst1 Lean.Nat value (instOfNatNat value)).
Local Notation zero := Lean.Nat_zero.

(* Six answers joined. *)
Lemma same_six : forall first second third fourth fifth sixth is_first is_second is_third is_fourth is_fifth is_sixth,
  truth first = is_first -> truth second = is_second -> truth third = is_third -> truth fourth = is_fourth ->
  truth fifth = is_fifth -> truth sixth = is_sixth ->
  truth (Bool_and (Bool_and (Bool_and (Bool_and (Bool_and first second) third) fourth) fifth) sixth)
  = (is_first && is_second && is_third && is_fourth && is_fifth && is_sixth)%bool.
Proof. intros. subst. now rewrite !same_and. Qed.

(* Rocq compares the six questions without computing them. *)
Strategy expand [P521Schnorr_Export_areTables are_tables].
Strategy opaque [P521Schnorr_Export_isPoint P521Schnorr_Export_isNextBase P521Schnorr_Export_areOddMultiples is_affine_point
  is_next_base are_odd_multiples].

(* The test of the tables is the same on both sides. *)
Theorem same_tables : forall tables values, tables_stand tables values ->
  truth (P521Schnorr_Export_areTables tables) = are_tables values.
Proof.
  intros [lowest middle top] values tables_are.
  destruct values as [| lowest_values [| middle_values [| top_values [| other_values others]]]]; try contradiction.
  destruct tables_are as (lowest_stands & middle_stands & top_stands).
  assert (generator_stands : two_stand (Prod_mk_inst3 _ _ P521Schnorr_Export_generatorX P521Schnorr_Export_generatorY) generator_numbers).
  { split; unfold stands; [rewrite same_generator_x | rewrite same_generator_y]; reflexivity. }
  pose proof (same_is_point _ _ _ _ (same_with_denominator _ _ generator_stands) (entry_at_a_place _ _ lowest_stands (literal zero)))
    as same_base.
  pose proof (same_next_base _ _ _ _ lowest_stands middle_stands) as same_middle.
  pose proof (same_next_base _ _ _ _ middle_stands top_stands) as same_top.
  pose proof (same_odd_table (literal (lean_number 256)) _ _ lowest_stands) as same_lowest_odd.
  pose proof (same_odd_table (literal (lean_number 256)) _ _ middle_stands) as same_middle_odd.
  pose proof (same_odd_table (literal (lean_number 8)) _ _ top_stands) as same_top_odd.
  exact (same_six _ _ _ _ _ _ _ _ _ _ _ _ same_base same_middle same_top same_lowest_odd same_middle_odd same_top_odd).
Qed.

(* ---- The tables that the source of the C writes ---- *)

(* A number of the C as one of Lean. *)
Definition lean_integer (value : Z) : Lean.Nat := lean_number (Z.to_nat (value mod field_prime)).
Definition lean_point (point : affine_numbers) : P521Schnorr_Export_Affine :=
  let '(x, y) := point in Prod_mk_inst3 _ _ (lean_integer x) (lean_integer y).

Lemma lean_integer_stands : forall value, stands (lean_integer value) value.
Proof.
  intros value. unfold stands, lean_integer, is_congruent. rewrite number_of_lean_number.
  pose proof (Z.mod_pos_bound value field_prime prime_is_positive). rewrite Z2Nat.id by lia. apply Z.mod_mod. discriminate.
Qed.

Lemma lean_points_stand : forall points, all_stand two_stand (lean_list lean_point points) points.
Proof.
  induction points as [| [x y] others they_stand]; [constructor |].
  constructor; [split; apply lean_integer_stands | exact they_stand].
Qed.

Definition lean_tables (values : list (list affine_numbers)) : P521Schnorr_Export_Tables :=
  P521Schnorr_Export_Tables_mk (lean_list lean_point (nth 0 values [])) (lean_list lean_point (nth 1 values []))
    (lean_list lean_point (nth 2 values [])).

(* The 520 points of `src/precomputed_tables.h` pass the test that Lean asks of the tables. *)
Theorem tables_of_the_source_pass :
  tables_stand (lean_tables written_numbers) written_numbers /\
  P521Schnorr_Export_areTables (lean_tables written_numbers) = Bool_true.
Proof.
  assert (they_stand : tables_stand (lean_tables written_numbers) written_numbers)
    by (unfold written_numbers, numbers_of_tables; repeat split; apply lean_points_stand).
  split; [exact they_stand |]. pose proof (same_tables _ _ they_stand) as same. rewrite written_tables_pass in same.
  destruct (P521Schnorr_Export_areTables (lean_tables written_numbers)); [discriminate same | reflexivity].
Qed.
