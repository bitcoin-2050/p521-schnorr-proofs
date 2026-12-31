(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The program that the proofs of the C speak of, as clightgen (CompCert, INRIA) read it, and how its
   memory holds whole numbers. The logic is the one of VST. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass.
Local Open Scope Z_scope.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition field_element_type : type := Tstruct _p521_field_element noattr.

(* Whole numbers as the 64-bit words of the memory. *)
Definition words (numbers : list Z) : list val :=
  map (fun number => Vlong (Int64.repr number)) numbers.

(* Nine numbers that fit in 64 bits. *)
Definition nine_words (numbers : list Z) : Prop :=
  Zlength numbers = 9 /\ forall place, 0 <= place < 9 -> 0 <= Znth place numbers < 2 ^ 64.

Lemma Znth_words : forall numbers place,
  0 <= place < Zlength numbers ->
  Znth place (words numbers) = Vlong (Int64.repr (Znth place numbers)).
Proof. intros. unfold words. now rewrite Znth_map. Qed.

Lemma sum_at_Znth : forall numbers place, 0 <= place -> sum_at numbers place = Znth place numbers.
Proof.
  intros numbers place is_place. unfold sum_at, Znth.
  destruct (Z_lt_dec place 0); [lia | reflexivity].
Qed.

(* The first words of nine, already written; the others are not yet. *)
Definition first_words (numbers : list Z) (written : Z) : list val :=
  words (sublist 0 written numbers) ++ Zrepeat Vundef (9 - written).

Lemma first_words_step : forall numbers written,
  Zlength numbers = 9 -> 0 <= written < 9 ->
  upd_Znth written (first_words numbers written) (Vlong (Int64.repr (Znth written numbers)))
    = first_words numbers (written + 1).
Proof. intros numbers written has_nine is_place. unfold first_words, words. list_solve. Qed.

Lemma first_words_all : forall numbers, Zlength numbers = 9 -> first_words numbers 9 = words numbers.
Proof. intros numbers has_nine. unfold first_words, words. list_solve. Qed.

(* What the bounds of a tight element say of its limbs. *)
Lemma tight_limbs_fit : forall limbs, is_tight limbs ->
  Zlength limbs = 9 /\ forall place, 0 <= place < 9 -> 0 <= Znth place limbs < 2 ^ 59.
Proof.
  intros limbs [has_nine limbs_fit]. split; [rewrite Zlength_correct; exact has_nine|].
  intros place is_place. specialize (limbs_fit place is_place).
  change (nth (Z.to_nat place) limbs 0) with (sum_at limbs place) in limbs_fit.
  rewrite sum_at_Znth in limbs_fit by lia.
  unfold tight_bound in limbs_fit. destruct (place =? limb_count - 1); lia.
Qed.
