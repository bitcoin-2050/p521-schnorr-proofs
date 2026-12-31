(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Lean's lists as Rocq reads them, and its operations written through its classes, against those of Rocq, for the
   functions that count places with natural numbers. *)

From Stdlib Require Import List Arith Lia Bool.
Require Import ImportSpecification SameNumbers.
Import ListNotations.

(* ---- Lists ---- *)

Lemma same_length : forall (source target : Type) (convert : source -> target) elements,
  number (List_length_inst1 _ elements) = length (list_of convert elements).
Proof.
  intros source target convert. induction elements as [| head tail same]; [reflexivity |]. cbn [list_of length].
  rewrite <- same. reflexivity.
Qed.

Lemma same_replicate : forall (source target : Type) (convert : source -> target) count element,
  list_of convert (List_replicate_inst1 _ count element) = repeat (convert element) (number count).
Proof.
  intros source target convert count element. induction count as [| count same]; [reflexivity |]. cbn [number repeat].
  rewrite <- same. reflexivity.
Qed.

Lemma same_reverse_onto : forall (source target : Type) (convert : source -> target) elements reversed,
  list_of convert (List_reverseAux_inst1 _ elements reversed)
  = rev_append (list_of convert elements) (list_of convert reversed).
Proof.
  intros source target convert. induction elements as [| head tail same]; intros reversed; [reflexivity |].
  cbn [list_of rev_append]. exact (same (List_cons_inst1 _ head reversed)).
Qed.

Lemma same_reverse : forall (source target : Type) (convert : source -> target) elements,
  list_of convert (List_reverse_inst1 _ elements) = rev (list_of convert elements).
Proof. intros. rewrite rev_alt. apply (same_reverse_onto source target convert elements (List_nil_inst1 _)). Qed.

Lemma same_flatten : forall (source target : Type) (convert : source -> target) lists,
  list_of convert (List_flatten_inst1 _ lists) = concat (list_of (list_of convert) lists).
Proof.
  intros source target convert. induction lists as [| head tail same]; [reflexivity |]. cbn [list_of concat].
  rewrite <- same. exact (same_append source target convert head (List_flatten_inst1 _ tail)).
Qed.

(* A function applied to each element: the same function on both sides, for the elements there are. *)
Lemma same_map : forall (source target source' target' : Type) (convert : source -> source')
    (convert' : target -> target') function function' elements,
  (forall element, convert' (function element) = function' (convert element)) ->
  list_of convert' (List_map_inst3 _ _ function elements) = map function' (list_of convert elements).
Proof.
  intros source target source' target' convert convert' function function' elements same_function.
  induction elements as [| head tail same]; [reflexivity |]. cbn [list_of map]. rewrite <- same_function, <- same.
  reflexivity.
Qed.

(* A fold keeps what each of its steps keeps, and is the same fold on both sides. *)
Lemma same_foldl_inside : forall (state source state' source' : Type) (convert_state : state -> state')
    (convert : source -> source') (inside : state' -> Prop) function function' elements start,
  (forall held element, inside (convert_state held) ->
    convert_state (function held element) = function' (convert_state held) (convert element) /\
    inside (function' (convert_state held) (convert element))) ->
  inside (convert_state start) ->
  convert_state (List_foldl_inst3 _ _ function start elements)
  = fold_left function' (list_of convert elements) (convert_state start) /\
  inside (fold_left function' (list_of convert elements) (convert_state start)).
Proof.
  intros state source state' source' convert_state convert inside function function' elements start each_step.
  revert start.
  induction elements as [| head tail same]; intros start is_inside; [split; [reflexivity | exact is_inside] |].
  cbn [list_of fold_left]. destruct (each_step start head is_inside) as [same_step stays_inside].
  rewrite <- same_step in stays_inside |- *. exact (same (function start head) stays_inside).
Qed.

Lemma range_onto : forall count after,
  numbers (List_range_loop count after) = seq 0 (number count) ++ numbers after.
Proof.
  induction count as [| count same]; intros after; [reflexivity |].
  change (List_range_loop (Lean.Nat_succ count) after) with (List_range_loop count (List_cons_inst1 _ count after)).
  rewrite same. cbn [number list_of]. rewrite seq_S, <- app_assoc. reflexivity.
Qed.

Lemma same_range : forall count, numbers (List_range count) = seq 0 (number count).
Proof. intros. unfold List_range. rewrite range_onto. apply app_nil_r. Qed.

(* ---- The operations as Lean writes them, through its classes ---- *)

Lemma number_add : forall x y,
  number (HAdd_hAdd_inst7 _ _ _ (instHAdd_inst1 Lean.Nat instAddNat) x y) = number x + number y.
Proof. exact same_add. Qed.
Lemma number_mul : forall x y,
  number (HMul_hMul_inst7 _ _ _ (instHMul_inst1 Lean.Nat instMulNat) x y) = number x * number y.
Proof. exact same_mul. Qed.
Lemma number_sub : forall x y,
  number (HSub_hSub_inst7 _ _ _ (instHSub_inst1 Lean.Nat instSubNat) x y) = number x - number y.
Proof. exact same_sub. Qed.
Lemma number_div : forall x y,
  number (HDiv_hDiv_inst7 _ _ _ (instHDiv_inst1 Lean.Nat Nat_instDiv) x y) = number x / number y.
Proof. exact same_div. Qed.
Lemma number_mod : forall x y, 0 < number y ->
  number (HMod_hMod_inst7 _ _ _ (instHMod_inst1 Lean.Nat Nat_instMod) x y) = number x mod number y.
Proof. exact same_mod. Qed.
Lemma append_is : forall (target : Type) (convert : Lean.Nat -> target) first second,
  list_of convert (HAppend_hAppend_inst7 _ _ _
    (instHAppendOfAppend_inst1 (List_inst1 Lean.Nat) (List_instAppend_inst1 Lean.Nat)) first second)
  = list_of convert first ++ list_of convert second.
Proof. intros target convert. exact (same_append _ _ convert). Qed.

(* A literal of Lean, replaced by the number of Rocq it is. *)
Ltac literal_numbers :=
  repeat match goal with
  | |- context [number (OfNat_ofNat_inst1 Lean.Nat ?value (instOfNatNat ?value))] =>
      let literal := constr:(number (OfNat_ofNat_inst1 Lean.Nat value (instOfNatNat value))) in
      let known := eval vm_compute in literal in change literal with known
  end.
Ltac into_numbers :=
  repeat first [rewrite number_add | rewrite number_mul | rewrite number_sub | rewrite number_div
    | rewrite number_mod by (literal_numbers; lia)];
  literal_numbers.
