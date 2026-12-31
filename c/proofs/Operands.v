(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Where a result and its two operands can be. The library writes `p521_field_mul(&x, &x, &y)` as often as
   not: a result may be one of the operands, and the two operands may be one element. Two elements are
   either the same one or two that do not touch, so there are five ways to place three of them, and the
   theorems of the field hold for the five.

   While a function reads, what matters is the right to read each operand: this file cuts the memory in
   that way, whatever the placement, and gives it back whole when the time comes to write. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Program.
Local Open Scope Z_scope.

(* The five placements, each with the shares of the operands that are not the result. *)
Inductive placement : Type :=
  | all_apart (left_share right_share : share)
  | left_is_right (operand_share : share)
  | result_is_left (right_share : share)
  | result_is_right (left_share : share)
  | all_the_same.

(* What the placement says of the addresses, of the limbs and of the shares. *)
Definition placed (layout : placement) (result left right : val) (left_limbs right_limbs : list Z) : Prop :=
  match layout with
  | all_apart left_share right_share => readable_share left_share /\ readable_share right_share
  | left_is_right operand_share => readable_share operand_share /\ left = right /\ left_limbs = right_limbs
  | result_is_left right_share => readable_share right_share /\ result = left
  | result_is_right left_share => readable_share left_share /\ result = right
  | all_the_same => result = left /\ result = right /\ left_limbs = right_limbs
  end.

(* The memory before the call. The caller owns the result, and may read the operands. *)
Definition memory_before (layout : placement) (result_share : share) (result left right : val)
    (left_limbs right_limbs : list Z) : mpred :=
  match layout with
  | all_apart left_share right_share =>
      data_at_ result_share field_element_type result *
      data_at left_share field_element_type (words left_limbs) left *
      data_at right_share field_element_type (words right_limbs) right
  | left_is_right operand_share =>
      data_at_ result_share field_element_type result *
      data_at operand_share field_element_type (words left_limbs) left
  | result_is_left right_share =>
      data_at result_share field_element_type (words left_limbs) result *
      data_at right_share field_element_type (words right_limbs) right
  | result_is_right left_share =>
      data_at result_share field_element_type (words right_limbs) result *
      data_at left_share field_element_type (words left_limbs) left
  | all_the_same => data_at result_share field_element_type (words left_limbs) result
  end%logic.

(* The operands that the call leaves as they were: those that are not the result. *)
Definition kept_operands (layout : placement) (left right : val) (left_limbs right_limbs : list Z) : mpred :=
  match layout with
  | all_apart left_share right_share =>
      data_at left_share field_element_type (words left_limbs) left *
      data_at right_share field_element_type (words right_limbs) right
  | left_is_right operand_share => data_at operand_share field_element_type (words left_limbs) left
  | result_is_left right_share => data_at right_share field_element_type (words right_limbs) right
  | result_is_right left_share => data_at left_share field_element_type (words left_limbs) left
  | all_the_same => emp
  end%logic.

(* ---- The right to read. One element that is read twice is read with two halves of its share. *)

Definition reading_share_of_left (layout : placement) (result_share : share) : share :=
  match layout with
  | all_apart left_share _ => left_share
  | left_is_right operand_share => fst (slice.cleave operand_share)
  | result_is_left _ => result_share
  | result_is_right left_share => left_share
  | all_the_same => fst (slice.cleave result_share)
  end.

Definition reading_share_of_right (layout : placement) (result_share : share) : share :=
  match layout with
  | all_apart _ right_share => right_share
  | left_is_right operand_share => snd (slice.cleave operand_share)
  | result_is_left right_share => right_share
  | result_is_right _ => result_share
  | all_the_same => snd (slice.cleave result_share)
  end.

(* The room of a result that is apart. *)
Definition room_of_result (layout : placement) (result_share : share) (result : val) : mpred :=
  match layout with
  | all_apart _ _ | left_is_right _ => data_at_ result_share field_element_type result
  | _ => emp
  end.

(* Shows a definition of this file for the placement at hand, and nothing inside the shares. *)
Ltac show_placement :=
  cbn [placed memory_before kept_operands reading_share_of_left reading_share_of_right room_of_result] in *.

Lemma reading_shares_are_readable : forall layout result_share result left right left_limbs right_limbs,
  writable_share result_share -> placed layout result left right left_limbs right_limbs ->
  readable_share (reading_share_of_left layout result_share) /\
  readable_share (reading_share_of_right layout result_share).
Proof.
  intros layout result_share result left right left_limbs right_limbs is_writable is_placed.
  assert (is_readable : readable_share result_share) by auto.
  destruct layout; show_placement; decompose [and] is_placed; split;
    auto using slice.cleave_readable1, slice.cleave_readable2.
Qed.

(* Two halves of a share of one element. *)
Lemma split_element : forall sh limbs address,
  data_at sh field_element_type (words limbs) address
  = (data_at (fst (slice.cleave sh)) field_element_type (words limbs) address *
     data_at (snd (slice.cleave sh)) field_element_type (words limbs) address)%logic.
Proof.
  intros sh limbs address. symmetry. apply data_at_share_join.
  apply slice.cleave_join.
Qed.

(* Before the call, both operands can be read. *)
Lemma operands_can_be_read : forall layout result_share result left right left_limbs right_limbs,
  placed layout result left right left_limbs right_limbs ->
  memory_before layout result_share result left right left_limbs right_limbs
  = (data_at (reading_share_of_left layout result_share) field_element_type (words left_limbs) left *
     data_at (reading_share_of_right layout result_share) field_element_type (words right_limbs) right *
     room_of_result layout result_share result)%logic.
Proof.
  intros layout result_share result left right left_limbs right_limbs is_placed.
  destruct layout; show_placement; decompose [and] is_placed; subst; rewrite ?sepcon_emp.
  - apply pred_ext; cancel.
  - rewrite (split_element operand_share) at 1. apply pred_ext; cancel.
  - reflexivity.
  - apply sepcon_comm.
  - apply split_element.
Qed.

(* Once they have been read, the result can be written. *)
Lemma result_can_be_written : forall layout result_share result left right left_limbs right_limbs,
  placed layout result left right left_limbs right_limbs ->
  (data_at (reading_share_of_left layout result_share) field_element_type (words left_limbs) left *
   data_at (reading_share_of_right layout result_share) field_element_type (words right_limbs) right *
   room_of_result layout result_share result
  |-- data_at_ result_share field_element_type result *
      kept_operands layout left right left_limbs right_limbs)%logic.
Proof.
  intros layout result_share result left right left_limbs right_limbs is_placed.
  destruct layout; show_placement; decompose [and] is_placed; subst; rewrite ?sepcon_emp.
  - cancel.
  - rewrite (split_element operand_share). cancel.
  - cancel.
  - cancel.
  - rewrite <- split_element. cancel.
Qed.

(* ---- One operand and its result: the same element, or two that do not touch. *)

Inductive unary_placement : Type :=
  | operand_apart (operand_share : share)
  | in_place.

Definition placed_alone (layout : unary_placement) (result operand : val) : Prop :=
  match layout with
  | operand_apart operand_share => readable_share operand_share
  | in_place => result = operand
  end.

Definition memory_before_alone (layout : unary_placement) (result_share : share) (result operand : val)
    (limbs : list Z) : mpred :=
  match layout with
  | operand_apart operand_share =>
      data_at_ result_share field_element_type result *
      data_at operand_share field_element_type (words limbs) operand
  | in_place => data_at result_share field_element_type (words limbs) result
  end%logic.

Definition kept_operand (layout : unary_placement) (operand : val) (limbs : list Z) : mpred :=
  match layout with
  | operand_apart operand_share => data_at operand_share field_element_type (words limbs) operand
  | in_place => emp
  end%logic.

Definition reading_share_alone (layout : unary_placement) (result_share : share) : share :=
  match layout with
  | operand_apart operand_share => operand_share
  | in_place => result_share
  end.

Definition room_of_result_alone (layout : unary_placement) (result_share : share) (result : val) : mpred :=
  match layout with
  | operand_apart _ => data_at_ result_share field_element_type result
  | in_place => emp
  end%logic.

Ltac show_placement_alone :=
  cbn [placed_alone memory_before_alone kept_operand reading_share_alone room_of_result_alone] in *.

Lemma reading_share_alone_is_readable : forall layout result_share result operand,
  writable_share result_share -> placed_alone layout result operand ->
  readable_share (reading_share_alone layout result_share).
Proof.
  intros layout result_share result operand is_writable is_placed.
  destruct layout; show_placement_alone; auto.
Qed.

Lemma operand_can_be_read : forall layout result_share result operand limbs,
  placed_alone layout result operand ->
  memory_before_alone layout result_share result operand limbs
  = (data_at (reading_share_alone layout result_share) field_element_type (words limbs) operand *
     room_of_result_alone layout result_share result)%logic.
Proof.
  intros layout result_share result operand limbs is_placed.
  destruct layout; show_placement_alone; subst.
  - apply sepcon_comm.
  - now rewrite sepcon_emp.
Qed.

Lemma result_alone_can_be_written : forall layout result_share result operand limbs,
  placed_alone layout result operand ->
  (data_at (reading_share_alone layout result_share) field_element_type (words limbs) operand *
   room_of_result_alone layout result_share result
  |-- data_at_ result_share field_element_type result * kept_operand layout operand limbs)%logic.
Proof.
  intros layout result_share result operand limbs is_placed.
  destruct layout; show_placement_alone; subst; rewrite ?sepcon_emp; cancel.
Qed.

(* The placement of a call that reads its one operand twice, as the double does. *)
Definition twice_the_operand (layout : unary_placement) : placement :=
  match layout with
  | operand_apart operand_share => left_is_right operand_share
  | in_place => all_the_same
  end.

Lemma twice_the_operand_memory : forall layout result_share result operand limbs,
  memory_before_alone layout result_share result operand limbs
  = memory_before (twice_the_operand layout) result_share result operand operand limbs limbs.
Proof. intros. destruct layout; reflexivity. Qed.

Lemma twice_the_operand_kept : forall layout operand limbs,
  kept_operands (twice_the_operand layout) operand operand limbs limbs = kept_operand layout operand limbs.
Proof. intros. destruct layout; reflexivity. Qed.

Lemma twice_the_operand_placed : forall layout result operand limbs,
  placed_alone layout result operand -> placed (twice_the_operand layout) result operand operand limbs limbs.
Proof. intros layout result operand limbs is_placed. destruct layout; simpl in *; auto. Qed.
