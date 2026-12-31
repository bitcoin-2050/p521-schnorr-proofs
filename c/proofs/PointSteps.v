(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* One step of a function on points: a call to a function of the field, and the number its result holds. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory.
Local Open Scope Z_scope.

(* The address of an element inside a structure is the one the C computes. *)
Ltac element_address :=
  entailer!; simpl; unfold field_address; repeat rewrite if_true by assumption; reflexivity.

(* The elements of the points of the memory are where the C looks for them. *)
Ltac elements_are_there t point :=
  match t with
  | jacobian_type =>
      let are_there := fresh "are_there" in
      assert_PROP (field_compatible jacobian_type (DOT _x_numerator) point /\
                   field_compatible jacobian_type (DOT _y_numerator) point /\
                   field_compatible jacobian_type (DOT _z_denominator) point) as are_there by entailer!;
      destruct are_there as (? & ? & ?)
  | affine_type =>
      let are_there := fresh "are_there" in
      assert_PROP (field_compatible affine_type (DOT _x_coordinate) point /\
                   field_compatible affine_type (DOT _y_coordinate) point) as are_there by entailer!;
      destruct are_there as (? & ?)
  end.

(* What a call asks for: its arguments, the memory it uses, and the facts about its operands. *)
Ltac finish_call :=
  cbn [memory_before memory_before_alone placed placed_alone];
  first
    [ match goal with |- _ |-- !! _ => element_address end
    | solve [cancel]
    | solve [repeat split; auto using placed_element; lia]
    | solve [repeat split; auto using placed_element; try lia; eapply holds_words; eassumption]
    | idtac ].

(* From what the result is to its operands, the number it holds. *)
Ltac now_holds new_limbs new_held :=
  match goal with
  | result : is_field_power ?exponent ?element new_limbs |- _ =>
      match goal with element_held : holds element _ |- _ =>
        pose proof (holds_power exponent element new_limbs _ ltac:(lia) element_held result) as new_held end;
      clear result
  | result : is_field_multiple ?factor ?element new_limbs |- _ =>
      match goal with element_held : holds element _ |- _ =>
        pose proof (holds_multiple factor element new_limbs _ element_held result) as new_held end;
      clear result
  | result : ?relation ?left ?right new_limbs |- _ =>
      match goal with left_held : holds left _ |- _ => match goal with right_held : holds right _ |- _ =>
        match relation with
        | is_field_sum => pose proof (holds_sum left right new_limbs _ _ left_held right_held result) as new_held
        | is_field_difference =>
            pose proof (holds_difference left right new_limbs _ _ left_held right_held result) as new_held
        | is_field_product =>
            pose proof (holds_product left right new_limbs _ _ left_held right_held result) as new_held
        end end end;
      clear result
  end;
  pose proof (holds_tight _ _ new_held);
  cbn [kept_operand kept_operands].

(* The call, the limbs of its result, and what they hold. *)
Tactic Notation "field_step" constr(witness) ident(new_limbs) ident(new_held) :=
  forward_call witness; finish_call; Intros new_limbs; now_holds new_limbs new_held; Intros.

(* The name of what an element is already known to hold. *)
Tactic Notation "name_held" ident(limbs) ident(limbs_held) :=
  match goal with fact : holds limbs _ |- _ => rename fact into limbs_held; pose proof (holds_tight _ _ limbs_held) end.

(* A copy: nothing new is held. *)
Tactic Notation "copy_step" constr(witness) := forward_call witness; finish_call; cbn [kept_operand].

(* On each side of a branch, the answer that leads there. The other answer is refuted. *)
Ltac know_the_answer answer_is :=
  match goal with
  | known : (if ?question then 1 else 0) <> 0 |- _ =>
      destruct question eqn:answer_is; [clear known | exfalso; apply known; reflexivity]
  | known : Int.repr (if ?question then 1 else 0) <> Int.zero |- _ =>
      destruct question eqn:answer_is; [clear known | exfalso; apply known; reflexivity]
  | known : Int.repr (if ?question then 1 else 0) = Int.zero |- _ =>
      destruct question eqn:answer_is; [discriminate known | clear known]
  end.
