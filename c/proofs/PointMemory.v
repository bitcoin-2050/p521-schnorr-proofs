(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* A point in the memory: two or three elements of the field, one after the other in a structure. The functions of
   the field take the address of one of them, so a point is cut into its elements, and joined again at the end. As
   for the elements, a result is the point it is made from, or one that does not touch it. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands PointFormulas.
Local Open Scope Z_scope.

Definition jacobian_type : type := Tstruct _p521_jacobian_point noattr.
Definition affine_type : type := Tstruct _p521_affine_point noattr.

(* The limbs of the coordinates of a point. *)
Definition jacobian_limbs : Type := (list Z * list Z * list Z)%type.
Definition affine_limbs : Type := (list Z * list Z)%type.

Definition jacobian_words (limbs : jacobian_limbs) : reptype jacobian_type :=
  (words (fst (fst limbs)), (words (snd (fst limbs)), words (snd limbs))).
Definition affine_words (limbs : affine_limbs) : reptype affine_type := (words (fst limbs), words (snd limbs)).

Notation jacobian_at sh limbs address := (data_at sh jacobian_type (jacobian_words limbs) address).
Notation affine_at sh limbs address := (data_at sh affine_type (affine_words limbs) address).
Notation element_at sh limbs address := (data_at sh field_element_type (words limbs) address).

(* The addresses of the elements of a point. *)
Notation x_of point := (field_address jacobian_type (DOT _x_numerator) point).
Notation y_of point := (field_address jacobian_type (DOT _y_numerator) point).
Notation z_of point := (field_address jacobian_type (DOT _z_denominator) point).
Notation affine_x_of point := (field_address affine_type (DOT _x_coordinate) point).
Notation affine_y_of point := (field_address affine_type (DOT _y_coordinate) point).

Lemma jacobian_is_its_elements : forall sh limbs point,
  jacobian_at sh limbs point =
  (element_at sh (fst (fst limbs)) (x_of point) * element_at sh (snd (fst limbs)) (y_of point) *
   element_at sh (snd limbs) (z_of point))%logic.
Proof.
  intros sh [[x y] z] point. unfold jacobian_words. cbn [fst snd].
  unfold_data_at (data_at sh jacobian_type _ point). rewrite !field_at_data_at.
  simpl nested_field_type. rewrite sepcon_assoc. reflexivity.
Qed.

Lemma empty_jacobian_is_its_elements : forall sh point,
  data_at_ sh jacobian_type point =
  (data_at_ sh field_element_type (x_of point) * data_at_ sh field_element_type (y_of point) *
   data_at_ sh field_element_type (z_of point))%logic.
Proof.
  intros sh point. change (data_at_ sh jacobian_type point) with (data_at sh jacobian_type (default_val jacobian_type)
    point).
  unfold_data_at (data_at sh jacobian_type _ point). rewrite !field_at_data_at. simpl nested_field_type. rewrite
    sepcon_assoc. reflexivity.
Qed.

Lemma affine_is_its_elements : forall sh limbs point,
  affine_at sh limbs point =
  (element_at sh (fst limbs) (affine_x_of point) * element_at sh (snd limbs) (affine_y_of point))%logic.
Proof.
  intros sh [x y] point. unfold affine_words. cbn [fst snd].
  unfold_data_at (data_at sh affine_type _ point). rewrite !field_at_data_at. simpl nested_field_type. reflexivity.
Qed.

Lemma empty_affine_is_its_elements : forall sh point,
  data_at_ sh affine_type point =
  (data_at_ sh field_element_type (affine_x_of point) * data_at_ sh field_element_type (affine_y_of point))%logic.
Proof.
  intros sh point. change (data_at_ sh affine_type point) with (data_at sh affine_type (default_val affine_type) point).
  unfold_data_at (data_at sh affine_type _ point). rewrite !field_at_data_at. simpl nested_field_type. reflexivity.
Qed.

Lemma elements_make_a_jacobian : forall sh x y z point,
  (element_at sh x (x_of point) * element_at sh y (y_of point) * element_at sh z (z_of point)
  |-- jacobian_at sh (x, y, z) point)%logic.
Proof. intros. rewrite jacobian_is_its_elements. cbn [fst snd]. cancel. Qed.

Lemma elements_make_an_affine : forall sh x y point,
  (element_at sh x (affine_x_of point) * element_at sh y (affine_y_of point) |-- affine_at sh (x, y) point)%logic.
Proof. intros. rewrite affine_is_its_elements. cbn [fst snd]. cancel. Qed.

(* An element that holds a number is nine words of the memory. *)
Lemma holds_words : forall limbs number, holds limbs number -> nine_words limbs.
Proof.
  intros limbs number [is_tight_element _]. destruct (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  split; [assumption|]. intros place is_place. specialize (limbs_fit place is_place). lia.
Qed.

(* ---- A value and its result, whatever their type: the same place, or two that do not touch ---- *)

Definition value_before {space : compspecs} (t : type) (layout : unary_placement) (result_share : share)
    (result operand : val) (value : reptype t) : mpred :=
  match layout with
  | operand_apart operand_share => data_at_ result_share t result * data_at operand_share t value operand
  | in_place => data_at result_share t value result
  end%logic.

Definition kept_value {space : compspecs} (t : type) (layout : unary_placement) (operand : val) (value : reptype t) :
    mpred :=
  match layout with
  | operand_apart operand_share => data_at operand_share t value operand
  | in_place => emp
  end%logic.

Definition room_of_value {space : compspecs} (t : type) (layout : unary_placement) (result_share : share)
    (result : val) : mpred :=
  match layout with
  | operand_apart _ => data_at_ result_share t result
  | in_place => emp
  end%logic.

Lemma value_can_be_read : forall (space : compspecs) t layout result_share result operand (value : reptype t),
  placed_alone layout result operand ->
  value_before t layout result_share result operand value
  = (data_at (reading_share_alone layout result_share) t value operand * room_of_value t layout result_share
    result)%logic.
Proof.
  intros space t layout result_share result operand value is_placed.
  destruct layout; cbn [placed_alone value_before reading_share_alone room_of_value] in *; subst.
  - apply sepcon_comm.
  - now rewrite sepcon_emp.
Qed.

Lemma value_can_be_written : forall (space : compspecs) t layout result_share result operand (value : reptype t),
  placed_alone layout result operand ->
  (data_at (reading_share_alone layout result_share) t value operand * room_of_value t layout result_share result
  |-- data_at_ result_share t result * kept_value t layout operand value)%logic.
Proof.
  intros space t layout result_share result operand value is_placed.
  destruct layout; cbn [placed_alone kept_value reading_share_alone room_of_value] in *; subst;
    rewrite ?sepcon_emp; cancel.
Qed.

Notation jacobian_before layout share result operand limbs :=
  (value_before jacobian_type layout share result operand (jacobian_words limbs)).
Notation affine_before layout share result operand limbs :=
  (value_before affine_type layout share result operand (affine_words limbs)).
Notation kept_jacobian layout operand limbs := (kept_value jacobian_type layout operand (jacobian_words limbs)).
Notation kept_affine layout operand limbs := (kept_value affine_type layout operand (affine_words limbs)).

(* A point and its result, element by element: what the functions of the field ask for. *)
Lemma jacobian_before_is_its_elements : forall layout result_share result operand limbs,
  jacobian_before layout result_share result operand limbs
  = (memory_before_alone layout result_share (x_of result) (x_of operand) (fst (fst limbs)) *
     memory_before_alone layout result_share (y_of result) (y_of operand) (snd (fst limbs)) *
     memory_before_alone layout result_share (z_of result) (z_of operand) (snd limbs))%logic.
Proof.
  intros. destruct layout; cbn [value_before memory_before_alone];
    rewrite ?empty_jacobian_is_its_elements, jacobian_is_its_elements; [apply pred_ext; cancel | reflexivity].
Qed.

Lemma kept_jacobian_is_its_elements : forall layout operand limbs,
  kept_jacobian layout operand limbs
  = (kept_operand layout (x_of operand) (fst (fst limbs)) * kept_operand layout (y_of operand) (snd (fst limbs)) *
     kept_operand layout (z_of operand) (snd limbs))%logic.
Proof.
  intros. destruct layout; cbn [kept_value kept_operand];
    [apply jacobian_is_its_elements | now rewrite !sepcon_emp].
Qed.

Lemma affine_before_is_its_elements : forall layout result_share result operand limbs,
  affine_before layout result_share result operand limbs
  = (memory_before_alone layout result_share (affine_x_of result) (affine_x_of operand) (fst limbs) *
     memory_before_alone layout result_share (affine_y_of result) (affine_y_of operand) (snd limbs))%logic.
Proof.
  intros. destruct layout; cbn [value_before memory_before_alone];
    rewrite ?empty_affine_is_its_elements, affine_is_its_elements; [apply pred_ext; cancel | reflexivity].
Qed.

Lemma kept_affine_is_its_elements : forall layout operand limbs,
  kept_affine layout operand limbs
  = (kept_operand layout (affine_x_of operand) (fst limbs) * kept_operand layout (affine_y_of operand)
    (snd limbs))%logic.
Proof.
  intros. destruct layout; cbn [kept_value kept_operand];
    [apply affine_is_its_elements | now rewrite sepcon_emp].
Qed.

(* The elements of a point are placed as the point is. *)
Lemma placed_element : forall layout result operand t path,
  placed_alone layout result operand ->
  placed_alone layout (field_address t path result) (field_address t path operand).
Proof. intros layout result operand t path is_placed. destruct layout; cbn in *; congruence. Qed.

(* ---- Two values and their result: the five placements of two operands ---- *)

Definition placed_values {value_type : Type} (layout : placement) (result left right : val)
    (left_value right_value : value_type) : Prop :=
  match layout with
  | all_apart left_share right_share => readable_share left_share /\ readable_share right_share
  | left_is_right operand_share => readable_share operand_share /\ left = right /\ left_value = right_value
  | result_is_left right_share => readable_share right_share /\ result = left
  | result_is_right left_share => readable_share left_share /\ result = right
  | all_the_same => result = left /\ result = right /\ left_value = right_value
  end.

Definition values_before {space : compspecs} (t : type) (layout : placement) (result_share : share)
    (result left right : val) (left_value right_value : reptype t) : mpred :=
  match layout with
  | all_apart left_share right_share =>
      data_at_ result_share t result * data_at left_share t left_value left * data_at right_share t right_value right
  | left_is_right operand_share => data_at_ result_share t result * data_at operand_share t left_value left
  | result_is_left right_share => data_at result_share t left_value result * data_at right_share t right_value right
  | result_is_right left_share => data_at result_share t right_value result * data_at left_share t left_value left
  | all_the_same => data_at result_share t left_value result
  end%logic.

Definition kept_values {space : compspecs} (t : type) (layout : placement) (left right : val)
    (left_value right_value : reptype t) : mpred :=
  match layout with
  | all_apart left_share right_share => data_at left_share t left_value left * data_at right_share t right_value right
  | left_is_right operand_share => data_at operand_share t left_value left
  | result_is_left right_share => data_at right_share t right_value right
  | result_is_right left_share => data_at left_share t left_value left
  | all_the_same => emp
  end%logic.

Definition room_of_values {space : compspecs} (t : type) (layout : placement) (result_share : share) (result : val) :
    mpred :=
  match layout with
  | all_apart _ _ | left_is_right _ => data_at_ result_share t result
  | _ => emp
  end.

Ltac show_values :=
  cbn [placed_values values_before kept_values reading_share_of_left reading_share_of_right room_of_values] in *.

Lemma values_shares_are_readable : forall (value_type : Type) layout result_share result left right
    (left_value right_value : value_type),
  writable_share result_share -> placed_values layout result left right left_value right_value ->
  readable_share (reading_share_of_left layout result_share) /\
  readable_share (reading_share_of_right layout result_share).
Proof.
  intros value_type layout result_share result left right left_value right_value is_writable is_placed.
  apply (reading_shares_are_readable layout result_share result left right [] [] is_writable).
  destruct layout; cbn [placed_values placed] in *; tauto.
Qed.

Lemma placed_values_map : forall (first_type second_type : Type) (change : first_type -> second_type) layout result
    left right
    left_value right_value,
  placed_values layout result left right left_value right_value ->
  placed_values layout result left right (change left_value) (change right_value).
Proof.
  intros. destruct layout; cbn [placed_values] in *; intuition congruence.
Qed.

Lemma split_value : forall (space : compspecs) t sh (value : reptype t) address,
  data_at sh t value address
  = (data_at (fst (slice.cleave sh)) t value address * data_at (snd (slice.cleave sh)) t value address)%logic.
Proof. intros. symmetry. apply data_at_share_join. apply slice.cleave_join. Qed.

Lemma values_can_be_read : forall (space : compspecs) t layout result_share result left right
    (left_value right_value : reptype t),
  placed_values layout result left right left_value right_value ->
  values_before t layout result_share result left right left_value right_value
  = (data_at (reading_share_of_left layout result_share) t left_value left *
     data_at (reading_share_of_right layout result_share) t right_value right *
     room_of_values t layout result_share result)%logic.
Proof.
  intros space t layout result_share result left right left_value right_value is_placed.
  destruct layout; show_values; decompose [and] is_placed; subst; rewrite ?sepcon_emp.
  - apply pred_ext; cancel.
  - rewrite (split_value space t operand_share) at 1. apply pred_ext; cancel.
  - reflexivity.
  - apply sepcon_comm.
  - apply split_value.
Qed.

Lemma values_can_be_written : forall (space : compspecs) t layout result_share result left right
    (left_value right_value : reptype t),
  placed_values layout result left right left_value right_value ->
  (data_at (reading_share_of_left layout result_share) t left_value left *
   data_at (reading_share_of_right layout result_share) t right_value right *
   room_of_values t layout result_share result
  |-- data_at_ result_share t result * kept_values t layout left right left_value right_value)%logic.
Proof.
  intros space t layout result_share result left right left_value right_value is_placed.
  destruct layout; show_values; decompose [and] is_placed; subst; rewrite ?sepcon_emp.
  - cancel.
  - rewrite (split_value space t operand_share). cancel.
  - cancel.
  - cancel.
  - rewrite <- split_value. cancel.
Qed.

(* ---- One of two operands and the result: the placement of the call that reads this operand alone ---- *)

Definition placement_of_left (layout : placement) : unary_placement :=
  match layout with
  | all_apart left_share _ | result_is_right left_share => operand_apart left_share
  | left_is_right operand_share => operand_apart operand_share
  | result_is_left _ | all_the_same => in_place
  end.
Definition placement_of_right (layout : placement) : unary_placement :=
  match layout with
  | all_apart _ right_share | result_is_left right_share => operand_apart right_share
  | left_is_right operand_share => operand_apart operand_share
  | result_is_right _ | all_the_same => in_place
  end.

(* The operand that this call does not read, when it is neither the other one nor the result. *)
Definition untouched_right {space : compspecs} (t : type) (layout : placement) (right : val) (value : reptype t) :
    mpred :=
  match layout with
  | all_apart _ right_share | result_is_left right_share => data_at right_share t value right
  | _ => emp
  end.
Definition untouched_left {space : compspecs} (t : type) (layout : placement) (left : val) (value : reptype t) : mpred
    :=
  match layout with
  | all_apart left_share _ | result_is_right left_share => data_at left_share t value left
  | _ => emp
  end.

Ltac show_one_of_two :=
  cbn [placed_values placed_alone placement_of_left placement_of_right untouched_left untouched_right values_before
       kept_values value_before kept_value] in *.

Lemma placed_left : forall (value_type : Type) layout result left right (left_value right_value : value_type),
  placed_values layout result left right left_value right_value -> placed_alone (placement_of_left layout) result left.
Proof. intros. destruct layout; show_one_of_two; intuition congruence. Qed.

Lemma placed_right : forall (value_type : Type) layout result left right (left_value right_value : value_type),
  placed_values layout result left right left_value right_value -> placed_alone (placement_of_right layout) result
    right.
Proof. intros. destruct layout; show_one_of_two; intuition congruence. Qed.

Lemma left_alone_before : forall (space : compspecs) t layout result_share result left right
    (left_value right_value : reptype t),
  placed_values layout result left right left_value right_value ->
  (values_before t layout result_share result left right left_value right_value
  |-- value_before t (placement_of_left layout) result_share result left left_value *
      untouched_right t layout right right_value)%logic.
Proof.
  intros space t layout result_share result left right left_value right_value is_placed.
  destruct layout; show_one_of_two; decompose [and] is_placed; subst; rewrite ?sepcon_emp; cancel.
Qed.

Lemma left_alone_kept : forall (space : compspecs) t layout result left right (left_value right_value : reptype t),
  placed_values layout result left right left_value right_value ->
  (kept_value t (placement_of_left layout) left left_value * untouched_right t layout right right_value
  |-- kept_values t layout left right left_value right_value)%logic.
Proof.
  intros space t layout result left right left_value right_value is_placed.
  destruct layout; show_one_of_two; decompose [and] is_placed; subst; rewrite ?sepcon_emp, ?emp_sepcon; cancel.
Qed.

Lemma right_alone_before : forall (space : compspecs) t layout result_share result left right
    (left_value right_value : reptype t),
  placed_values layout result left right left_value right_value ->
  (values_before t layout result_share result left right left_value right_value
  |-- value_before t (placement_of_right layout) result_share result right right_value *
      untouched_left t layout left left_value)%logic.
Proof.
  intros space t layout result_share result left right left_value right_value is_placed.
  destruct layout; show_one_of_two; decompose [and] is_placed; subst; rewrite ?sepcon_emp; cancel.
Qed.

Lemma right_alone_kept : forall (space : compspecs) t layout result left right (left_value right_value : reptype t),
  placed_values layout result left right left_value right_value ->
  (kept_value t (placement_of_right layout) right right_value * untouched_left t layout left left_value
  |-- kept_values t layout left right left_value right_value)%logic.
Proof.
  intros space t layout result left right left_value right_value is_placed.
  destruct layout; show_one_of_two; decompose [and] is_placed; subst; rewrite ?sepcon_emp, ?emp_sepcon; cancel.
Qed.

(* ---- The two structures of the additions, element by element ---- *)

Definition common_type : type := Tstruct _p521_common_denominator noattr.
Definition terms_type : type := Tstruct _p521_addition_terms noattr.

Notation common_part field common := (field_address common_type (DOT field) common).
Notation terms_part field terms := (field_address terms_type (DOT field) terms).

(* The two squares, both x and both y. *)
Definition common_at (sh : share) (first_square second_square first_x second_x first_y second_y : list Z)
    (common : val) : mpred :=
  (element_at sh first_square (common_part _first_z_squared common) *
   element_at sh second_square (common_part _second_z_squared common) *
   element_at sh first_x (common_part _first_x common) * element_at sh second_x (common_part _second_x common) *
   element_at sh first_y (common_part _first_y common) * element_at sh second_y (common_part _second_y common))%logic.

(* The first point, the gap of x, twice the gap of y, and four times the square of the first gap. *)
Definition terms_at (sh : share) (first_x first_y x_gap twice_y_gap four_gap_squared : list Z) (terms : val) : mpred :=
  (element_at sh first_x (terms_part _first_x terms) * element_at sh first_y (terms_part _first_y terms) *
   element_at sh x_gap (terms_part _x_gap terms) * element_at sh twice_y_gap (terms_part _twice_y_gap terms) *
   element_at sh four_gap_squared (terms_part _four_gap_squared terms))%logic.

Lemma empty_common_is_its_elements : forall sh common,
  data_at_ sh common_type common
  = (data_at_ sh field_element_type (common_part _first_z_squared common) *
     data_at_ sh field_element_type (common_part _second_z_squared common) *
     data_at_ sh field_element_type (common_part _first_x common) *
     data_at_ sh field_element_type (common_part _second_x common) *
     data_at_ sh field_element_type (common_part _first_y common) *
     data_at_ sh field_element_type (common_part _second_y common))%logic.
Proof.
  intros sh common. change (data_at_ sh common_type common) with (data_at sh common_type (default_val common_type)
    common).
  unfold_data_at (data_at sh common_type _ common). rewrite !field_at_data_at. simpl nested_field_type.
  rewrite !sepcon_assoc. reflexivity.
Qed.

Lemma empty_terms_is_its_elements : forall sh terms,
  data_at_ sh terms_type terms
  = (data_at_ sh field_element_type (terms_part _first_x terms) *
     data_at_ sh field_element_type (terms_part _first_y terms) *
     data_at_ sh field_element_type (terms_part _x_gap terms) *
     data_at_ sh field_element_type (terms_part _twice_y_gap terms) *
     data_at_ sh field_element_type (terms_part _four_gap_squared terms))%logic.
Proof.
  intros sh terms. change (data_at_ sh terms_type terms) with (data_at sh terms_type (default_val terms_type) terms).
  unfold_data_at (data_at sh terms_type _ terms). rewrite !field_at_data_at. simpl nested_field_type.
  rewrite !sepcon_assoc. reflexivity.
Qed.

(* A local structure is given back empty. *)
Lemma common_can_be_forgotten : forall sh first_square second_square first_x second_x first_y second_y common,
  common_at sh first_square second_square first_x second_x first_y second_y common |-- data_at_ sh common_type common.
Proof. intros. rewrite empty_common_is_its_elements. unfold common_at. cancel. Qed.

Lemma terms_can_be_forgotten : forall sh first_x first_y x_gap twice_y_gap four_gap_squared terms,
  terms_at sh first_x first_y x_gap twice_y_gap four_gap_squared terms |-- data_at_ sh terms_type terms.
Proof. intros. rewrite empty_terms_is_its_elements. unfold terms_at. cancel. Qed.
