(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The eighteen columns while two loops add the products of the limbs of two numbers, one product at a time. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Specs FieldBytes ScalarSpecs ScalarReading ScalarArithmeticSpecs
  WideValues.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Definition are_limbs (numbers : list Z) : Prop := Forall (fun number => 0 <= number < 2 ^ 58) numbers.

Lemma limb_of_limbs : forall numbers place, are_limbs numbers -> 0 <= place < Zlength numbers ->
  0 <= Znth place numbers < 2 ^ 58.
Proof. intros numbers place all_fit is_place. exact (proj1 (Forall_Znth _ _) all_fit place is_place). Qed.

(* What the columns stand for once `row` limbs of the left are done, and `place` products of the next one. *)
Definition value_so_far (start : Z) (left right : list Z) (row place : Z) : Z :=
  start + limbs_value (sublist 0 row left) * limbs_value right
  + 2 ^ (limb_bits * row) * Znth row left * limbs_value (sublist 0 place right).

(* Each product adds less than 2^116 to a column that starts below 2^58. *)
Definition columns_so_far (start : Z) (left right : list Z) (row place : Z) (numbers : list Z) : Prop :=
  Zlength numbers = 18 /\ limbs_value numbers = value_so_far start left right row place
  /\ Forall (fun number => 0 <= number < 2 ^ 58 + (Zlength right * row + place) * 2 ^ 116) numbers.

Lemma columns_at_start : forall start left right numbers, Zlength numbers = 18 -> limbs_value numbers = start ->
  are_limbs numbers -> columns_so_far start left right 0 0 numbers.
Proof.
  intros start left right numbers has_all is_start all_fit. split; [exact has_all | split].
  - unfold value_so_far. rewrite !sublist_nil. cbn [limbs_value]. rewrite is_start. ring.
  - eapply Forall_impl; [|exact all_fit]. cbv beta. intros. lia.
Qed.

Lemma prefix_with_next : forall numbers place, 0 <= place < Zlength numbers ->
  limbs_value (sublist 0 (place + 1) numbers)
  = limbs_value (sublist 0 place numbers) + 2 ^ (limb_bits * place) * Znth place numbers.
Proof.
  intros numbers place is_place. rewrite (sublist_split 0 place (place + 1)) by lia. rewrite sublist_len_1 by lia.
  rewrite limbs_value_app, Zlength_sublist by lia. cbn [limbs_value]. replace (place - 0) with place by lia. ring.
Qed.

Lemma columns_with_product : forall start left right row place numbers, are_limbs left -> are_limbs right ->
  0 <= row < Zlength left -> 0 <= place < Zlength right -> row + place < 18 ->
  columns_so_far start left right row place numbers ->
  columns_so_far start left right row (place + 1)
    (upd_Znth (row + place) numbers (Znth (row + place) numbers + Znth row left * Znth place right)).
Proof.
  intros start left right row place numbers left_fits right_fits is_row is_place is_column
    (has_all & is_value & all_fit).
  pose proof (limb_of_limbs left row left_fits is_row) as left_limb_fits.
  pose proof (limb_of_limbs right place right_fits is_place) as right_limb_fits.
  split; [rewrite upd_Znth_Zlength; lia | split].
  - rewrite value_with_more, is_value by lia. unfold value_so_far. rewrite prefix_with_next by lia.
    replace (limb_bits * (row + place)) with (limb_bits * row + limb_bits * place) by ring.
    rewrite Z.pow_add_r by (unfold limb_bits; lia). ring.
  - apply Forall_Znth. rewrite upd_Znth_Zlength by lia. intros other is_other.
    pose proof (proj1 (Forall_Znth _ _) all_fit other is_other) as other_fits. cbv beta in other_fits.
    destruct (Z.eq_dec other (row + place)) as [->|not_same].
    + rewrite upd_Znth_same by lia. nia.
    + rewrite upd_Znth_diff by lia. lia.
Qed.

Lemma columns_with_row : forall start left right row numbers, 0 <= row < Zlength left ->
  columns_so_far start left right row (Zlength right) numbers -> columns_so_far start left right (row + 1) 0 numbers.
Proof.
  intros start left right row numbers is_row (has_all & is_value & all_fit). split; [exact has_all | split].
  - rewrite is_value. unfold value_so_far. rewrite prefix_with_next by lia.
    rewrite (sublist_same 0 (Zlength right)) by lia. rewrite sublist_nil. cbn [limbs_value]. ring.
  - eapply Forall_impl; [|exact all_fit]. cbv beta. intros. lia.
Qed.

Lemma columns_at_end : forall start left right numbers, Zlength left * Zlength right <= 81 ->
  columns_so_far start left right (Zlength left) 0 numbers ->
  Zlength numbers = 18 /\ limbs_value numbers = start + limbs_value left * limbs_value right
  /\ Forall (fun number => 0 <= number < 2 ^ 127) numbers.
Proof.
  intros start left right numbers are_few (has_all & is_value & all_fit). split; [exact has_all | split].
  - rewrite is_value. unfold value_so_far. rewrite (sublist_same 0 (Zlength left)) by lia. rewrite sublist_nil.
    cbn [limbs_value]. ring.
  - eapply Forall_impl; [|exact all_fit]. cbv beta. intros. nia.
Qed.

Lemma column_is_natural : forall start left right row place numbers column,
  columns_so_far start left right row place numbers -> 0 <= column < 18 -> 0 <= Znth column numbers.
Proof.
  intros start left right row place numbers column (has_all & _ & all_fit) is_column.
  pose proof (proj1 (Forall_Znth _ _) all_fit column ltac:(lia)) as column_fits. cbv beta in column_fits. lia.
Qed.
