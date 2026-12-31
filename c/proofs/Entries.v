(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* One entry of an array in the memory, and the others: what a function needs that is given the address of an entry. *)

Require Import VST.floyd.proofauto.
Local Open Scope Z_scope.
Local Open Scope logic.

Definition entry_address {space : compspecs} (t : type) (count index : Z) (array : val) : val :=
  field_address (tarray t count) [ArraySubsc index] array.

(* The entries on both sides of one of them. *)
Definition other_entries {space : compspecs} (sh : share) (t : type) (count index : Z) (values : list (reptype t))
    (array : val) : mpred :=
  array_at sh (tarray t count) [] 0 index (sublist 0 index values) array *
  array_at sh (tarray t count) [] (index + 1) count (sublist (index + 1) count values) array.

Lemma array_is_entry_and_others {space : compspecs} : forall sh t count index (values : list (reptype t)) array,
  0 <= index < count -> Zlength values = count ->
  data_at sh (tarray t count) values array
  = data_at sh t (Znth index values) (entry_address t count index array) * other_entries sh t count index values array.
Proof.
  intros sh t count index values array is_index has_length.
  assert (is_one : sublist index (index + 1) values = [Znth index values]) by (apply sublist_one; lia).
  unfold data_at at 1.
  rewrite (field_at_Tarray sh (tarray t count) [] t count noattr values values array)
    by (reflexivity || lia || exact I || apply JMeq_refl).
  rewrite (split3seg_array_at sh (tarray t count) [] 0 index (index + 1) count values array)
    by first [lia | rewrite Z.sub_0_r; exact has_length].
  rewrite !Z.sub_0_r. unfold other_entries. rewrite <- sepcon_assoc.
  change (@sublist (reptype (nested_field_type (tarray t count) (SUB 0))) index (index + 1) values)
    with (@sublist (reptype t) index (index + 1) values).
  rewrite is_one, (array_at_len_1 sh (tarray t count) [] index (Znth index values) (Znth index values) array)
    by apply JMeq_refl.
  rewrite field_at_data_at. f_equal. rewrite sepcon_comm. reflexivity.
Qed.

(* Writing an entry leaves the others as they were. *)
Lemma other_entries_after_writing {space : compspecs} : forall sh t count index (values : list (reptype t)) written
    array,
  0 <= index < count -> Zlength values = count ->
  other_entries sh t count index (upd_Znth index values written) array = other_entries sh t count index values array.
Proof.
  intros sh t count index values written array is_index has_length. unfold other_entries.
  now rewrite sublist_upd_Znth_l, sublist_upd_Znth_r by lia.
Qed.

(* Two entries that follow each other, and the others. *)
Definition entries_beside_two {space : compspecs} (sh : share) (t : type) (count index : Z) (values : list (reptype t))
    (array : val) : mpred :=
  array_at sh (tarray t count) [] 0 (index - 1) (sublist 0 (index - 1) values) array *
  array_at sh (tarray t count) [] (index + 1) count (sublist (index + 1) count values) array.

Lemma first_entries_and_one_more {space : compspecs} : forall sh t count before (values : list (reptype t)) array,
  0 <= before < count -> Zlength values = count ->
  array_at sh (tarray t count) [] 0 (before + 1) (sublist 0 (before + 1) values) array
  = array_at sh (tarray t count) [] 0 before (sublist 0 before values) array *
    data_at sh t (Znth before values) (entry_address t count before array).
Proof.
  intros sh t count before values array is_before has_length.
  assert (is_one : sublist before (before + 1) values = [Znth before values]) by (apply sublist_one; lia).
  assert (lower_length : Zlength (sublist 0 (before + 1) values) = before + 1) by (rewrite Zlength_sublist; lia).
  rewrite (split2_array_at sh (tarray t count) [] 0 before (before + 1) (sublist 0 (before + 1) values) array)
    by first [lia | rewrite Z.sub_0_r; exact lower_length].
  rewrite !Z.sub_0_r.
  change (@sublist (reptype (nested_field_type (tarray t count) (SUB 0)))) with (@sublist (reptype t)).
  change (@Zlength (reptype (nested_field_type (tarray t count) (SUB 0)))) with (@Zlength (reptype t)).
  rewrite lower_length, !sublist_sublist by lia. rewrite !Z.add_0_r, is_one.
  rewrite (array_at_len_1 sh (tarray t count) [] before (Znth before values) (Znth before values) array)
    by apply JMeq_refl.
  rewrite field_at_data_at. reflexivity.
Qed.

Lemma array_is_two_entries_and_others {space : compspecs} : forall sh t count index (values : list (reptype t)) array,
  1 <= index < count -> Zlength values = count ->
  data_at sh (tarray t count) values array
  = data_at sh t (Znth index values) (entry_address t count index array) *
    data_at sh t (Znth (index - 1) values) (entry_address t count (index - 1) array) *
    entries_beside_two sh t count index values array.
Proof.
  intros sh t count index values array is_index has_length.
  rewrite (array_is_entry_and_others sh t count index values array) by lia.
  unfold other_entries, entries_beside_two.
  pose proof (first_entries_and_one_more sh t count (index - 1) values array ltac:(lia) has_length) as is_split.
  rewrite Z.sub_add in is_split. rewrite is_split. apply pred_ext; cancel.
Qed.

Lemma two_entries_after_writing {space : compspecs} : forall sh t count index (values : list (reptype t)) written array,
  1 <= index < count -> Zlength values = count ->
  entries_beside_two sh t count index (upd_Znth index values written) array
  = entries_beside_two sh t count index values array.
Proof.
  intros sh t count index values written array is_index has_length. unfold entries_beside_two.
  now rewrite sublist_upd_Znth_l, sublist_upd_Znth_r by lia.
Qed.

(* The address of an entry, as the C computes it. *)
Lemma entry_address_is {space : compspecs} : forall t count index array,
  field_compatible (tarray t count) [ArraySubsc index] array ->
  entry_address t count index array = offset_val (sizeof t * index) array.
Proof.
  intros t count index array is_there. unfold entry_address.
  rewrite field_compatible_field_address by exact is_there. reflexivity.
Qed.

(* An entry that is somewhere is one of the array. *)
Lemma entry_is_there {space : compspecs} : forall t entry_type count index array,
  field_compatible entry_type [] (entry_address t count index array) ->
  field_compatible (tarray t count) [ArraySubsc index] array.
Proof.
  intros t entry_type count index array is_there. unfold entry_address, field_address in is_there.
  if_tac in is_there; [assumption |]. destruct is_there as (impossible & _). destruct impossible.
Qed.
