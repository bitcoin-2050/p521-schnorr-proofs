(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* One element of an array, or two that follow one another, taken apart and put back. Everything is said for any type:
   for a structure, Rocq takes a minute to see that the value of an array is a list. *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.field_at_wand.
Import SingletonHole.
Local Open Scope Z_scope.

Definition array_at {cs : compspecs} (sh : share) (t : type) (count : Z) (values : list (reptype t)) (address : val)
    : mpred :=
  data_at sh (tarray t count) values address.
Definition element_address {cs : compspecs} (t : type) (count place : Z) (address : val) : val :=
  field_address (tarray t count) (SUB place) address.

Lemma array_memory : forall {cs : compspecs} sh t count (values : list (reptype t)) address,
  array_at sh t count values address |-- memory_block sh (sizeof (tarray t count)) address.
Proof. intros. apply data_at_memory_block. Qed.

(* ---- One element ---- *)

(* The array without the element at a place: with any value there, it is whole again. *)
Definition other_elements {cs : compspecs} (sh : share) (t : type) (count place : Z) (values : list (reptype t))
    (address : val) : mpred :=
  array_with_hole sh t place count values address.

Lemma element_apart : forall {cs : compspecs} sh t count (values : list (reptype t)) place address,
  0 <= place < count ->
  array_at sh t count values address
  |-- data_at sh t (Znth place values) (element_address t count place address) *
      other_elements sh t count place values address.
Proof. intros. apply array_with_hole_intro. assumption. Qed.

Lemma element_back : forall {cs : compspecs} sh t count (values : list (reptype t)) place value address,
  data_at sh t value (element_address t count place address) * other_elements sh t count place values address
  |-- array_at sh t count (upd_Znth place values value) address.
Proof. intros. apply array_with_hole_elim. Qed.

(* ---- Two elements that follow one another ---- *)

Lemma neighbours_are_an_array : forall {cs : compspecs} sh t count (first second : reptype t) place address,
  field_compatible (tarray t count) [] address -> 0 <= place -> place + 1 < count ->
  array_at sh t (place + 2 - place) [first; second] (field_address0 (tarray t count) (SUB place) address)
  = (data_at sh t first (element_address t count place address) *
     data_at sh t second (element_address t count (place + 1) address))%logic.
Proof.
  intros cs sh t count first second place address is_compatible is_natural has_next.
  unfold array_at, element_address. replace (place + 2 - place) with 2 by lia.
  change [first; second] with ([first] ++ [second]).
  rewrite (split2_data_at_Tarray_app 1 2) by reflexivity.
  rewrite (data_at_singleton_array_eq sh t first) by reflexivity.
  change (2 - 1) with 1. rewrite (data_at_singleton_array_eq sh t second) by reflexivity.
  destruct (proj1 (field_compatible_Tarray_split t place count address ltac:(lia)) is_compatible) as [_ rest_there].
  rewrite !field_compatible0_field_address0 in * by auto with field_compatible.
  rewrite !field_compatible_field_address by auto with field_compatible.
  rewrite offset_offset_val. do 3 f_equal.
  change (nested_field_offset (tarray t count) (SUB place)) with (0 + sizeof t * place).
  change (nested_field_offset (tarray t count) (SUB (place + 1))) with (0 + sizeof t * (place + 1)).
  change (nested_field_offset (tarray t 2) (SUB 1)) with (0 + sizeof t * 1). lia.
Qed.

Lemma neighbours_changed : forall {A : Type} (values : list A) place first second,
  0 <= place < Zlength values - 1 ->
  sublist 0 place values ++ [first; second] ++ sublist (place + 2) (Zlength values) values
  = upd_Znth (place + 1) (upd_Znth place values first) second.
Proof.
  intros A values place first second is_place.
  rewrite (upd_Znth_unfold _ (place + 1)) by (rewrite upd_Znth_Zlength; lia).
  rewrite upd_Znth_Zlength by lia.
  rewrite (sublist_upd_Znth_r values place (place + 1 + 1) (Zlength values)) by lia.
  rewrite (upd_Znth_unfold _ place) by lia.
  rewrite (app_assoc (sublist 0 place values) [first]).
  rewrite sublist_app1 by (rewrite ?Zlength_app, ?Zlength_sublist, ?Zlength_cons, ?Zlength_nil; lia).
  rewrite (sublist_same 0 (place + 1) (sublist 0 place values ++ [first]))
    by (rewrite ?Zlength_app, ?Zlength_sublist, ?Zlength_cons, ?Zlength_nil; lia).
  rewrite <- !app_assoc. replace (place + 1 + 1) with (place + 2) by lia. reflexivity.
Qed.

Definition other_than_neighbours {cs : compspecs} (sh : share) (t : type) (count place : Z)
    (values : list (reptype t)) (address : val) : mpred :=
  !!field_compatible (tarray t count) [] address &&
  SegmentHole.array_with_hole sh t place (place + 2) count values address.

Lemma neighbours_apart : forall {cs : compspecs} {inhabited : forall t, Inhabitant (reptype t)} sh t count
    (values : list (reptype t)) place address,
  Zlength values = count -> 0 <= place -> place + 1 < count ->
  array_at sh t count values address
  |-- data_at sh t (Znth place values) (element_address t count place address) *
      data_at sh t (Znth (place + 1) values) (element_address t count (place + 1) address) *
      other_than_neighbours sh t count place values address.
Proof.
  intros cs inhabited sh t count values place address has_all is_natural has_next. unfold other_than_neighbours.
  unfold array_at at 1. assert_PROP (field_compatible (tarray t count) [] address) as is_compatible by entailer!.
  rewrite prop_true_andp by exact is_compatible.
  eapply derives_trans; [apply (SegmentHole.array_with_hole_intro sh t place (place + 2) count); lia|].
  rewrite <- neighbours_are_an_array by assumption.
  replace (sublist place (place + 2) values) with [Znth place values; Znth (place + 1) values];
    [apply derives_refl|].
  rewrite (sublist_split place (place + 1) (place + 2)) by lia.
  replace (place + 2) with (place + 1 + 1) by lia. rewrite !sublist_len_1 by lia. reflexivity.
Qed.

Lemma neighbours_back : forall {cs : compspecs} sh t count (values : list (reptype t)) place first second address,
  Zlength values = count -> 0 <= place -> place + 1 < count ->
  data_at sh t first (element_address t count place address) *
  data_at sh t second (element_address t count (place + 1) address) *
  other_than_neighbours sh t count place values address
  |-- array_at sh t count (upd_Znth (place + 1) (upd_Znth place values first) second) address.
Proof.
  intros cs sh t count values place first second address has_all is_natural has_next. unfold other_than_neighbours.
  Intros. rewrite <- neighbours_are_an_array by assumption.
  eapply derives_trans; [apply (SegmentHole.array_with_hole_elim sh t place (place + 2) count)|].
  unfold splice_into_list. rewrite neighbours_changed by lia. apply derives_refl.
Qed.

(* ---- The same for an array that holds numbers ---- *)

Lemma number_apart : forall {cs : compspecs} {Number : Type} {default : Inhabitant Number} sh t count
    (value_of : Number -> reptype t) (numbers : list Number) place address,
  Zlength numbers = count -> 0 <= place < count ->
  array_at sh t count (map value_of numbers) address
  |-- data_at sh t (value_of (Znth place numbers)) (element_address t count place address) *
      other_elements sh t count place (map value_of numbers) address.
Proof.
  intros cs Number default sh t count value_of numbers place address has_all is_place.
  eapply derives_trans; [apply element_apart; exact is_place|]. rewrite Znth_map by lia. apply derives_refl.
Qed.

Lemma number_back : forall {cs : compspecs} {Number : Type} sh t count (value_of : Number -> reptype t)
    (numbers : list Number) place number address,
  data_at sh t (value_of number) (element_address t count place address) *
  other_elements sh t count place (map value_of numbers) address
  |-- array_at sh t count (map value_of (upd_Znth place numbers number)) address.
Proof. intros. rewrite <- upd_Znth_map. apply element_back. Qed.

Lemma two_numbers_apart : forall {cs : compspecs} {Number : Type} {default : Inhabitant Number} sh t count
    (value_of : Number -> reptype t) (numbers : list Number) place address,
  Zlength numbers = count -> 0 <= place -> place + 1 < count ->
  array_at sh t count (map value_of numbers) address
  |-- data_at sh t (value_of (Znth place numbers)) (element_address t count place address) *
      data_at sh t (value_of (Znth (place + 1) numbers)) (element_address t count (place + 1) address) *
      other_than_neighbours sh t count place (map value_of numbers) address.
Proof.
  intros cs Number default sh t count value_of numbers place address has_all is_natural has_next.
  eapply derives_trans; [apply (neighbours_apart sh t count (map value_of numbers) place); rewrite ?Zlength_map; lia|].
  rewrite !Znth_map by lia. apply derives_refl.
Qed.

Lemma two_numbers_back : forall {cs : compspecs} {Number : Type} sh t count (value_of : Number -> reptype t)
    (numbers : list Number) place first second address,
  Zlength numbers = count -> 0 <= place -> place + 1 < count ->
  data_at sh t (value_of first) (element_address t count place address) *
  data_at sh t (value_of second) (element_address t count (place + 1) address) *
  other_than_neighbours sh t count place (map value_of numbers) address
  |-- array_at sh t count (map value_of (upd_Znth (place + 1) (upd_Znth place numbers first) second)) address.
Proof. intros. rewrite <- !upd_Znth_map. apply neighbours_back; rewrite ?Zlength_map; lia. Qed.

(* ---- An array that a loop fills ---- *)

(* The first elements are written, the others hold anything. *)
Definition filled_array_at {cs : compspecs} {Number : Type} (sh : share) (t : type) (count : Z)
    (value_of : Number -> reptype t) (numbers : list Number) (place : Z) (address : val) : mpred :=
  array_at sh t count (map value_of (sublist 0 place numbers) ++ Zrepeat (default_val t) (count - place)) address.

Lemma nothing_filled : forall {cs : compspecs} {Number : Type} sh t count (value_of : Number -> reptype t) numbers
    address,
  data_at_ sh (tarray t count) address = filled_array_at sh t count value_of numbers 0 address.
Proof.
  intros. unfold filled_array_at, array_at. rewrite sublist_nil, data_at__tarray, Z.sub_0_r. reflexivity.
Qed.

Lemma everything_filled : forall {cs : compspecs} {Number : Type} sh t count (value_of : Number -> reptype t) numbers
    address,
  Zlength numbers = count ->
  filled_array_at sh t count value_of numbers count address = array_at sh t count (map value_of numbers) address.
Proof.
  intros. unfold filled_array_at. rewrite Z.sub_diag, sublist_same by lia.
  change (Zrepeat (default_val t) 0) with (@nil (reptype t)). now rewrite app_nil_r.
Qed.

Lemma prefix_step : forall {A B : Type} {inhabited_first : Inhabitant A} (written : A -> B) (unset : B)
    (numbers : list A) count place, Zlength numbers = count -> 0 <= place < count ->
  upd_Znth place (map written (sublist 0 place numbers) ++ Zrepeat unset (count - place)) (written (Znth place numbers))
  = map written (sublist 0 (place + 1) numbers) ++ Zrepeat unset (count - (place + 1)).
Proof.
  intros A B inhabited_first written unset numbers count place has_all is_place.
  assert (Inhabitant B) by exact unset. list_solve.
Qed.

(* The next element, that anything may hold, and the array once it is written. *)
Definition array_to_fill {cs : compspecs} {Number : Type} (sh : share) (t : type) (count : Z)
    (value_of : Number -> reptype t) (numbers : list Number) (place : Z) (address : val) : mpred :=
  other_elements sh t count place (map value_of (sublist 0 place numbers) ++ Zrepeat (default_val t) (count - place))
    address.

Lemma empty_element_apart : forall {cs : compspecs} {Number : Type} sh t count (value_of : Number -> reptype t) numbers
    place address, 0 <= place < count ->
  filled_array_at sh t count value_of numbers place address
  |-- data_at_ sh t (element_address t count place address) *
      array_to_fill sh t count value_of numbers place address.
Proof.
  intros. unfold filled_array_at. eapply derives_trans; [apply element_apart; eassumption|].
  apply sepcon_derives; [apply data_at_data_at_ | apply derives_refl].
Qed.

Lemma filled_element_back : forall {cs : compspecs} {Number : Type} {inhabited : Inhabitant Number} sh t count
    (value_of : Number -> reptype t) numbers place address, Zlength numbers = count -> 0 <= place < count ->
  data_at sh t (value_of (Znth place numbers)) (element_address t count place address) *
  array_to_fill sh t count value_of numbers place address
  |-- filled_array_at sh t count value_of numbers (place + 1) address.
Proof.
  intros. unfold array_to_fill. eapply derives_trans; [apply element_back|].
  rewrite prefix_step by assumption. apply derives_refl.
Qed.
