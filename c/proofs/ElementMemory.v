(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* An element of the field is a structure with one member, the array of its limbs: the two have the same
   address and the same content. The code gives `element->limbs` to the functions that work on words. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Program.
Local Open Scope Z_scope.

Lemma element_is_its_limbs : forall sh (limbs : list val) address,
  field_compatible field_element_type [] address ->
  data_at sh field_element_type limbs address = data_at sh (tarray tulong 9) limbs address.
Proof.
  intros sh limbs address is_compatible. unfold field_element_type in *.
  unfold_data_at (data_at sh (Tstruct _p521_field_element noattr) _ address).
  rewrite field_at_data_at.
  rewrite field_compatible_field_address by auto with field_compatible.
  change (nested_field_offset _ _) with 0.
  rewrite isptr_offset_val_zero by apply is_compatible. reflexivity.
Qed.

Lemma empty_element_is_empty_limbs : forall sh address,
  field_compatible field_element_type [] address ->
  data_at_ sh field_element_type address = data_at_ sh (tarray tulong 9) address.
Proof.
  intros sh address is_compatible. rewrite data_at__tarray.
  exact (element_is_its_limbs sh (Zrepeat Vundef 9) address is_compatible).
Qed.
