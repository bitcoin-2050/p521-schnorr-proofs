(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* One step of the inversion in C, `p521_double_run` of src/field.h: a run of ones in the exponent, doubled. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Program Operands WordPlacement Specs FieldChoices FieldRoot.
Local Open Scope Z_scope.

(* A field of the powers of the inversion, seen as an element at its address. *)
Ltac power_as_element name :=
  rewrite ?(field_at_data_at _ inversion_powers_type (DOT name)), ?(field_at__data_at_ _ inversion_powers_type (DOT name));
  change (nested_field_type inversion_powers_type (DOT name)) with field_element_type.


Lemma body_double_run : semax_body Vprog Gprog f_p521_double_run double_run_spec.
Proof.
  start_function.
  rename H into is_tight_run. rename H0 into length_fits.
  assert_PROP (field_compatible inversion_powers_type (DOT _shifted_run) powers /\
               field_compatible inversion_powers_type (DOT _long_run) powers) as fields_compatible by entailer!.
  destruct fields_compatible as [shifted_compatible long_compatible].
  power_as_element _long_run. power_as_element _shifted_run.
  forward_call (field_address inversion_powers_type (DOT _shifted_run) powers,
    field_address inversion_powers_type (DOT _long_run) powers, sh, sh, run_limbs, length).
  Intros shifted. rename H into is_shifted. pose proof (proj1 is_shifted) as shifted_tight.
  forward_call (result_is_right sh, field_address inversion_powers_type (DOT _long_run) powers,
    field_address inversion_powers_type (DOT _shifted_run) powers,
    field_address inversion_powers_type (DOT _long_run) powers, sh, shifted, run_limbs); call_side_goals.
  Intros new_run. rename H into is_new. cbn [kept_operands].
  Exists new_run shifted.
  rewrite (field_at_data_at sh inversion_powers_type (DOT _long_run)),
    (field_at_data_at sh inversion_powers_type (DOT _shifted_run)).
  entailer!. destruct is_new as [is_tight_new is_product]. destruct is_shifted as [_ is_power].
  split; [assumption|]. unfold is_congruent in *. rewrite is_product, Z.mul_mod, is_power, <- Z.mul_mod
    by discriminate. reflexivity.
Qed.
