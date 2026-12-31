(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The constants of the curve: what the source writes for one, for the coefficient b and for the base point is what the
   promises of the points ask of the memory. That these limbs are the numbers of SEC 2 is proved with the export of
   Lean, in `c/import/SameEncodings.v`. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Program Specs Constants PointFormulas.
Local Open Scope Z_scope.

Definition curve_variables : list (ident * globvar type) :=
  [(_P521_FIELD_ONE, v_P521_FIELD_ONE); (_P521_CURVE_B, v_P521_CURVE_B);
   (_P521_GENERATOR_X, v_P521_GENERATOR_X); (_P521_GENERATOR_Y, v_P521_GENERATOR_Y)].

(* These variables are those of the program, constant, and read without `volatile`. *)
Theorem curve_constants_are_variables_of_the_program : Forall (fun '(name, variable) =>
  In (name, Gvar variable) (prog_defs prog) /\ gvar_readonly variable = true /\ gvar_volatile variable = false)
  curve_variables.
Proof.
  unfold prog. rewrite prog_defs_Clight_mkprogram.
  repeat apply Forall_cons; try apply Forall_nil;
    (split; [apply definition_found; vm_compute; reflexivity | split; reflexivity]).
Qed.

Theorem curve_constants_hold_what_the_specification_says : forall gv,
  Forall (fun '(name, _) => headptr (gv name)) curve_variables ->
  globvars2pred gv curve_variables
  |-- field_constant gv _P521_FIELD_ONE one_limbs * field_constant gv _P521_CURVE_B curve_b_limbs *
      field_constant gv _P521_GENERATOR_X generator_x_limbs * field_constant gv _P521_GENERATOR_Y generator_y_limbs.
Proof.
  intros gv places. unfold curve_variables in places. rewrite !Forall_cons_iff in places.
  destruct places as (one_place & b_place & x_place & y_place & _).
  unfold globvars2pred, curve_variables. cbn [map fold_right]. rewrite sepcon_emp.
  sep_apply (field_constant_in_memory gv _P521_FIELD_ONE v_P521_FIELD_ONE one_limbs one_place eq_refl eq_refl
    ltac:(initialisers_match) eq_refl).
  sep_apply (field_constant_in_memory gv _P521_CURVE_B v_P521_CURVE_B curve_b_limbs b_place eq_refl eq_refl
    ltac:(initialisers_match) eq_refl).
  sep_apply (field_constant_in_memory gv _P521_GENERATOR_X v_P521_GENERATOR_X generator_x_limbs x_place eq_refl eq_refl
    ltac:(initialisers_match) eq_refl).
  sep_apply (field_constant_in_memory gv _P521_GENERATOR_Y v_P521_GENERATOR_Y generator_y_limbs y_place eq_refl eq_refl
    ltac:(initialisers_match) eq_refl).
  cancel.
Qed.
