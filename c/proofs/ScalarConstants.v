(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The constants of the arithmetic modulo n: what the source writes for zero and for 2^521 - n is what the promises of
   the scalars ask of the memory. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Program Specs Constants ScalarSpecs ScalarArithmeticSpecs.
Local Open Scope Z_scope.

Definition scalar_variables : list (ident * globvar type) :=
  [(_P521_SCALAR_ZERO, v_P521_SCALAR_ZERO); (_P521_ORDER_COMPLEMENT_LIMBS, v_P521_ORDER_COMPLEMENT_LIMBS)].

(* These variables are those of the program, constant, and read without `volatile`. *)
Theorem scalar_constants_are_variables_of_the_program : Forall (fun '(name, variable) =>
  In (name, Gvar variable) (prog_defs prog) /\ gvar_readonly variable = true /\ gvar_volatile variable = false)
  scalar_variables.
Proof.
  unfold prog. rewrite prog_defs_Clight_mkprogram.
  repeat apply Forall_cons; try apply Forall_nil;
    (split; [apply definition_found; vm_compute; reflexivity | split; reflexivity]).
Qed.

(* A scalar is its nine limbs, at the start of a place of its own. *)
Lemma scalar_from_its_limbs : forall sh limbs address, headptr address ->
  data_at sh (tarray tulong 9) (words limbs) address |-- data_at sh scalar_type (words limbs) address.
Proof.
  intros sh limbs address alone.
  assert (fits : field_compatible scalar_type (DOT _limbs) address).
  { apply headptr_field_compatible; [exact alone | reflexivity | split; [exact I | left; reflexivity] | reflexivity |].
    apply la_env_cs_sound; reflexivity. }
  unfold_data_at (data_at sh scalar_type _ address).
  rewrite field_at_data_at, field_address_offset by exact fits.
  simpl nested_field_offset. rewrite isptr_offset_val_zero by (apply headptr_isptr; exact alone). apply derives_refl.
Qed.

Lemma scalar_zero_in_memory : forall gv, headptr (gv _P521_SCALAR_ZERO) ->
  globvar2pred gv (_P521_SCALAR_ZERO, v_P521_SCALAR_ZERO) |-- scalar_zero gv.
Proof.
  intros gv alone.
  assert (zero_written : gvar_init v_P521_SCALAR_ZERO = map Init_int64 (map Int64.repr (limbs_of_number 9 0)))
    by initialisers_match.
  unfold globvar2pred, scalar_zero, scalar_words. cbn [fst snd].
  change (gvar_volatile v_P521_SCALAR_ZERO) with false. change (gvar_readonly v_P521_SCALAR_ZERO) with true.
  cbv iota. cbn [readonly2share]. rewrite zero_written.
  eapply derives_trans; [| apply scalar_from_its_limbs; exact alone].
  destruct alone as [zero_block zero_place]. rewrite zero_place.
  eapply derives_trans; [apply long_words_at_the_start; [apply Z.divide_0_r | reflexivity] |].
  unfold words. rewrite map_map. apply derives_refl.
Qed.

Lemma order_complement_in_memory : forall gv, headptr (gv _P521_ORDER_COMPLEMENT_LIMBS) ->
  globvar2pred gv (_P521_ORDER_COMPLEMENT_LIMBS, v_P521_ORDER_COMPLEMENT_LIMBS) |-- complement_limbs gv.
Proof.
  intros gv [complement_block complement_place].
  assert (complement_written : gvar_init v_P521_ORDER_COMPLEMENT_LIMBS
                               = map Init_int64 (map Int64.repr (limbs_of_number 5 order_complement)))
    by initialisers_match.
  unfold globvar2pred, complement_limbs. cbn [fst snd].
  change (gvar_volatile v_P521_ORDER_COMPLEMENT_LIMBS) with false.
  change (gvar_readonly v_P521_ORDER_COMPLEMENT_LIMBS) with true.
  cbv iota. cbn [readonly2share]. rewrite complement_written, complement_place.
  eapply derives_trans; [apply long_words_at_the_start; [apply Z.divide_0_r | reflexivity] |].
  unfold words. rewrite map_map. apply derives_refl.
Qed.

(* What the two variables hold when the program starts is what the promises ask: zero, and the limbs of 2^521 - n. *)
Theorem scalar_constants_hold_what_the_specification_says : forall gv,
  Forall (fun '(name, _) => headptr (gv name)) scalar_variables ->
  globvars2pred gv scalar_variables |-- scalar_zero gv * complement_limbs gv.
Proof.
  intros gv places. unfold scalar_variables in places. rewrite !Forall_cons_iff in places.
  destruct places as (zero_place & complement_place & _).
  unfold globvars2pred, scalar_variables. cbn [map fold_right]. rewrite sepcon_emp.
  sep_apply (scalar_zero_in_memory gv zero_place). sep_apply (order_complement_in_memory gv complement_place). cancel.
Qed.
