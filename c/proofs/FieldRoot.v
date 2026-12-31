(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The square root of the field in C, `p521_field_sqrt` of src/field.h: the power (p + 1) / 4, squared back
   to find out whether it is a root. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Program Operands Specs FieldSquare.
Local Open Scope Z_scope.

(* ---- Powers: the inverse and the square root ---- *)

Lemma power_of_power : forall value power result inner outer, 0 <= inner -> 0 <= outer ->
  is_congruent field_prime power (value ^ inner) -> is_congruent field_prime result (power ^ outer) ->
  is_congruent field_prime result (value ^ (inner * outer)).
Proof.
  unfold is_congruent. intros value power result inner outer inner_natural outer_natural is_power is_result.
  rewrite is_result, Z.pow_mul_r by assumption.
  rewrite <- (Z.mod_pow_l power), is_power, Z.mod_pow_l. reflexivity.
Qed.

Lemma product_of_powers : forall value left right result left_exponent right_exponent,
  0 <= left_exponent -> 0 <= right_exponent ->
  is_congruent field_prime left (value ^ left_exponent) -> is_congruent field_prime right (value ^ right_exponent) ->
  is_congruent field_prime result (left * right) ->
  is_congruent field_prime result (value ^ (left_exponent + right_exponent)).
Proof.
  unfold is_congruent. intros value left right result left_exponent right_exponent left_natural right_natural
    is_left is_right is_result.
  rewrite is_result, Z.pow_add_r, Z.mul_mod, is_left, is_right, <- Z.mul_mod by (unfold field_prime; lia).
  reflexivity.
Qed.

Lemma square_root_exponent_is : square_root_exponent = 2 ^ 519.
Proof. reflexivity. Qed.

Lemma body_field_sqrt : semax_body Vprog Gprog f_p521_field_sqrt field_sqrt_spec.
Proof.
  start_function.
  rename H into is_tight_element.
  forward_call (v_candidate, element, Tsh, element_share, limbs, 519).
  Intros candidate. rename H into is_candidate.
  forward_call (operand_apart Tsh, v_candidate_squared, v_candidate, Tsh, candidate).
  { cbn [memory_before_alone]. cancel. }
  { split; [cbn [placed_alone]; auto | exact (proj1 is_candidate)]. }
  Intros candidate_squared. rename H into is_squared. cbn [kept_operand].
  forward_call (v_candidate_squared, element, Tsh, element_share, candidate_squared, limbs).
  { exact (proj1 is_squared). }
  set (found := limbs_value candidate_squared mod field_prime =? limbs_value limbs mod field_prime).
  forward_if (found = true).
  - forward. Exists false candidate. entailer!.
    destruct (limbs_value candidate_squared mod field_prime =? limbs_value limbs mod field_prime) eqn:answer_is;
      [discriminate|].
    match goal with
    | root_found : is_congruent field_prime ((_ ^ square_root_exponent) ^ 2) _ |- _ => rename root_found into is_root
    end.
    apply Z.eqb_neq in answer_is. apply answer_is.
    destruct is_candidate as [_ is_power]. destruct is_squared as [_ is_square].
    rewrite square_root_exponent_is in is_root.
    unfold is_congruent in *. rewrite <- is_root, is_square.
    rewrite !Z.pow_2_r, Z.mul_mod, is_power, <- Z.mul_mod by discriminate. reflexivity.
  - forward. entailer!. unfold found in *.
    destruct (limbs_value candidate_squared mod field_prime =? limbs_value limbs mod field_prime);
      [reflexivity|]. exfalso. match goal with not_zero : Int.repr _ <> Int.zero |- _ => apply not_zero end.
    reflexivity.
  - Intros. subst found.
    forward_call (operand_apart Tsh, root, v_candidate, root_share, candidate); cbn [memory_before_alone kept_operand].
    { cancel. }
    { split; [cbn [placed_alone]; auto | now apply tight_limbs_are_words, (proj1 is_candidate)]. }
    forward. Exists true candidate. entailer!.
    destruct is_squared as [_ is_square]. apply Z.eqb_eq in H.
    unfold is_congruent in *. rewrite <- H, is_square. reflexivity.
Qed.
