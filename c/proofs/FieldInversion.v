(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The inverse of the field in C, `p521_field_invert` of src/field.h: the power p - 2, by 524 squarings and 13
   products on the six powers of a local structure, which is wiped at the end. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Program Operands WordPlacement Specs FieldSquare
  FieldChoices FieldRoot RunDoubling.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.

(* The powers of the inversion: six elements, each one a field. *)
Lemma powers_are_their_fields : forall sh powers,
  data_at_ sh inversion_powers_type powers
  = (field_at_ sh inversion_powers_type (DOT _two_ones) powers *
     field_at_ sh inversion_powers_type (DOT _three_ones) powers *
     field_at_ sh inversion_powers_type (DOT _four_ones) powers *
     field_at_ sh inversion_powers_type (DOT _seven_ones) powers *
     field_at_ sh inversion_powers_type (DOT _long_run) powers *
     field_at_ sh inversion_powers_type (DOT _shifted_run) powers)%logic.
Proof.
  intros sh powers.
  unfold data_at_ at 1, field_at_ at 1. unfold_field_at 1%nat.
  unfold field_at_. apply pred_ext; cancel.
Qed.

(* What the inversion knows of each power: the element to an exponent. Kept folded: written out, an exponent
   like 2^512 - 1 is too much for the tactics. *)
Definition has_power (limbs result : list Z) (exponent : Z) : Prop :=
  is_congruent field_prime (limbs_value result) (limbs_value limbs ^ exponent).

Lemma has_power_first : forall limbs, has_power limbs limbs 1.
Proof. intros. unfold has_power, is_congruent. now rewrite Z.pow_1_r. Qed.

Lemma has_power_of_power : forall limbs power result inner outer, 0 <= inner -> 0 <= outer ->
  has_power limbs power inner -> is_field_power outer power result -> has_power limbs result (inner * outer).
Proof.
  intros limbs power result inner outer inner_natural outer_natural is_power [_ is_result].
  exact (power_of_power _ _ _ _ _ inner_natural outer_natural is_power is_result).
Qed.

Lemma has_power_of_product : forall limbs left right result left_exponent right_exponent,
  0 <= left_exponent -> 0 <= right_exponent ->
  has_power limbs left left_exponent -> has_power limbs right right_exponent ->
  is_field_product left right result -> has_power limbs result (left_exponent + right_exponent).
Proof.
  intros limbs left right result left_exponent right_exponent left_natural right_natural is_left is_right
    [_ is_result].
  exact (product_of_powers _ _ _ _ _ _ left_natural right_natural is_left is_right is_result).
Qed.

Lemma has_power_exponent : forall limbs result exponent other_exponent,
  exponent = other_exponent -> has_power limbs result exponent -> has_power limbs result other_exponent.
Proof. intros. subst. assumption. Qed.

Lemma has_power_is_power : forall limbs result exponent,
  has_power limbs result exponent -> is_tight result -> is_field_power exponent limbs result.
Proof. intros limbs result exponent is_power is_tight_result. split; assumption. Qed.

Local Opaque has_power.

(* The arguments of a call that are fields of the powers: their addresses. *)
Ltac field_arguments :=
  match goal with
  | |- _ |-- !! _ =>
      entailer!; simpl; unfold field_address; repeat rewrite if_true by assumption; reflexivity
  end.

Ltac call_with_fields := try field_arguments; call_side_goals.

Lemma long_run_as_field : forall sh limbs powers,
  data_at sh field_element_type (words limbs) (field_address inversion_powers_type (DOT _long_run) powers)
  = field_at sh inversion_powers_type (DOT _long_run) (words limbs) powers.
Proof. intros. rewrite field_at_data_at. reflexivity. Qed.

Lemma shifted_run_as_field : forall sh limbs powers,
  data_at sh field_element_type (words limbs) (field_address inversion_powers_type (DOT _shifted_run) powers)
  = field_at sh inversion_powers_type (DOT _shifted_run) (words limbs) powers.
Proof. intros. rewrite field_at_data_at. reflexivity. Qed.

Lemma empty_shifted_run_as_field : forall sh powers,
  data_at_ sh field_element_type (field_address inversion_powers_type (DOT _shifted_run) powers)
  = field_at_ sh inversion_powers_type (DOT _shifted_run) powers.
Proof. intros. rewrite field_at__data_at_. reflexivity. Qed.


Local Transparent has_power.

Lemma has_power_of_doubled_run : forall limbs run new_run exponent length, 0 <= exponent -> 0 <= length ->
  has_power limbs run exponent ->
  is_congruent field_prime (limbs_value new_run) (limbs_value run ^ 2 ^ length * limbs_value run) ->
  has_power limbs new_run (exponent * 2 ^ length + exponent).
Proof.
  intros limbs run new_run exponent length exponent_natural length_natural is_run is_new.
  unfold has_power, is_congruent in *.
  rewrite is_new, Z.pow_add_r, Z.pow_mul_r by (try apply Z.pow_nonneg; lia).
  rewrite Z.mul_mod, <- Z.mod_pow_l, is_run, Z.mod_pow_l, <- Z.mul_mod by discriminate.
  reflexivity.
Qed.

Local Opaque has_power.

(* The exponent of a run of ones, doubled. *)
Lemma doubled_run_exponent : forall length, 0 <= length ->
  (2 ^ length - 1) * 2 ^ length + (2 ^ length - 1) = 2 ^ (2 * length) - 1.
Proof.
  intros length is_natural. replace (2 * length) with (length + length) by lia.
  rewrite Z.pow_add_r by lia. ring.
Qed.

Lemma inverse_exponent_is : inverse_exponent = ((2 ^ 512 - 1) * 2 ^ 7 + 127) * 2 ^ 2 + 1.
Proof. reflexivity. Qed.

(* The places of the loop of the inversion: the runs of 4, 8, ..., 512 ones. *)
Lemma run_place_cases : forall place, 2 <= place <= 9 ->
  place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/ place = 7 \/ place = 8 \/ place = 9.
Proof. intros. lia. Qed.

Lemma doubled_run_place : forall place, 0 <= place ->
  (2 ^ 2 ^ place - 1) * 2 ^ 2 ^ place + (2 ^ 2 ^ place - 1) = 2 ^ 2 ^ (place + 1) - 1.
Proof.
  intros place is_natural. rewrite doubled_run_exponent by (apply Z.pow_nonneg; lia).
  rewrite Z.pow_add_r by lia. f_equal. f_equal. ring.
Qed.

Lemma fields_are_the_powers : forall sh powers,
  (data_at_ sh field_element_type (field_address inversion_powers_type (DOT _two_ones) powers) *
   data_at_ sh field_element_type (field_address inversion_powers_type (DOT _three_ones) powers) *
   data_at_ sh field_element_type (field_address inversion_powers_type (DOT _four_ones) powers) *
   data_at_ sh field_element_type (field_address inversion_powers_type (DOT _seven_ones) powers) *
   data_at_ sh field_element_type (field_address inversion_powers_type (DOT _long_run) powers) *
   data_at_ sh field_element_type (field_address inversion_powers_type (DOT _shifted_run) powers)
  |-- data_at_ sh inversion_powers_type powers)%logic.
Proof.
  intros sh powers. rewrite powers_are_their_fields, !field_at__data_at_. simpl nested_field_type. cancel.
Qed.

Lemma body_field_invert : semax_body Vprog Gprog f_p521_field_invert field_invert_spec.
Proof.
  start_function.
  rename H into is_tight_element.
  pose proof (has_power_first limbs) as element_power.
  pose proof (tight_limbs_are_words limbs is_tight_element) as element_words.
  change (data_at_ Tsh (Tstruct _p521_inversion_powers noattr) v_powers) with (data_at_ Tsh inversion_powers_type v_powers).
  rewrite (powers_are_their_fields Tsh v_powers).
  assert_PROP (field_compatible inversion_powers_type (DOT _two_ones) v_powers /\
               field_compatible inversion_powers_type (DOT _three_ones) v_powers /\
               field_compatible inversion_powers_type (DOT _four_ones) v_powers /\
               field_compatible inversion_powers_type (DOT _seven_ones) v_powers /\
               field_compatible inversion_powers_type (DOT _long_run) v_powers /\
               field_compatible inversion_powers_type (DOT _shifted_run) v_powers) as fields_compatible
    by entailer!.
  power_as_element _two_ones. power_as_element _three_ones. power_as_element _four_ones.
  power_as_element _seven_ones. power_as_element _long_run. power_as_element _shifted_run.
  destruct fields_compatible as (two_compatible & three_compatible & four_compatible & seven_compatible &
    long_compatible & shifted_compatible).
  (* two ones: element^3 *)
  forward_call (operand_apart element_share, (field_address inversion_powers_type (DOT _two_ones) v_powers), element, Tsh, limbs); call_with_fields.
  Intros squared. rename H into is_squared. pose proof (proj1 is_squared) as squared_tight.
  forward_call (result_is_left element_share, (field_address inversion_powers_type (DOT _two_ones) v_powers), (field_address inversion_powers_type (DOT _two_ones) v_powers), element, Tsh, squared, limbs);
    call_with_fields.
  Intros two_ones. rename H into is_two_ones. pose proof (proj1 is_two_ones) as two_tight.
  pose proof (has_power_of_power _ _ _ 1 2 ltac:(lia) ltac:(lia) element_power is_squared) as squared_power.
  pose proof (has_power_of_product _ _ _ _ (1 * 2) 1 ltac:(lia) ltac:(lia) squared_power element_power
    is_two_ones) as two_power.
  apply (has_power_exponent _ _ _ 3 eq_refl) in two_power.
  clear is_squared is_two_ones squared_power.
  (* three ones: element^7 *)
  forward_call (operand_apart Tsh, (field_address inversion_powers_type (DOT _three_ones) v_powers), (field_address inversion_powers_type (DOT _two_ones) v_powers), Tsh, two_ones); call_with_fields.
  Intros three_squared. rename H into is_three_squared. pose proof (proj1 is_three_squared) as three_squared_tight.
  forward_call (result_is_left element_share, (field_address inversion_powers_type (DOT _three_ones) v_powers), (field_address inversion_powers_type (DOT _three_ones) v_powers), element, Tsh, three_squared,
    limbs); call_with_fields.
  Intros three_ones. rename H into is_three_ones. pose proof (proj1 is_three_ones) as three_tight.
  pose proof (has_power_of_power _ _ _ 3 2 ltac:(lia) ltac:(lia) two_power is_three_squared) as squared_power.
  pose proof (has_power_of_product _ _ _ _ (3 * 2) 1 ltac:(lia) ltac:(lia) squared_power element_power
    is_three_ones) as three_power.
  apply (has_power_exponent _ _ _ 7 eq_refl) in three_power.
  clear is_three_squared is_three_ones squared_power.
  (* four ones: element^15 *)
  forward_call ((field_address inversion_powers_type (DOT _four_ones) v_powers), (field_address inversion_powers_type (DOT _two_ones) v_powers), Tsh, Tsh, two_ones, 2); call_with_fields.
  Intros four_squared. rename H into is_four_squared. pose proof (proj1 is_four_squared) as four_squared_tight.
  forward_call (result_is_left Tsh, (field_address inversion_powers_type (DOT _four_ones) v_powers), (field_address inversion_powers_type (DOT _four_ones) v_powers), (field_address inversion_powers_type (DOT _two_ones) v_powers), Tsh, four_squared,
    two_ones); call_with_fields.
  Intros four_ones. rename H into is_four_ones. pose proof (proj1 is_four_ones) as four_tight.
  pose proof (has_power_of_power _ _ _ 3 (2 ^ 2) ltac:(lia) ltac:(lia) two_power is_four_squared) as squared_power.
  pose proof (has_power_of_product _ _ _ _ (3 * 2 ^ 2) 3 ltac:(lia) ltac:(lia) squared_power two_power
    is_four_ones) as four_power.
  apply (has_power_exponent _ _ _ 15 eq_refl) in four_power.
  clear is_four_squared is_four_ones squared_power.
  (* seven ones: element^127 *)
  forward_call ((field_address inversion_powers_type (DOT _seven_ones) v_powers), (field_address inversion_powers_type (DOT _four_ones) v_powers), Tsh, Tsh, four_ones, 3); call_with_fields.
  Intros seven_squared. rename H into is_seven_squared. pose proof (proj1 is_seven_squared) as seven_squared_tight.
  forward_call (result_is_left Tsh, (field_address inversion_powers_type (DOT _seven_ones) v_powers), (field_address inversion_powers_type (DOT _seven_ones) v_powers), (field_address inversion_powers_type (DOT _three_ones) v_powers), Tsh, seven_squared,
    three_ones); call_with_fields.
  Intros seven_ones. rename H into is_seven_ones. pose proof (proj1 is_seven_ones) as seven_tight.
  pose proof (has_power_of_power _ _ _ 15 (2 ^ 3) ltac:(lia) ltac:(lia) four_power is_seven_squared)
    as squared_power.
  pose proof (has_power_of_product _ _ _ _ (15 * 2 ^ 3) 7 ltac:(lia) ltac:(lia) squared_power three_power
    is_seven_ones) as seven_power.
  clear is_seven_squared is_seven_ones squared_power.
  apply (has_power_exponent _ _ _ 127 eq_refl) in seven_power.
  apply (has_power_exponent _ _ _ (2 ^ (2 ^ 2) - 1) eq_refl) in four_power.
  (* the long run *)
  forward_call (operand_apart Tsh, (field_address inversion_powers_type (DOT _long_run) v_powers), (field_address inversion_powers_type (DOT _four_ones) v_powers), Tsh, four_ones); call_with_fields.
  { split; [cbn [placed_alone]; auto | now apply tight_limbs_are_words]. }
  cbn [kept_operands kept_operand].
  forward_loop (EX place : Z, EX run : list Z,
    PROP (2 <= place <= 9; is_tight run; has_power limbs run (2 ^ 2 ^ place - 1))
    LOCAL (temp _length (Vint (Int.repr (2 ^ place))); lvar _powers (Tstruct _p521_inversion_powers noattr) v_powers;
           temp _inverse inverse; temp _element element)
    SEP (data_at Tsh field_element_type (words run) (field_address inversion_powers_type (DOT _long_run) v_powers);
         data_at_ Tsh field_element_type (field_address inversion_powers_type (DOT _shifted_run) v_powers);
         data_at Tsh field_element_type (words two_ones) (field_address inversion_powers_type (DOT _two_ones) v_powers);
         data_at Tsh field_element_type (words three_ones)
           (field_address inversion_powers_type (DOT _three_ones) v_powers);
         data_at Tsh field_element_type (words four_ones)
           (field_address inversion_powers_type (DOT _four_ones) v_powers);
         data_at Tsh field_element_type (words seven_ones)
           (field_address inversion_powers_type (DOT _seven_ones) v_powers);
         data_at_ inverse_share field_element_type inverse;
         data_at element_share field_element_type (words limbs) element))%assert
  continue: (EX place : Z, EX run : list Z,
    PROP (2 <= place <= 8; is_tight run; has_power limbs run (2 ^ 2 ^ (place + 1) - 1))
    LOCAL (temp _length (Vint (Int.repr (2 ^ place))); lvar _powers (Tstruct _p521_inversion_powers noattr) v_powers;
           temp _inverse inverse; temp _element element)
    SEP (data_at Tsh field_element_type (words run) (field_address inversion_powers_type (DOT _long_run) v_powers);
         data_at_ Tsh field_element_type (field_address inversion_powers_type (DOT _shifted_run) v_powers);
         data_at Tsh field_element_type (words two_ones) (field_address inversion_powers_type (DOT _two_ones) v_powers);
         data_at Tsh field_element_type (words three_ones)
           (field_address inversion_powers_type (DOT _three_ones) v_powers);
         data_at Tsh field_element_type (words four_ones)
           (field_address inversion_powers_type (DOT _four_ones) v_powers);
         data_at Tsh field_element_type (words seven_ones)
           (field_address inversion_powers_type (DOT _seven_ones) v_powers);
         data_at_ inverse_share field_element_type inverse;
         data_at element_share field_element_type (words limbs) element))%assert
  break: (EX run : list Z,
    PROP (is_tight run; has_power limbs run (2 ^ 512 - 1))
    LOCAL (lvar _powers (Tstruct _p521_inversion_powers noattr) v_powers; temp _inverse inverse; temp _element element)
    SEP (data_at Tsh field_element_type (words run) (field_address inversion_powers_type (DOT _long_run) v_powers);
         data_at_ Tsh field_element_type (field_address inversion_powers_type (DOT _shifted_run) v_powers);
         data_at Tsh field_element_type (words two_ones) (field_address inversion_powers_type (DOT _two_ones) v_powers);
         data_at Tsh field_element_type (words three_ones)
           (field_address inversion_powers_type (DOT _three_ones) v_powers);
         data_at Tsh field_element_type (words four_ones)
           (field_address inversion_powers_type (DOT _four_ones) v_powers);
         data_at Tsh field_element_type (words seven_ones)
           (field_address inversion_powers_type (DOT _seven_ones) v_powers);
         data_at_ inverse_share field_element_type inverse;
         data_at element_share field_element_type (words limbs) element))%assert.
  - forward. Exists 2 four_ones. entailer!.
  - Intros place run. rename H into place_fits. rename H0 into run_tight. rename H1 into run_power.
    forward_if.
    + rename H into below_512.
      assert (place_below : place <= 8).
      { destruct (run_place_cases place place_fits) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
          try lia; vm_compute in below_512; discriminate. }
      assert (length_fits : 0 <= 2 ^ place <= Int.max_unsigned).
      { destruct (run_place_cases place place_fits) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
          rep_lia. }
      rewrite long_run_as_field, empty_shifted_run_as_field.
      forward_call (v_powers, Tsh, run, 2 ^ place).
      Intros results. destruct results as [new_run shifted]. cbn [fst snd] in *.
      rename H into new_tight. rename H0 into is_new.
      rewrite <- long_run_as_field, <- shifted_run_as_field.
      Exists place new_run. entailer!.
      rewrite <- doubled_run_place by lia.
      apply (has_power_of_doubled_run _ run); try apply Z.pow_nonneg; try lia; assumption.
      rewrite <- empty_shifted_run_as_field. apply data_at_data_at_.
    + rename H into not_below_512.
      assert (place = 9) as ->.
      { destruct (run_place_cases place place_fits) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
          try reflexivity; exfalso; apply not_below_512; reflexivity. }
      forward. Exists run. entailer!.
  - Intros place run. rename H into place_fits. rename H0 into run_tight. rename H1 into run_power.
    forward. Exists (place + 1) run. entailer!.
    f_equal. f_equal. rewrite Z.pow_add_r by lia. ring.
  - Intros run. rename H into run_tight. rename H0 into run_power.
    forward_call ((field_address inversion_powers_type (DOT _shifted_run) v_powers),
      (field_address inversion_powers_type (DOT _long_run) v_powers), Tsh, Tsh, run, 7); call_with_fields.
    Intros shifted. rename H into is_shifted. pose proof (proj1 is_shifted) as shifted_tight.
    pose proof (has_power_of_power _ _ _ (2 ^ 512 - 1) (2 ^ 7) ltac:(lia) ltac:(lia) run_power is_shifted)
      as shifted_power.
    clear is_shifted.
    sep_apply (data_at_data_at_ Tsh field_element_type (words run)
      (field_address inversion_powers_type (DOT _long_run) v_powers)).
    forward_call (all_apart Tsh Tsh, (field_address inversion_powers_type (DOT _long_run) v_powers),
      (field_address inversion_powers_type (DOT _shifted_run) v_powers),
      (field_address inversion_powers_type (DOT _seven_ones) v_powers), Tsh, shifted, seven_ones);
      call_with_fields.
    Intros long_run. rename H into is_long. pose proof (proj1 is_long) as long_tight. cbn [kept_operands].
    pose proof (has_power_of_product _ _ _ _ ((2 ^ 512 - 1) * 2 ^ 7) 127 ltac:(lia) ltac:(lia) shifted_power
      seven_power is_long) as long_power.
    clear is_long.
    sep_apply (data_at_data_at_ Tsh field_element_type (words shifted)
      (field_address inversion_powers_type (DOT _shifted_run) v_powers)).
    forward_call ((field_address inversion_powers_type (DOT _shifted_run) v_powers),
      (field_address inversion_powers_type (DOT _long_run) v_powers), Tsh, Tsh, long_run, 2); call_with_fields.
    Intros last_shifted. rename H into is_last_shifted. pose proof (proj1 is_last_shifted) as last_shifted_tight.
    pose proof (has_power_of_power _ _ _ ((2 ^ 512 - 1) * 2 ^ 7 + 127) (2 ^ 2) ltac:(lia) ltac:(lia) long_power
      is_last_shifted) as last_shifted_power.
    clear is_last_shifted.
    forward_call (all_apart Tsh element_share, inverse,
      (field_address inversion_powers_type (DOT _shifted_run) v_powers), element, inverse_share, last_shifted,
      limbs); call_with_fields.
    Intros result. rename H into is_result. cbn [kept_operands].
    pose proof (has_power_of_product _ _ _ _ (((2 ^ 512 - 1) * 2 ^ 7 + 127) * 2 ^ 2) 1 ltac:(lia) ltac:(lia)
      last_shifted_power element_power is_result) as result_power.
    destruct is_result as [result_tight _].
    rewrite <- inverse_exponent_is in result_power.
    sep_apply (data_at_data_at_ Tsh field_element_type (words last_shifted)
      (field_address inversion_powers_type (DOT _shifted_run) v_powers)).
    sep_apply (data_at_data_at_ Tsh field_element_type (words long_run)
      (field_address inversion_powers_type (DOT _long_run) v_powers)).
    sep_apply (data_at_data_at_ Tsh field_element_type (words two_ones)
      (field_address inversion_powers_type (DOT _two_ones) v_powers)).
    sep_apply (data_at_data_at_ Tsh field_element_type (words three_ones)
      (field_address inversion_powers_type (DOT _three_ones) v_powers)).
    sep_apply (data_at_data_at_ Tsh field_element_type (words four_ones)
      (field_address inversion_powers_type (DOT _four_ones) v_powers)).
    sep_apply (data_at_data_at_ Tsh field_element_type (words seven_ones)
      (field_address inversion_powers_type (DOT _seven_ones) v_powers)).
    sep_apply (fields_are_the_powers Tsh v_powers).
    rewrite data_at__memory_block. Intros.
    forward_call (v_powers, Tsh, sizeof inversion_powers_type).
    sep_apply (data_at_memory_block Tsh (tarray tuchar (sizeof inversion_powers_type))
      (Zrepeat (Vint Int.zero) (sizeof inversion_powers_type)) v_powers).
    change (sizeof (tarray tuchar (sizeof inversion_powers_type))) with (sizeof inversion_powers_type).
    rewrite memory_block_data_at_ by assumption.
    Exists result. entailer!. now apply has_power_is_power.
Qed.
