(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The linear operations of the field in C, from src/field.h and src/limbs.h: zeroing and copying words,
   the difference, the opposite, the double and the small multiples. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks Program Operands PointMemory Specs ElementMemory FieldAdd.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.

Lemma body_zero_words : semax_body Vprog Gprog f_p521_zero_words zero_words_spec.
Proof.
  start_function.
  forward_for_simple_bound count (EX written : Z,
    PROP ()
    LOCAL (temp _words address; temp _word_count (Vlong (Int64.repr count)))
    SEP (data_at sh (tarray tulong count) (words (Zrepeat 0 written) ++ Zrepeat Vundef (count - written))
           address))%assert.
  - entailer!. rewrite data_at__tarray. unfold words. autorewrite with sublist. apply derives_refl.
  - forward. entailer!. apply derives_refl'. f_equal. unfold words. list_solve.
  - entailer!. apply derives_refl'. f_equal. unfold words. list_solve.
Qed.

Lemma body_field_copy : semax_body Vprog Gprog f_p521_field_copy field_copy_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into limbs_fit.
  destruct layout as [element_share|]; cbn [memory_before_alone kept_operand placed_alone] in *.
  - assert_PROP (field_compatible field_element_type [] copy /\ field_compatible field_element_type [] element)
      as are_compatible by entailer!.
    destruct are_compatible as [copy_is_compatible element_is_compatible].
    rewrite empty_element_is_empty_limbs, (element_is_its_limbs element_share) by assumption.
    forward_call (operand_apart element_share, copy, element, copy_share, limbs, 9);
      cbn [value_before kept_value placed_alone].
    { exact (proj1 limbs_fit). }
    rewrite <- !element_is_its_limbs by assumption.
    entailer!.
  - subst element.
    assert_PROP (field_compatible field_element_type [] copy) as is_compatible by entailer!.
    rewrite (element_is_its_limbs copy_share) by assumption.
    forward_call (in_place, copy, copy, copy_share, limbs, 9); cbn [value_before kept_value placed_alone].
    { exact (proj1 limbs_fit). }
    rewrite <- !element_is_its_limbs by assumption.
    entailer!.
Qed.

(* ---- The subtraction: left + 4p - right, limb by limb ---- *)

(* The limbs of 4p, as the code adds them. *)
Definition four_prime_limb (place : Z) : Z :=
  if place =? 8 then 4 * (2 ^ top_limb_bits - 1) else 4 * (2 ^ limb_bits - 1).

Definition limb_differences (left right : list Z) : list Z :=
  map (fun place => Znth place left + four_prime_limb place - Znth place right) [0; 1; 2; 3; 4; 5; 6; 7; 8].

Lemma Zlength_limb_differences : forall left right, Zlength (limb_differences left right) = 9.
Proof. reflexivity. Qed.

Lemma Znth_limb_differences : forall left right place, 0 <= place < 9 ->
  Znth place (limb_differences left right) = Znth place left + four_prime_limb place - Znth place right.
Proof.
  intros left right place is_place.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
          place = 7 \/ place = 8) as cases by lia.
  destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

(* No difference goes below zero or past 64 bits. *)
Lemma limb_differences_fit : forall left right, is_tight left -> is_tight right ->
  nine_words (limb_differences left right).
Proof.
  intros left right left_is_tight right_is_tight.
  destruct left_is_tight as [_ left_fits]. destruct right_is_tight as [_ right_fits].
  split; [reflexivity|]. intros place is_place. rewrite Znth_limb_differences by assumption.
  specialize (left_fits place is_place). specialize (right_fits place is_place).
  change (nth (Z.to_nat place) left 0) with (sum_at left place) in left_fits.
  change (nth (Z.to_nat place) right 0) with (sum_at right place) in right_fits.
  rewrite sum_at_Znth in left_fits, right_fits by lia.
  unfold tight_bound, four_prime_limb, limb_count, limb_bits, top_limb_bits in *.
  change (9 - 1) with 8 in *.
  destruct (place =? 8); lia.
Qed.

(* The differences stand for left + 4p - right. *)
Lemma limbs_value_limb_differences : forall left right, is_tight left -> is_tight right ->
  limbs_value (limb_differences left right) + limbs_value right = limbs_value left + 4 * field_prime.
Proof.
  intros left right [left_nine _] [right_nine _].
  destruct (nine_numbers left left_nine) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
  destruct (nine_numbers right right_nine) as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & ->).
  unfold limb_differences, four_prime_limb. cbn - [Z.pow]. cbn [limbs_value].
  rewrite weight_of_bit_521. unfold top_limb_bits, limb_bits. ring.
Qed.

Theorem carried_differences_are_the_difference : forall left right, is_tight left -> is_tight right ->
  is_field_difference left right (carried_limbs (limb_differences left right)).
Proof.
  intros left right left_is_tight right_is_tight.
  destruct (limb_differences_fit left right left_is_tight right_is_tight) as [_ differences_fit].
  split.
  - apply carried_limbs_tight. intros place is_place.
    unfold limb_count in is_place. rewrite sum_at_Znth by lia. now apply differences_fit.
  - pose proof (carried_limbs_congruent (limb_differences left right) eq_refl) as carried.
    unfold is_congruent in *.
    rewrite Zplus_mod, carried, <- Zplus_mod, limbs_value_limb_differences by assumption.
    apply Z.mod_add. discriminate.
Qed.


Lemma body_field_sub : semax_body Vprog Gprog f_p521_field_sub field_sub_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into left_is_tight. rename H1 into right_is_tight.
  destruct (tight_limbs_fit left_limbs left_is_tight) as [left_nine left_fits].
  destruct (tight_limbs_fit right_limbs right_is_tight) as [right_nine right_fits].
  destruct (reading_shares_are_readable _ difference_share _ _ _ _ _ ltac:(assumption) is_placed)
    as [left_is_readable right_is_readable].
  pose proof (Zlength_limb_differences left_limbs right_limbs) as differences_nine.
  rewrite operands_can_be_read by exact is_placed. Intros.
  forward_for_simple_bound 8 (EX written : Z,
    PROP ()
    LOCAL (temp _difference difference; temp _left left; temp _right right;
           lvar _sums (tarray tulong 9) v_sums)
    SEP (data_at Tsh (tarray tulong 9) (first_words (limb_differences left_limbs right_limbs) written) v_sums;
         data_at (reading_share_of_left layout difference_share) field_element_type (words left_limbs) left;
         data_at (reading_share_of_right layout difference_share) field_element_type (words right_limbs) right;
         room_of_result layout difference_share difference))%assert.
  - entailer!.
  - forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    rewrite !Znth_words by lia.
    forward.
    entailer!.
    apply derives_refl'. f_equal.
    rewrite <- first_words_step by lia. f_equal. f_equal.
    rewrite Znth_limb_differences by lia.
    unfold four_prime_limb. destruct (Z.eqb_spec i 8) as [->|_]; [lia|].
    rewrite low_mask, mul64_repr, add64_repr, sub64_repr. reflexivity.
  - forward.
    { entailer!. simpl. rewrite Znth_words by lia. exact I. }
    forward.
    { entailer!. simpl. rewrite Znth_words by lia. exact I. }
    rewrite !Znth_words by lia.
    forward.
    change (9 - 1) with 8 in *.
    change (Int.unsigned (Int.repr 4)) with 4. change (Int.signed (Int.repr 1)) with 1.
    change (Int.unsigned (Int.repr 57)) with 57. change (Int.unsigned (Int.repr 1)) with 1.
    rewrite top_mask, mul64_repr, add64_repr, sub64_repr.
    change (Int64.repr (Znth 8 left_limbs + 4 * (2 ^ top_limb_bits - 1) - Znth 8 right_limbs))
      with (Int64.repr (Znth 8 (limb_differences left_limbs right_limbs))).
    rewrite (first_words_step _ 8), first_words_all by lia.
    sep_apply (result_can_be_written layout difference_share difference left right left_limbs right_limbs
      is_placed). Intros.
    forward_call (difference, v_sums, difference_share, Tsh, limb_differences left_limbs right_limbs).
    { now apply limb_differences_fit. }
    Exists (carried_limbs (limb_differences left_limbs right_limbs)).
    entailer!. now apply carried_differences_are_the_difference.
Qed.

Lemma zero_limbs_tight : is_tight zero_limbs.
Proof. split; [reflexivity|]. intros place is_place. unfold zero_limbs, tight_bound. simpl.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
          place = 7 \/ place = 8) as cases by (unfold limb_count in is_place; lia).
  destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; simpl; lia.
Qed.

(* The opposite is zero minus the element: where the subtraction finds its operands. *)
Definition placement_of_opposite (layout : unary_placement) : placement :=
  match layout with
  | operand_apart operand_share => all_apart Ers operand_share
  | in_place => result_is_right Ers
  end.

Lemma body_field_negate : semax_body Vprog Gprog f_p521_field_negate field_negate_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into is_tight_element.
  forward_call (placement_of_opposite layout, negated, gv _P521_FIELD_ZERO, element, negated_share,
    zero_limbs, limbs).
  { destruct layout; show_placement_alone; unfold field_constant; cbn [placement_of_opposite memory_before];
      subst; cancel. }
  { split; [|apply zero_limbs_tight].
    destruct layout; show_placement_alone; simpl; auto using readable_Ers. }
  Intros result_limbs. Exists result_limbs.
  destruct layout; show_placement_alone; unfold field_constant; cbn [placement_of_opposite kept_operands];
    entailer!.
Qed.

Lemma body_field_double : semax_body Vprog Gprog f_p521_field_double field_double_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into is_tight_element.
  rewrite twice_the_operand_memory.
  forward_call (twice_the_operand layout, doubled, element, element, doubled_share, limbs, limbs).
  { now apply twice_the_operand_placed. }
  Intros result_limbs. Exists result_limbs.
  rewrite twice_the_operand_kept. entailer!.
  destruct H as [is_tight_result is_sum]. split; [assumption|].
  unfold is_congruent in *. rewrite is_sum. f_equal. ring.
Qed.

(* ---- The small multiples ---- *)

Definition limb_multiples (factor : Z) (limbs : list Z) : list Z := map (fun limb => limb * factor) limbs.

Lemma limb_multiples_fit : forall factor limbs, is_tight limbs -> 0 <= factor <= 16 ->
  nine_words (limb_multiples factor limbs).
Proof.
  intros factor limbs is_tight_element factor_fits.
  destruct (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  unfold limb_multiples. split; [now rewrite Zlength_map|].
  intros place is_place. rewrite Znth_map by lia. specialize (limbs_fit place is_place).
  split; [nia|]. change (2 ^ 64) with (2 ^ 59 * 2 ^ 5). nia.
Qed.

Lemma limbs_value_limb_multiples : forall factor limbs,
  limbs_value (limb_multiples factor limbs) = factor * limbs_value limbs.
Proof. intros factor limbs. induction limbs as [|limb higher_limbs IH]; simpl; [ring|]. rewrite IH. ring. Qed.

Lemma body_field_mul_small : semax_body Vprog Gprog f_p521_field_mul_small field_mul_small_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into is_tight_element. rename H1 into factor_fits.
  destruct (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  pose proof (reading_share_alone_is_readable _ product_share _ _ ltac:(assumption) is_placed) as is_readable.
  pose proof (limb_multiples_fit factor limbs is_tight_element factor_fits) as [multiples_nine multiples_fit].
  rewrite operand_can_be_read by exact is_placed. Intros.
  forward_for_simple_bound 9 (EX written : Z,
    PROP ()
    LOCAL (temp _product product; temp _element element; temp _factor (Vlong (Int64.repr factor));
           lvar _sums (tarray tulong 9) v_sums)
    SEP (data_at Tsh (tarray tulong 9) (first_words (limb_multiples factor limbs) written) v_sums;
         data_at (reading_share_alone layout product_share) field_element_type (words limbs) element;
         room_of_result_alone layout product_share product))%assert.
  - entailer!.
  - forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    rewrite Znth_words by lia.
    forward.
    entailer!. apply derives_refl'. f_equal.
    rewrite <- first_words_step by lia. f_equal. f_equal.
    unfold limb_multiples. now rewrite Znth_map by lia.
  - rewrite first_words_all by assumption.
    sep_apply (result_alone_can_be_written layout product_share product element limbs is_placed). Intros.
    forward_call (product, v_sums, product_share, Tsh, limb_multiples factor limbs).
    { split; assumption. }
    Exists (carried_limbs (limb_multiples factor limbs)).
    entailer!. split.
    + apply carried_limbs_tight. intros place is_place.
      unfold limb_count in is_place. rewrite sum_at_Znth by lia. now apply multiples_fit.
    + pose proof (carried_limbs_congruent (limb_multiples factor limbs)) as carried.
      rewrite limbs_value_limb_multiples in carried. apply carried.
      unfold limb_multiples. rewrite length_map. rewrite Zlength_correct in has_nine. exact has_nine.
Qed.
