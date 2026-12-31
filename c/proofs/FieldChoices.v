(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The choices without a branch of the field in C, from src/field.h: one element or another, and an element or
   its opposite, by a mask. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks Program Operands WordPlacement CanonicalValues Specs
  ElementMemory FieldLinear CanonicalForm FieldSquare.
Local Open Scope Z_scope.

(* ---- Choices without a branch ---- *)

(* The conditions of a call that only ask to read the placement. *)
Ltac show_placements :=
  cbn [words_before words_placed memory_before placed memory_before_alone placed_alone kept_operand kept_operands
       kept_words] in *.

Ltac call_side_goals :=
  try solve [show_placements; cancel];
  try solve [show_placements; rewrite prop_true_andp by reflexivity; cancel];
  try solve [show_placements; repeat split; auto using slice.cleave_readable1, slice.cleave_readable2 with share].

Lemma nine_words_all_fit : forall limbs, nine_words limbs -> Forall fits_word limbs.
Proof.
  intros limbs [has_nine limbs_fit]. apply Forall_Znth. intros place is_place. apply limbs_fit. lia.
Qed.

Lemma body_field_select : semax_body Vprog Gprog f_p521_field_select field_select_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into yes_fit. rename H1 into no_fit.
  pose proof (nine_words_all_fit yes_limbs yes_fit) as all_yes_fit.
  pose proof (nine_words_all_fit no_limbs no_fit) as all_no_fit.
  destruct yes_fit as [yes_nine _]. destruct no_fit as [no_nine _].
  assert_PROP (field_compatible field_element_type [] selected) as selected_compatible.
  { destruct layout; cbn [memory_before]; entailer!. }
  destruct layout as [yes_share no_share | operand_share | no_share | yes_share |];
    cbn [placed memory_before kept_operands] in *.
  - destruct is_placed as [yes_readable no_readable].
    assert_PROP (field_compatible field_element_type [] if_yes /\ field_compatible field_element_type [] if_no)
      as are_compatible by entailer!.
    destruct are_compatible as (yes_compatible & no_compatible).
    rewrite empty_element_is_empty_limbs, (element_is_its_limbs yes_share), (element_is_its_limbs no_share)
      by assumption.
    forward_call (words_apart yes_share no_share, selected, if_yes, if_no, selected_share, is_yes, yes_limbs,
      no_limbs, 9); call_side_goals.
    cbn [kept_words]. rewrite <- !element_is_its_limbs by assumption. entailer!.
  - destruct is_placed as (operand_readable & <- & <-).
    assert_PROP (field_compatible field_element_type [] if_yes) as yes_compatible by entailer!.
    rewrite empty_element_is_empty_limbs by assumption.
    rewrite (split_element operand_share), !(element_is_its_limbs (_ (slice.cleave operand_share))) by assumption.
    forward_call (words_apart (fst (slice.cleave operand_share)) (snd (slice.cleave operand_share)), selected,
      if_yes, if_yes, selected_share, is_yes, yes_limbs, yes_limbs, 9); call_side_goals.
    cbn [kept_words]. rewrite <- !element_is_its_limbs by assumption. rewrite <- split_element.
    entailer!; destruct is_yes; apply derives_refl.
  - destruct is_placed as (no_readable & ->).
    assert_PROP (field_compatible field_element_type [] if_no) as no_compatible by entailer!.
    rewrite (element_is_its_limbs selected_share), (element_is_its_limbs no_share) by assumption.
    forward_call (selected_is_yes no_share, if_yes, if_yes, if_no, selected_share, is_yes, yes_limbs, no_limbs, 9); call_side_goals.
    cbn [kept_words]. rewrite <- !element_is_its_limbs by assumption. entailer!.
  - destruct is_placed as (yes_readable & ->).
    assert_PROP (field_compatible field_element_type [] if_yes) as yes_compatible by entailer!.
    rewrite (element_is_its_limbs selected_share), (element_is_its_limbs yes_share) by assumption.
    forward_call (selected_is_no yes_share, if_no, if_yes, if_no, selected_share, is_yes, yes_limbs, no_limbs, 9); call_side_goals.
    cbn [kept_words]. rewrite <- !element_is_its_limbs by assumption. entailer!.
  - destruct is_placed as (<- & <- & <-).
    rewrite (element_is_its_limbs selected_share) by assumption.
    forward_call (one_array_for_all, selected, selected, selected, selected_share, is_yes, yes_limbs, yes_limbs, 9); call_side_goals.
    cbn [kept_words]. rewrite <- !element_is_its_limbs by assumption.
    entailer!; destruct is_yes; apply derives_refl.
Qed.

(* The limbs that the code chooses before its carry: 4p minus the element, or the element. *)
Definition negated_or_kept (is_yes : bool) (limbs : list Z) : list Z :=
  if is_yes then limb_differences zero_limbs limbs else limbs.

Lemma Znth_negated_or_kept : forall is_yes limbs place, 0 <= place < 9 ->
  Znth place (negated_or_kept is_yes limbs)
  = if is_yes then four_prime_limb place - Znth place limbs else Znth place limbs.
Proof.
  intros [] limbs place is_place; unfold negated_or_kept; [|reflexivity].
  rewrite Znth_limb_differences by assumption. unfold zero_limbs.
  rewrite Znth_Zrepeat by lia. ring.
Qed.

Lemma Zlength_negated_or_kept : forall is_yes limbs, Zlength limbs = 9 -> Zlength (negated_or_kept is_yes limbs) = 9.
Proof. intros [] limbs has_nine; [reflexivity | assumption]. Qed.

Lemma body_field_negate_if : semax_body Vprog Gprog f_p521_field_negate_if field_negate_if_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into is_tight_element.
  destruct (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  pose proof (reading_share_alone_is_readable _ result_share _ _ ltac:(assumption) is_placed) as is_readable.
  pose proof (Zlength_negated_or_kept is_yes limbs has_nine) as chosen_nine.
  rewrite operand_can_be_read by exact is_placed. Intros.
  forward_for_simple_bound 9 (EX written : Z,
    PROP ()
    LOCAL (temp _result result; temp _element element; temp _mask (Vlong (Int64.repr (mask_of is_yes)));
           lvar _sums (tarray tulong 9) v_sums)
    SEP (data_at Tsh (tarray tulong 9) (first_words (negated_or_kept is_yes limbs) written) v_sums;
         data_at (reading_share_alone layout result_share) field_element_type (words limbs) element;
         room_of_result_alone layout result_share result))%assert.
  - entailer!.
  - forward_if (PROP ()
      LOCAL (temp _t'1 (Vlong (Int64.repr (four_prime_limb i))); temp _i (Vlong (Int64.repr i));
             temp _result result; temp _element element; temp _mask (Vlong (Int64.repr (mask_of is_yes)));
             lvar _sums (tarray tulong 9) v_sums)
      SEP (data_at Tsh (tarray tulong 9) (first_words (negated_or_kept is_yes limbs) i) v_sums;
           data_at (reading_share_alone layout result_share) field_element_type (words limbs) element;
           room_of_result_alone layout result_share result)).
    + change (Int.unsigned (Int.sub (Int.repr 9) (Int.repr 1))) with 8 in H0.
      assert (is_top : i = 8).
      { destruct (Z.eq_dec i 8) as [|not_top]; [assumption|]. exfalso.
        rewrite Int64.eq_false in H0; [discriminate|]. intros same. apply repr_inj_unsigned64 in same; rep_lia. }
      subst i. forward. entailer!; try (fold_constants; rewrite top_mask, mul64_repr; reflexivity).
    + try change (Int.unsigned (Int.sub (Int.repr 9) (Int.repr 1))) with 8 in H0.
      assert (not_top : i <> 8) by (intros ->; contradiction).
      forward. entailer!.
      unfold four_prime_limb. destruct (Z.eqb_spec i 8); [contradiction|].
      fold_constants. rewrite low_mask, mul64_repr. reflexivity.
    + forward.
      read_word. read_word.
      rewrite Znth_words by lia.
      specialize (limbs_fit i ltac:(lia)).
      assert (four_fits : Znth i limbs <= four_prime_limb i < 2 ^ 64).
      { unfold four_prime_limb. destruct (Z.eqb_spec i 8) as [->|].
        - destruct is_tight_element as [_ top_fits]. specialize (top_fits 8 ltac:(unfold limb_count; lia)).
          change (nth (Z.to_nat 8) limbs 0) with (Znth 8 limbs) in top_fits.
          (* Only this hypothesis: the context holds the promises of every function, which `simpl` would compute. *)
          unfold tight_bound, top_limb_bits in *. simpl in top_fits. lia.
        - unfold limb_bits. lia. }
      forward_call (is_yes, four_prime_limb i - Znth i limbs, Znth i limbs).
      { unfold fits_word. lia. }
      forward.
      entailer!. apply derives_refl'. f_equal.
      rewrite <- first_words_step by lia. f_equal. f_equal.
      rewrite Znth_negated_or_kept by lia. destruct is_yes; reflexivity.
  - rewrite first_words_all by assumption.
    sep_apply (result_alone_can_be_written layout result_share result element limbs is_placed). Intros.
    assert (chosen_fit : nine_words (negated_or_kept is_yes limbs)).
    { destruct is_yes; [apply limb_differences_fit; auto using zero_limbs_tight|].
      now apply tight_limbs_are_words. }
    forward_call (result, v_sums, result_share, Tsh, negated_or_kept is_yes limbs).
    Exists (carried_limbs (negated_or_kept is_yes limbs)).
    entailer!. destruct is_yes.
    + now apply carried_differences_are_the_difference; [apply zero_limbs_tight|].
    + split.
      * apply carried_limbs_tight. intros place is_place.
        unfold limb_count in is_place. rewrite sum_at_Znth by lia. now apply chosen_fit.
      * apply carried_limbs_congruent. rewrite Zlength_correct in has_nine. cbn [negated_or_kept].
        unfold limb_count. lia.
Qed.
