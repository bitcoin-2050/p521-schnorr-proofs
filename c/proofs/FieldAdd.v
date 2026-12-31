(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The addition of the field in C, `p521_field_add` of src/field.h, against the statement
   `is_field_sum`. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks Program Operands Specs.
Local Open Scope Z_scope.

(* The sums of the limbs at the same place. *)
Definition limb_sums (left right : list Z) : list Z :=
  map (fun place => Znth place left + Znth place right) [0; 1; 2; 3; 4; 5; 6; 7; 8].

(* ---- Whole numbers and words ---- *)

(* The low bits of a word and a right shift, as a rest and a quotient. *)
Lemma mask_and_shift : forall kept given kept_bits given_bits,
  0 <= kept < 2 ^ 64 -> 0 <= given < 2 ^ 64 -> 0 <= kept_bits < 64 -> 0 <= given_bits < 64 ->
  Int64.add (Int64.and (Int64.repr kept) (Int64.repr (2 ^ kept_bits - 1)))
    (Int64.shru (Int64.repr given) (Int64.repr given_bits))
  = Int64.repr (kept mod 2 ^ kept_bits + given / 2 ^ given_bits).
Proof.
  intros kept given kept_bits given_bits kept_fits given_fits kept_bits_fit given_bits_fit.
  assert (max_word : Int64.max_unsigned = 2 ^ 64 - 1) by reflexivity.
  assert (2 ^ kept_bits < 2 ^ 64) by (apply Z.pow_lt_mono_r; lia).
  assert (0 < 2 ^ kept_bits) by (apply Z.pow_pos_nonneg; lia).
  rewrite and64_repr, Int64.shru_div_two_p, add64_repr.
  rewrite !Int64.unsigned_repr by lia.
  replace (2 ^ kept_bits - 1) with (Z.ones kept_bits) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones, two_p_correct by lia. reflexivity.
Qed.

(* ---- The carry pass ---- *)

Lemma Zlength_carried_limbs : forall numbers, Zlength (carried_limbs numbers) = 9.
Proof. reflexivity. Qed.

Lemma Znth_carried_limbs : forall numbers place,
  0 <= place < 9 -> Znth place (carried_limbs numbers) = carried_limb numbers place.
Proof.
  intros numbers place is_place.
  rewrite <- (nth_carried_limbs numbers place is_place). symmetry. apply sum_at_Znth. lia.
Qed.

(* The word that the code writes at each place is the limb of the carry pass. *)
Lemma lowest_limb_word : forall numbers, nine_words numbers ->
  Int64.add
    (Int64.and (Int64.repr (Znth 0 numbers))
      (Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 58)) (Int64.repr 1)))
    (Int64.shru (Int64.repr (Znth 8 numbers)) (Int64.repr 57))
  = Int64.repr (Znth 0 (carried_limbs numbers)).
Proof.
  intros numbers [has_nine numbers_fit].
  rewrite low_mask, mask_and_shift by (try apply numbers_fit; unfold limb_bits; lia).
  rewrite Znth_carried_limbs by lia. unfold carried_limb. rewrite !sum_at_Znth by lia. reflexivity.
Qed.

Lemma middle_limb_word : forall numbers place, nine_words numbers -> 1 <= place < 8 ->
  Int64.add
    (Int64.and (Int64.repr (Znth place numbers))
      (Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 58)) (Int64.repr 1)))
    (Int64.shru (Int64.repr (Znth (place - 1) numbers)) (Int64.repr 58))
  = Int64.repr (Znth place (carried_limbs numbers)).
Proof.
  intros numbers place [has_nine numbers_fit] is_middle.
  rewrite low_mask, mask_and_shift by (try apply numbers_fit; unfold limb_bits; lia).
  rewrite Znth_carried_limbs by lia. unfold carried_limb. rewrite !sum_at_Znth by lia.
  destruct (Z.eqb_spec place 0); [lia|]. destruct (Z.eqb_spec place 8); [lia|]. reflexivity.
Qed.

Lemma top_limb_word : forall numbers, nine_words numbers ->
  Int64.add
    (Int64.and (Int64.repr (Znth 8 numbers))
      (Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 57)) (Int64.repr 1)))
    (Int64.shru (Int64.repr (Znth 7 numbers)) (Int64.repr 58))
  = Int64.repr (Znth 8 (carried_limbs numbers)).
Proof.
  intros numbers [has_nine numbers_fit].
  rewrite top_mask, mask_and_shift by (try apply numbers_fit; unfold top_limb_bits; lia).
  rewrite Znth_carried_limbs by lia. unfold carried_limb. rewrite !sum_at_Znth by lia. reflexivity.
Qed.

Lemma body_store_sums :
  semax_body Vprog Gprog f_p521_field_store_sums store_sums_spec.
Proof.
  start_function.
  rename H into are_words. pose proof are_words as [has_nine numbers_fit].
  assert (words_length : Zlength (words numbers) = 9) by (unfold words; list_solve).
  pose proof (Zlength_carried_limbs numbers) as limbs_length.
  forward.
  { entailer!. rewrite Znth_words by lia. exact I. }
  forward.
  { entailer!. simpl. rewrite Znth_words by lia. exact I. }
  rewrite !Znth_words by lia.
  forward.
  forward_for_simple_bound 8 (EX written : Z,
    PROP (1 <= written)
    LOCAL (temp _element element; temp _sums sums)
    SEP (data_at element_share field_element_type (first_words (carried_limbs numbers) written) element;
         data_at sums_share (tarray tulong 9) (words numbers) sums))%assert.
  - entailer!. apply derives_refl'. f_equal.
    change (first_words (carried_limbs numbers) 1) with (first_words (carried_limbs numbers) (0 + 1)).
    rewrite <- first_words_step by lia. f_equal. f_equal. now apply lowest_limb_word.
  - forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    rewrite !Znth_words by lia.
    forward.
    entailer!. apply derives_refl'. f_equal.
    rewrite <- first_words_step by lia. f_equal. f_equal. apply middle_limb_word; [assumption | lia].
  - forward.
    { entailer!. simpl. rewrite Znth_words by lia. exact I. }
    forward.
    { entailer!. simpl. rewrite Znth_words by lia. exact I. }
    rewrite !Znth_words by lia.
    forward.
    entailer!. apply derives_refl'. f_equal.
    rewrite <- first_words_all by lia. change 9 with (8 + 1). rewrite <- first_words_step by lia.
    f_equal. f_equal. now apply top_limb_word.
Qed.

(* ---- The addition ---- *)

Lemma Zlength_limb_sums : forall left right, Zlength (limb_sums left right) = 9.
Proof. reflexivity. Qed.

Lemma Znth_limb_sums : forall left right place,
  0 <= place < 9 -> Znth place (limb_sums left right) = Znth place left + Znth place right.
Proof.
  intros left right place is_place.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
          place = 7 \/ place = 8) as cases by lia.
  destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

(* No sum goes past 64 bits. *)
Lemma limb_sums_fit : forall left right, is_tight left -> is_tight right ->
  nine_words (limb_sums left right).
Proof.
  intros left right left_is_tight right_is_tight.
  destruct (tight_limbs_fit left left_is_tight) as [_ left_fits].
  destruct (tight_limbs_fit right right_is_tight) as [_ right_fits].
  split; [reflexivity|]. intros place is_place. rewrite Znth_limb_sums by assumption.
  specialize (left_fits place is_place). specialize (right_fits place is_place). lia.
Qed.

(* The sums stand for the sum. *)
Lemma limbs_value_limb_sums : forall left right, is_tight left -> is_tight right ->
  limbs_value (limb_sums left right) = limbs_value left + limbs_value right.
Proof.
  intros left right [left_nine _] [right_nine _].
  destruct (nine_numbers left left_nine) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
  destruct (nine_numbers right right_nine) as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & ->).
  change (limb_sums _ _) with
    [l0 + r0; l1 + r1; l2 + r2; l3 + r3; l4 + r4; l5 + r5; l6 + r6; l7 + r7; l8 + r8].
  cbn [limbs_value]. ring.
Qed.

(* The function computes the sum of the statement. *)
Theorem carried_sums_are_the_sum : forall left right, is_tight left -> is_tight right ->
  is_field_sum left right (carried_limbs (limb_sums left right)).
Proof.
  intros left right left_is_tight right_is_tight.
  destruct (limb_sums_fit left right left_is_tight right_is_tight) as [_ sums_fit].
  split.
  - apply carried_limbs_tight. intros place is_place.
    unfold limb_count in is_place. rewrite sum_at_Znth by lia. now apply sums_fit.
  - rewrite <- limbs_value_limb_sums by assumption. now apply carried_limbs_congruent.
Qed.

Lemma body_field_add : semax_body Vprog Gprog f_p521_field_add field_add_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into left_is_tight. rename H1 into right_is_tight.
  destruct (tight_limbs_fit left_limbs left_is_tight) as [left_nine left_fits].
  destruct (tight_limbs_fit right_limbs right_is_tight) as [right_nine right_fits].
  destruct (reading_shares_are_readable _ sum_share _ _ _ _ _ ltac:(assumption) is_placed)
    as [left_is_readable right_is_readable].
  pose proof (Zlength_limb_sums left_limbs right_limbs) as sums_nine.
  rewrite operands_can_be_read by exact is_placed. Intros.
  forward_for_simple_bound 9 (EX written : Z,
    PROP ()
    LOCAL (temp _sum sum; temp _left left; temp _right right; lvar _sums (tarray tulong 9) v_sums)
    SEP (data_at Tsh (tarray tulong 9) (first_words (limb_sums left_limbs right_limbs) written) v_sums;
         data_at (reading_share_of_left layout sum_share) field_element_type (words left_limbs) left;
         data_at (reading_share_of_right layout sum_share) field_element_type (words right_limbs) right;
         room_of_result layout sum_share sum))%assert.
  - entailer!.
  - forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    rewrite !Znth_words by lia.
    forward.
    entailer!. apply derives_refl'. f_equal.
    rewrite <- first_words_step by lia. f_equal.
    now rewrite Znth_limb_sums by lia.
  - rewrite first_words_all by lia.
    sep_apply (result_can_be_written layout sum_share sum left right left_limbs right_limbs is_placed). Intros.
    forward_call (sum, v_sums, sum_share, Tsh, limb_sums left_limbs right_limbs).
    { now apply limb_sums_fit. }
    Exists (carried_limbs (limb_sums left_limbs right_limbs)).
    entailer!. now apply carried_sums_are_the_sum.
Qed.
