(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The questions on an element in C, from src/field.h: is it zero, is it odd, are two elements equal. Each
   one reads the only form of the element below p. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks Program Operands WordPlacement CanonicalValues Specs
  ElementMemory CanonicalForm.
Local Open Scope Z_scope.

(* ---- Questions on an element: zero, odd, equal ---- *)

Lemma canonical_value : forall limbs canonical, is_canonical_form limbs canonical ->
  limbs_value canonical = limbs_value limbs mod field_prime.
Proof.
  intros limbs canonical [[has_nine [limbs_fit below_prime]] congruent].
  assert (0 <= limbs_value canonical).
  { apply limbs_value_nonneg. eapply Forall_impl; [|exact limbs_fit]. intros limb limb_fits. simpl in limb_fits. lia. }
  unfold is_congruent in congruent. rewrite <- congruent. symmetry. apply Z.mod_small. lia.
Qed.

(* The OR of words, from the first one. *)
Definition or_of_words (numbers : list Z) : Z := fold_left Z.lor numbers 0.

Lemma or_of_words_step : forall numbers place, 0 <= place < Zlength numbers ->
  or_of_words (sublist 0 (place + 1) numbers) = Z.lor (or_of_words (sublist 0 place numbers)) (Znth place numbers).
Proof.
  intros numbers place is_place. unfold or_of_words.
  rewrite (sublist_split 0 place (place + 1)) by lia. rewrite fold_left_app.
  rewrite sublist_len_1 by lia. reflexivity.
Qed.

Lemma lor_below_power : forall left right bits, 0 < bits ->
  0 <= left < 2 ^ bits -> 0 <= right < 2 ^ bits -> 0 <= Z.lor left right < 2 ^ bits.
Proof.
  intros left right bits bits_positive left_fits right_fits.
  split; [apply Z.lor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lor left right) 0) as [is_zero|]; [rewrite is_zero; apply Z.pow_pos_nonneg; lia|].
  apply (Z.log2_lt_cancel _ (2 ^ bits)). rewrite Z.log2_pow2 by lia.
  rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt.
  - destruct (Z.eq_dec left 0) as [-> | ]; [simpl; lia | apply Z.log2_lt_pow2; lia].
  - destruct (Z.eq_dec right 0) as [-> | ]; [simpl; lia | apply Z.log2_lt_pow2; lia].
Qed.

Lemma or_of_words_fits : forall numbers bits, 0 < bits ->
  Forall (fun number => 0 <= number < 2 ^ bits) numbers -> 0 <= or_of_words numbers < 2 ^ bits.
Proof.
  intros numbers bits bits_positive all_fit. unfold or_of_words.
  assert (general : forall start, 0 <= start < 2 ^ bits -> 0 <= fold_left Z.lor numbers start < 2 ^ bits).
  { induction all_fit as [|number others number_fits _ IH]; intros start fits; simpl; [exact fits|].
    apply IH. now apply lor_below_power. }
  apply general. split; [lia | apply Z.pow_pos_nonneg; lia].
Qed.

Lemma or_of_words_zero : forall numbers,
  Forall (fun number => 0 <= number) numbers -> or_of_words numbers = 0 <-> Forall (fun number => number = 0) numbers.
Proof.
  intros numbers all_nonneg. unfold or_of_words.
  assert (general : forall start, 0 <= start ->
    fold_left Z.lor numbers start = 0 <-> start = 0 /\ Forall (fun number => number = 0) numbers).
  { induction all_nonneg as [|number others is_nonneg _ IH]; intros start start_nonneg; simpl.
    - split; [intros ->; split; auto | intros [-> _]; reflexivity].
    - rewrite IH by (apply Z.lor_nonneg; lia). rewrite Z.lor_eq_0_iff.
      split; [intros [[-> ->] rest]; auto | intros [-> all_zero]; inversion all_zero; subst; auto]. }
  rewrite general by lia. tauto.
Qed.

(* A reduced number is zero exactly when its limbs are. *)
Lemma reduced_zero : forall limbs, is_reduced field_prime limbs ->
  (limbs_value limbs = 0 <-> Forall (fun limb => limb = 0) limbs).
Proof.
  intros limbs [has_nine [limbs_fit _]].
  destruct (nine_numbers limbs has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->).
  repeat match goal with fit : Forall _ (_ :: _) |- _ => inversion_clear fit end.
  cbn [limbs_value]. rewrite radix_number in *.
  split.
  - intros is_zero. repeat constructor; lia.
  - intros all_zero. repeat match goal with zero : Forall _ (_ :: _) |- _ => inversion_clear zero end. lia.
Qed.

Local Opaque canonical_of.

Lemma body_field_is_zero : semax_body Vprog Gprog f_p521_field_is_zero field_is_zero_spec.
Proof.
  start_function.
  rename H into is_tight_element.
  forward_call (v_canonical, element, Tsh, sh, limbs).
  Intros canonical. rename H into is_canonical.
  pose proof is_canonical as [[has_nine [canonical_fit below_prime]] _].
  assert (canonical_nine : Zlength canonical = 9) by (rewrite Zlength_correct; unfold limb_count in has_nine; lia).
  forward.
  forward_for_simple_bound 9 (EX place : Z,
    PROP ()
    LOCAL (temp _any_bit (Vlong (Int64.repr (or_of_words (sublist 0 place canonical)))); temp _element element;
           lvar _canonical (tarray tulong 9) v_canonical)
    SEP (data_at Tsh (tarray tulong 9) (words canonical) v_canonical;
         data_at sh field_element_type (words limbs) element))%assert.
  - entailer!.
  - read_word.
    rewrite Znth_words by lia.
    forward.
    entailer!. rewrite or_of_words_step by lia. reflexivity.
  - rewrite sublist_same by lia.
    pose proof (or_of_words_fits canonical limb_bits ltac:(unfold limb_bits; lia) canonical_fit) as or_fits.
    forward_call (or_of_words canonical).
    { unfold fits_word, limb_bits in *. lia. }
    forward_call (or_of_words canonical =? 0).
    forward.
    entailer!. f_equal. f_equal.
    rewrite <- (canonical_value limbs canonical is_canonical).
    destruct (Z.eqb_spec (or_of_words canonical) 0) as [is_zero | is_not_zero];
      destruct (Z.eqb_spec (limbs_value canonical) 0) as [value_zero | value_not_zero]; try reflexivity.
    + exfalso. apply value_not_zero. apply reduced_zero; [exact (proj1 is_canonical)|].
      apply or_of_words_zero; [eapply Forall_impl; [|exact canonical_fit]; intros ? fits; simpl in fits; lia | exact is_zero].
    + exfalso. apply is_not_zero. apply or_of_words_zero; [eapply Forall_impl; [|exact canonical_fit]; intros ? fits; simpl in fits; lia|].
      apply reduced_zero; [exact (proj1 is_canonical) | exact value_zero].
Qed.

(* The parity of a number is the one of its lowest limb: the weights of the others are even. *)
Lemma reduced_parity : forall limbs, Z.of_nat (length limbs) = limb_count ->
  limbs_value limbs mod 2 = Znth 0 limbs mod 2.
Proof.
  intros limbs has_nine.
  destruct (nine_numbers limbs has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->).
  cbn [limbs_value]. change (Znth 0 _) with n0. rewrite radix_number.
  match goal with |- (n0 + 288230376151711744 * ?rest) mod 2 = _ =>
    replace (n0 + 288230376151711744 * rest) with (n0 + (144115188075855872 * rest) * 2) by ring end.
  apply Z.mod_add. discriminate.
Qed.

Lemma body_field_is_odd : semax_body Vprog Gprog f_p521_field_is_odd field_is_odd_spec.
Proof.
  start_function.
  rename H into is_tight_element.
  forward_call (v_canonical, element, Tsh, sh, limbs).
  Intros canonical. rename H into is_canonical.
  pose proof is_canonical as [[has_nine [canonical_fit below_prime]] _].
  assert (canonical_nine : Zlength canonical = 9) by (rewrite Zlength_correct; unfold limb_count in has_nine; lia).
  read_word.
  rewrite Znth_words by lia.
  assert (lowest_fits : 0 <= Znth 0 canonical < 2 ^ limb_bits) by (apply Forall_Znth; try lia; exact canonical_fit).
  forward.
  entailer!.
  rewrite <- (canonical_value limbs canonical is_canonical), reduced_parity by assumption.
  rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned, Int64.modulus, limb_bits in *; simpl; lia).
  change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  assert (0 <= Znth 0 canonical mod 2 < 2) as parity_fits by (apply Z.mod_pos_bound; lia).
  rewrite Int64.Z_mod_modulus_eq. change Int64.modulus with (2 ^ 64). rewrite Z.mod_small by lia.
  destruct (Z.eqb_spec (Znth 0 canonical mod 2) 1) as [is_one | is_not_one].
  - rewrite is_one. reflexivity.
  - assert (Znth 0 canonical mod 2 = 0) as -> by lia. reflexivity.
Qed.

Lemma body_field_equals : semax_body Vprog Gprog f_p521_field_equals field_equals_spec.
Proof.
  start_function.
  rename H into left_is_tight. rename H0 into right_is_tight.
  forward_call (all_apart left_share right_share, v_difference, left, right, Tsh, left_limbs, right_limbs).
  { unfold memory_before. cancel. }
  { cbn [placed]. auto. }
  Intros difference. rename H into is_difference.
  forward_call (v_difference, Tsh, difference).
  { exact (proj1 is_difference). }
  forward.
  unfold kept_operands. entailer!.
  destruct is_difference as [_ is_difference]. unfold is_congruent in is_difference.
  f_equal. f_equal.
  destruct (Z.eqb_spec (limbs_value difference mod field_prime) 0) as [is_zero | is_not_zero];
    destruct (Z.eqb_spec (limbs_value left_limbs mod field_prime) (limbs_value right_limbs mod field_prime))
      as [are_equal | are_different]; try reflexivity.
  - exfalso. apply are_different. rewrite <- is_difference, Zplus_mod, is_zero. simpl.
    now rewrite Z.add_0_l, Z.mod_mod by discriminate.
  - exfalso. apply is_not_zero.
    rewrite are_equal, Zplus_mod in is_difference.
    remember (limbs_value right_limbs mod field_prime) as right_rest.
    remember (limbs_value difference mod field_prime) as difference_rest.
    assert (0 <= right_rest < field_prime) by (subst; apply Z.mod_pos_bound; reflexivity).
    assert (0 <= difference_rest < field_prime) by (subst; apply Z.mod_pos_bound; reflexivity).
    destruct (Z.eq_dec difference_rest 0) as [|nonzero]; [assumption|].
    rewrite Z.mod_eq in is_difference by discriminate.
    assert (field_prime <= difference_rest + right_rest).
    { destruct (Z_lt_dec (difference_rest + right_rest) field_prime); [|lia].
      rewrite Z.div_small in is_difference by lia. lia. }
    assert ((difference_rest + right_rest) / field_prime = 1) as quotient_is.
    { symmetry. apply Z.div_unique with (r := difference_rest + right_rest - field_prime); lia. }
    rewrite quotient_is in is_difference. lia.
Qed.
