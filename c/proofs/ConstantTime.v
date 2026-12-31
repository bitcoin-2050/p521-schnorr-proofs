(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The masks of src/constant_time.h: a bit becomes a mask, a mask chooses a word or an array of words. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Program WordPlacement Specs.
Local Open Scope Z_scope.

Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.

Lemma mask_of_repr : forall is_yes,
  Int64.repr (mask_of is_yes) = if is_yes then Int64.mone else Int64.zero.
Proof.
  intros []; [|reflexivity].
  apply Int64.eqm_samerepr. exists 1. reflexivity.
Qed.

Lemma body_mask_from_bit : semax_body Vprog Gprog f_p521_mask_from_bit mask_from_bit_spec.
Proof.
  start_function.
  forward_call bit.
  { unfold fits_word. lia. }
  forward.
  entailer!. destruct H as [-> | ->]; [reflexivity|].
  change (1 =? 1) with true. rewrite mask_of_repr. reflexivity.
Qed.

(* The top bit of a word or of its opposite is set exactly when the word is not zero. *)
Lemma top_bit_of_word_or_opposite : forall value, fits_word value ->
  Int64.shru (Int64.or (Int64.repr value) (Int64.sub (Int64.repr 0) (Int64.repr value))) (Int64.repr 63)
  = Int64.repr (if value =? 0 then 0 else 1).
Proof.
  intros value value_fits. unfold fits_word in value_fits.
  destruct (Z.eqb_spec value 0) as [-> | is_not_zero]; [reflexivity|].
  rewrite Int64.shru_div_two_p. f_equal.
  change (Int64.unsigned (Int64.repr 63)) with 63.
  rewrite sub64_repr, or64_repr, two_p_correct, !Int64.unsigned_repr_eq.
  change Int64.modulus with (2 ^ 64).
  rewrite <- Z.shiftr_div_pow2 by lia.
  assert (opposite : (0 - value) mod 2 ^ 64 = 2 ^ 64 - value).
  { rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small; lia. }
  assert (or_rest : Z.lor value (0 - value) mod 2 ^ 64 = Z.lor value (2 ^ 64 - value)).
  { rewrite <- opposite, <- !Z.land_ones, Z.land_lor_distr_l by lia.
    f_equal. rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite or_rest.
  assert (or_fits : 0 <= Z.lor value (2 ^ 64 - value) < 2 ^ 64).
  { split; [apply Z.lor_nonneg; lia|].
    destruct (Z.eq_dec (Z.lor value (2 ^ 64 - value)) 0) as [is_zero|]; [rewrite is_zero; lia|].
    apply (Z.log2_lt_cancel _ (2 ^ 64)). rewrite Z.log2_pow2 by lia.
    rewrite Z.log2_lor by lia.
    apply Z.max_lub_lt; apply Z.log2_lt_pow2; lia. }
  rewrite Z.shiftr_lor, !Z.shiftr_div_pow2 by lia.
  assert (value / 2 ^ 63 = 0 \/ value / 2 ^ 63 = 1) as [high | high].
  { assert (0 <= value / 2 ^ 63 < 2) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia). lia. }
  - assert ((2 ^ 64 - value) / 2 ^ 63 = 1).
    { assert (value < 2 ^ 63) by (apply Z.div_small_iff in high; lia).
      symmetry. apply Z.div_unique with (r := 2 ^ 64 - value - 2 ^ 63); lia. }
    rewrite high, H. reflexivity.
  - assert (0 <= (2 ^ 64 - value) / 2 ^ 63 < 2) as [low_bound high_bound]
      by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    rewrite high.
    assert ((2 ^ 64 - value) / 2 ^ 63 = 0 \/ (2 ^ 64 - value) / 2 ^ 63 = 1) as [-> | ->] by lia;
      reflexivity.
Qed.

Lemma body_mask_if_zero : semax_body Vprog Gprog f_p521_mask_if_zero mask_if_zero_spec.
Proof.
  start_function.
  forward.
  rewrite top_bit_of_word_or_opposite by assumption.
  forward_call (if value =? 0 then 1 else 0).
  { entailer!. destruct (value =? 0); reflexivity. }
  { destruct (value =? 0); [right | left]; reflexivity. }
  forward.
  entailer!. destruct (value =? 0); reflexivity.
Qed.

Lemma body_mask_is_yes : semax_body Vprog Gprog f_p521_mask_is_yes mask_is_yes_spec.
Proof. start_function. forward. destruct is_yes; entailer!. Qed.

Lemma body_select_word : semax_body Vprog Gprog f_p521_select_word select_word_spec.
Proof.
  start_function. forward. entailer!. rewrite mask_of_repr.
  destruct is_yes.
  - rewrite Int64.and_commut, Int64.and_mone, Int64.xor_commut, Int64.xor_assoc, Int64.xor_idem, Int64.xor_zero.
    reflexivity.
  - rewrite Int64.and_commut, Int64.and_zero, Int64.xor_zero. reflexivity.
Qed.

(* The words of a list that fit in 64 bits, at one place. *)
Lemma word_at_fits : forall numbers place,
  Forall fits_word numbers -> 0 <= place < Zlength numbers -> fits_word (Znth place numbers).
Proof. intros numbers place all_fit is_place. now apply Forall_Znth. Qed.

(* After `written` places, the selected array holds the words chosen there, then what it held before. *)
Lemma select_step : forall (chosen rest : list Z) written count,
  Zlength chosen = count -> Zlength rest = count -> 0 <= written < count ->
  upd_Znth written (words (sublist 0 written chosen) ++ words (sublist written count rest))
    (Vlong (Int64.repr (Znth written chosen)))
  = words (sublist 0 (written + 1) chosen) ++ words (sublist (written + 1) count rest).
Proof. intros. unfold words. list_solve. Qed.

Lemma select_step_apart : forall (chosen : list Z) written count,
  Zlength chosen = count -> 0 <= written < count ->
  upd_Znth written (words (sublist 0 written chosen) ++ Zrepeat Vundef (count - written))
    (Vlong (Int64.repr (Znth written chosen)))
  = words (sublist 0 (written + 1) chosen) ++ Zrepeat Vundef (count - (written + 1)).
Proof. intros. unfold words. list_solve. Qed.

Lemma unread_word : forall (chosen rest : list Z) written count,
  Zlength chosen = count -> Zlength rest = count -> 0 <= written < count ->
  Znth written (words (sublist 0 written chosen) ++ words (sublist written count rest))
  = Vlong (Int64.repr (Znth written rest)).
Proof. intros. unfold words. list_solve. Qed.

Lemma chosen_word : forall (is_yes : bool) (yes_words no_words : list Z) place,
  (if is_yes then Znth place yes_words else Znth place no_words)
  = Znth place (if is_yes then yes_words else no_words).
Proof. intros [] **; reflexivity. Qed.

Lemma body_select_words : semax_body Vprog Gprog f_p521_select_words select_words_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into yes_count. rename H1 into no_count. rename H2 into count_fits.
  rename H3 into yes_fit. rename H4 into no_fit.
  set (chosen := if is_yes then yes_words else no_words).
  assert (chosen_count : Zlength chosen = count) by (subst chosen; destruct is_yes; assumption).
  destruct layout as [yes_share no_share | no_share | yes_share |]; cbn [words_placed words_before kept_words] in *.
  - destruct is_placed as [yes_readable no_readable].
    forward_for_simple_bound count (EX written : Z,
      PROP ()
      LOCAL (temp _selected selected; temp _mask (Vlong (Int64.repr (mask_of is_yes))); temp _if_yes if_yes;
             temp _if_no if_no; temp _word_count (Vlong (Int64.repr count)))
      SEP (data_at selected_share (tarray tulong count)
             (words (sublist 0 written chosen) ++ Zrepeat Vundef (count - written)) selected;
           data_at yes_share (tarray tulong count) (words yes_words) if_yes;
           data_at no_share (tarray tulong count) (words no_words) if_no))%assert.
    + entailer!. rewrite data_at__tarray. unfold words. autorewrite with sublist. apply derives_refl.
    + forward.
      { entailer!. rewrite Znth_words by lia. exact I. }
      forward.
      { entailer!. rewrite Znth_words by lia. exact I. }
      rewrite !Znth_words by lia.
      forward_call (is_yes, Znth i yes_words, Znth i no_words).
      { split; apply word_at_fits; auto; lia. }
      forward.
      entailer!. rewrite chosen_word. fold chosen. now rewrite select_step_apart by lia.
    + entailer!. unfold words. autorewrite with sublist. apply derives_refl.
  - destruct is_placed as [no_readable ->].
    forward_for_simple_bound count (EX written : Z,
      PROP ()
      LOCAL (temp _selected if_yes; temp _mask (Vlong (Int64.repr (mask_of is_yes))); temp _if_yes if_yes;
             temp _if_no if_no; temp _word_count (Vlong (Int64.repr count)))
      SEP (data_at selected_share (tarray tulong count)
             (words (sublist 0 written chosen) ++ words (sublist written count yes_words)) if_yes;
           data_at no_share (tarray tulong count) (words no_words) if_no))%assert.
    + entailer!. unfold words. autorewrite with sublist. apply derives_refl.
    + forward.
      { entailer!. rewrite unread_word by lia. exact I. }
      rewrite unread_word by lia.
      forward.
      { entailer!. rewrite Znth_words by lia. exact I. }
      rewrite !Znth_words by lia.
      forward_call (is_yes, Znth i yes_words, Znth i no_words).
      { split; apply word_at_fits; auto; lia. }
      forward.
      entailer!. rewrite chosen_word. fold chosen. now rewrite select_step by lia.
    + entailer!. unfold words. autorewrite with sublist. apply derives_refl.
  - destruct is_placed as [yes_readable ->].
    forward_for_simple_bound count (EX written : Z,
      PROP ()
      LOCAL (temp _selected if_no; temp _mask (Vlong (Int64.repr (mask_of is_yes))); temp _if_yes if_yes;
             temp _if_no if_no; temp _word_count (Vlong (Int64.repr count)))
      SEP (data_at selected_share (tarray tulong count)
             (words (sublist 0 written chosen) ++ words (sublist written count no_words)) if_no;
           data_at yes_share (tarray tulong count) (words yes_words) if_yes))%assert.
    + entailer!. unfold words. autorewrite with sublist. apply derives_refl.
    + forward.
      { entailer!. rewrite Znth_words by lia. exact I. }
      rewrite !Znth_words by lia.
      forward.
      { entailer!. rewrite unread_word by lia. exact I. }
      rewrite unread_word by lia.
      forward_call (is_yes, Znth i yes_words, Znth i no_words).
      { split; apply word_at_fits; auto; lia. }
      forward.
      entailer!. rewrite chosen_word. fold chosen. now rewrite select_step by lia.
    + entailer!. unfold words. autorewrite with sublist. apply derives_refl.
  - destruct is_placed as [<- <-]. Intros. rename H into same_words. subst no_words.
    forward_for_simple_bound count (EX written : Z,
      PROP ()
      LOCAL (temp _selected selected; temp _mask (Vlong (Int64.repr (mask_of is_yes))); temp _if_yes selected;
             temp _if_no selected; temp _word_count (Vlong (Int64.repr count)))
      SEP (data_at selected_share (tarray tulong count)
             (words (sublist 0 written yes_words) ++ words (sublist written count yes_words)) selected))%assert.
    + entailer!. unfold words. autorewrite with sublist. apply derives_refl.
    + forward.
      { entailer!. rewrite unread_word by lia. exact I. }
      rewrite unread_word by lia.
      forward.
      { entailer!. rewrite unread_word by lia. exact I. }
      rewrite unread_word by lia.
      forward_call (is_yes, Znth i yes_words, Znth i yes_words).
      { split; apply word_at_fits; auto; lia. }
      forward.
      entailer!. replace (if is_yes then Znth i yes_words else Znth i yes_words) with (Znth i yes_words)
        by (destruct is_yes; reflexivity).
      now rewrite select_step by lia.
    + entailer!. unfold words. autorewrite with sublist. destruct is_yes; apply derives_refl.
Qed.
