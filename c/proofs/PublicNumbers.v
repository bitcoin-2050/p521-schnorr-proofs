(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The public numbers of a verification in C, from src/wnaf.h: a big-endian number read into nine words, a word,
   a run of bits from any place, and a slice of whole words. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Specs CanonicalForm Int128 FieldBytes ScalarSpecs
  ScalarReading.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.

(* ---- The words of a number ---- *)

Lemma Zlength_public_words : forall value, Zlength (public_words value) = 9.
Proof. intros value. unfold public_words. rewrite Zlength_map. reflexivity. Qed.

Lemma Znth_public_words : forall value place, 0 <= place < 9 ->
  Znth place (public_words value) = public_word value place.
Proof.
  intros value place is_place. unfold public_words.
  rewrite Znth_map by (rewrite Zlength_upto; lia). rewrite Znth_upto by lia. reflexivity.
Qed.

Lemma public_word_fits : forall value place, 0 <= public_word value place < 2 ^ 64.
Proof. intros value place. unfold public_word. apply Z.mod_pos_bound. lia. Qed.

(* Past the ninth word, a number that nine words hold has only zeroes. *)
Lemma public_word_above : forall value place, 0 <= value < public_number_bound -> 9 <= place ->
  public_word value place = 0.
Proof.
  intros value place value_fits is_above. unfold public_word, public_number_bound in *.
  rewrite Z.div_small; [reflexivity |]. split; [lia |].
  apply (Z.lt_le_trans _ (2 ^ 576)); [lia | apply Z.pow_le_mono_r; lia].
Qed.

Lemma body_public_number_word :
  semax_body Vprog Gprog f_p521_public_number_word public_number_word_spec.
Proof.
  start_function.
  rename H into value_fits. rename H0 into place_fits.
  forward_if (temp _t'1 (Vlong (Int64.repr (public_word value place)))).
  - change (Int.unsigned (Int.repr 9)) with 9 in H.
    forward.
    { rewrite Znth_words by (rewrite Zlength_public_words; lia). entailer!. }
    rewrite Znth_words, Znth_public_words by (rewrite ?Zlength_public_words; lia).
    forward. entailer!.
  - change (Int.unsigned (Int.repr 9)) with 9 in H.
    forward.
    entailer!. rewrite public_word_above by (assumption || lia). reflexivity.
  - forward.
Qed.

(* ---- A run of bits ---- *)

(* A number from bit `start` up: the word there shifted down, and the words above it. *)
Lemma number_from_bit : forall value start, 0 <= value -> 0 <= start ->
  value / 2 ^ start
  = public_word value (start / 64) / 2 ^ (start mod 64)
    + 2 ^ (64 - start mod 64) * (value / 2 ^ (64 * (start / 64 + 1))).
Proof.
  intros value start value_natural start_natural.
  pose proof (Z.div_mod start 64 ltac:(lia)) as start_split.
  pose proof (Z.mod_pos_bound start 64 ltac:(lia)) as shift_fits.
  set (place := start / 64) in *. set (shift := start mod 64) in *.
  assert (place_natural : 0 <= place) by (unfold place; apply Z.div_pos; lia).
  assert (whole : value / 2 ^ (64 * place) = public_word value place + 2 ^ 64 * (value / 2 ^ (64 * (place + 1)))).
  { unfold public_word. rewrite (Z.div_mod (value / 2 ^ (64 * place)) (2 ^ 64)) at 1 by lia.
    rewrite Z.div_div, <- Z.pow_add_r by lia. replace (64 * place + 64) with (64 * (place + 1)) by ring. ring. }
  replace (2 ^ start) with (2 ^ (64 * place) * 2 ^ shift) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite <- Z.div_div by lia. rewrite whole.
  replace (2 ^ 64) with (2 ^ (64 - shift) * 2 ^ shift) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite <- Z.mul_assoc, (Z.mul_comm (2 ^ shift)), Z.mul_assoc, Z.div_add by lia. ring.
Qed.

(* What the code keeps of the next word gives the same low bits. *)
Lemma bits_at : forall value start count, 0 <= value -> 0 <= start -> 1 <= count <= 64 ->
  value / 2 ^ start mod 2 ^ count
  = (public_word value (start / 64) / 2 ^ (start mod 64)
     + (if start mod 64 =? 0 then 0 else public_word value (start / 64 + 1) * 2 ^ (64 - start mod 64)))
    mod 2 ^ count.
Proof.
  intros value start count value_natural start_natural count_fits.
  rewrite number_from_bit by assumption.
  pose proof (Z.mod_pos_bound start 64 ltac:(lia)) as shift_fits.
  set (shift := start mod 64) in *. set (above := value / 2 ^ (64 * (start / 64 + 1))).
  destruct (Z.eqb_spec shift 0) as [no_shift | some_shift].
  - rewrite no_shift, Z.sub_0_r, Z.add_0_r.
    replace (2 ^ 64) with (2 ^ (64 - count) * 2 ^ count) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    rewrite <- Z.mul_assoc, (Z.mul_comm (2 ^ count)), Z.mul_assoc, Z.mod_add by lia. reflexivity.
  - unfold public_word at 2. fold above.
    rewrite (Z.div_mod above (2 ^ 64)) at 1 by lia.
    assert (power_split : 2 ^ (64 - shift) * 2 ^ 64 = 2 ^ (64 - shift + 64 - count) * 2 ^ count)
      by (rewrite <- !Z.pow_add_r by lia; f_equal; lia).
    assert (regrouped : 2 ^ (64 - shift) * (2 ^ 64 * (above / 2 ^ 64) + above mod 2 ^ 64)
      = above mod 2 ^ 64 * 2 ^ (64 - shift) + 2 ^ (64 - shift + 64 - count) * (above / 2 ^ 64) * 2 ^ count).
    { transitivity (above mod 2 ^ 64 * 2 ^ (64 - shift) + 2 ^ (64 - shift) * 2 ^ 64 * (above / 2 ^ 64)); [ring |].
      rewrite power_split. ring. }
    rewrite regrouped.
    rewrite Z.add_assoc, Z.mod_add by lia. reflexivity.
Qed.

(* The low bits that the mask (1 << count) - 1 keeps, as the code computes them. *)
Lemma kept_low_bits : forall number count, 0 <= count < 64 ->
  Int64.Z_mod_modulus (Z.land (Int64.unsigned (Int64.repr number))
    (Int64.unsigned (Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr count)) (Int64.repr 1))))
  = number mod 2 ^ count.
Proof.
  intros number count count_fits.
  assert (power_bounds : 1 <= 2 ^ count <= 2 ^ 64)
    by (split; [apply Z.pow_le_mono_r with (a := 2) (b := 0) | apply Z.pow_le_mono_r]; lia).
  rewrite shl_is_product by lia. rewrite sub64_repr, Z.mul_1_l.
  rewrite Int64.Z_mod_modulus_eq, !Int64.unsigned_repr_eq. change Int64.modulus with (2 ^ 64).
  rewrite (Z.mod_small (2 ^ count - 1)) by lia.
  replace (2 ^ count - 1) with (Z.ones count) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (number mod 2 ^ 64) (2 ^ count) ltac:(lia)) as kept_bounds.
  rewrite (Z.mod_small (number mod 2 ^ 64 mod 2 ^ count)) by lia.
  symmetry. apply Zmod_div_mod; [lia | lia |].
  exists (2 ^ (64 - count)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma body_public_number_bits :
  semax_body Vprog Gprog f_p521_public_number_bits public_number_bits_spec.
Proof.
  start_function.
  rename H into value_fits. rename H0 into start_fits. rename H1 into count_fits.
  pose proof (Z.mod_pos_bound start 64 ltac:(lia)) as shift_fits.
  assert (place_fits : 0 <= start / 64 <= Int.max_unsigned)
    by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; rep_lia).
  forward. forward.
  fold_constants. rewrite divu_word, modu_word by rep_lia.
  rewrite Int64.unsigned_repr by rep_lia.
  forward_call (number, sh, value, start / 64).
  forward.
  { entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia. }
  pose proof (public_word_fits value (start / 64)) as word_fits.
  rewrite (Int.unsigned_repr (start mod 64)) by rep_lia.
  rewrite shift_right_word by lia.
  set (low := public_word value (start / 64) / 2 ^ (start mod 64)).
  assert (low_fits : 0 <= low < 2 ^ (64 - start mod 64)).
  { unfold low. split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
    rewrite <- Z.pow_add_r by lia. replace (start mod 64 + (64 - start mod 64)) with 64 by ring. lia. }
  forward_if (temp _bits (Vlong (Int64.repr (low + (if start mod 64 =? 0 then 0
    else public_word value (start / 64 + 1) * 2 ^ (64 - start mod 64)))))).
  - assert (some_shift : start mod 64 <> 0) by (intros no_shift; rewrite no_shift in H; contradiction).
    forward_call (number, sh, value, start / 64 + 1).
    forward.
    { entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia. }
    entailer!.
    pose proof (public_word_fits value (start / 64 + 1)) as next_fits.
    rewrite shl_is_product, Int64.or_commut, or_is_sum by lia.
    destruct (Z.eqb_spec (start mod 64) 0); [contradiction |]. f_equal. f_equal. ring.
  - forward. entailer!.
    rename H into no_shift. rewrite no_shift, Z.eqb_refl, Z.add_0_r. reflexivity.
  - forward.
    { entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia. }
    forward.
    entailer!.
    rewrite kept_low_bits by lia. rewrite (bits_at value start count) by lia. reflexivity.
Qed.

(* ---- A slice of whole words ---- *)

Lemma public_word_of_slice : forall value first_word word_count place,
  0 <= value -> 0 <= first_word -> 0 <= word_count -> 0 <= place ->
  public_word (value / 2 ^ (64 * first_word) mod 2 ^ (64 * word_count)) place
  = if place <? word_count then public_word value (first_word + place) else 0.
Proof.
  intros value first_word word_count place value_natural first_natural count_natural place_natural.
  unfold public_word.
  set (shifted := value / 2 ^ (64 * first_word)).
  assert (shifted_natural : 0 <= shifted) by (apply Z.div_pos; lia).
  destruct (Z.ltb_spec place word_count) as [is_inside | is_outside].
  - rewrite (Z.mod_eq shifted (2 ^ (64 * word_count))) by lia.
    replace (2 ^ (64 * word_count)) with (2 ^ (64 * place) * (2 ^ 64 * 2 ^ (64 * (word_count - place - 1))))
      by (rewrite <- !Z.pow_add_r by lia; f_equal; lia).
    replace (shifted - 2 ^ (64 * place) * (2 ^ 64 * 2 ^ (64 * (word_count - place - 1)))
                       * (shifted / (2 ^ (64 * place) * (2 ^ 64 * 2 ^ (64 * (word_count - place - 1))))))
      with (shifted + (- (2 ^ 64 * 2 ^ (64 * (word_count - place - 1)))
                       * (shifted / (2 ^ (64 * place) * (2 ^ 64 * 2 ^ (64 * (word_count - place - 1))))))
                      * 2 ^ (64 * place)) by ring.
    rewrite Z.div_add by lia.
    replace (- (2 ^ 64 * 2 ^ (64 * (word_count - place - 1)))
             * (shifted / (2 ^ (64 * place) * (2 ^ 64 * 2 ^ (64 * (word_count - place - 1))))))
      with ((- 2 ^ (64 * (word_count - place - 1))
             * (shifted / (2 ^ (64 * place) * (2 ^ 64 * 2 ^ (64 * (word_count - place - 1)))))) * 2 ^ 64)
      by ring.
    rewrite Z.mod_add by lia.
    unfold shifted. rewrite Z.div_div, <- Z.pow_add_r by lia. f_equal. f_equal. f_equal. ring.
  - rewrite (Z.div_small (shifted mod _)); [reflexivity |].
    pose proof (Z.mod_pos_bound shifted (2 ^ (64 * word_count)) ltac:(lia)) as kept_bounds.
    split; [lia |]. apply (Z.lt_le_trans _ (2 ^ (64 * word_count))); [lia |].
    apply Z.pow_le_mono_r; lia.
Qed.

Lemma body_public_number_slice :
  semax_body Vprog Gprog f_p521_public_number_slice public_number_slice_spec.
Proof.
  start_function.
  rename H into value_fits. rename H0 into first_fits. rename H1 into count_fits.
  set (sliced := value / 2 ^ (64 * first_word) mod 2 ^ (64 * word_count)).
  forward_for_simple_bound 9 (EX place : Z,
    PROP ()
    LOCAL (temp _slice slice; temp _number number; temp _first_word (Vlong (Int64.repr first_word));
           temp _word_count (Vlong (Int64.repr word_count)))
    SEP (data_at slice_share public_number_type (first_words (public_words sliced) place) slice;
         data_at number_share public_number_type (words (public_words value)) number))%assert.
  - entailer!.
  - forward_if (temp _t'1 (Vlong (Int64.repr (if i <? word_count then public_word value (first_word + i) else 0)))).
    + forward_call (number, number_share, value, first_word + i).
      forward.
      destruct (Z.ltb_spec i word_count); [| lia]. entailer!.
    + forward.
      destruct (Z.ltb_spec i word_count); [lia |]. entailer!.
    + forward.
      entailer!.
      replace (if i <? word_count then public_word value (first_word + i) else 0)
        with (Znth i (public_words sliced))
        by (rewrite Znth_public_words by lia; unfold sliced; rewrite public_word_of_slice by lia; reflexivity).
      rewrite first_words_step by (rewrite ?Zlength_public_words; lia). apply derives_refl.
  - rewrite first_words_all by (apply Zlength_public_words).
    entailer!.
Qed.

(* ---- A number read from its bytes ---- *)

(* A byte added at bit 8 * position lands in one word: the others do not change. *)
Lemma public_words_with_byte : forall low byte position,
  0 <= low < 2 ^ (8 * position) -> 0 <= byte < 2 ^ 8 -> 0 <= position < 72 ->
  public_words (low + byte * 2 ^ (8 * position))
  = upd_Znth (position / 8) (public_words low)
      (public_word low (position / 8) + byte * 2 ^ (8 * (position mod 8))).
Proof.
  intros low byte position low_fits byte_fits position_fits.
  pose proof (Z.div_mod position 8 ltac:(lia)) as position_split.
  pose proof (Z.mod_pos_bound position 8 ltac:(lia)) as offset_fits.
  set (landing := position / 8) in *. set (offset := position mod 8) in *.
  assert (landing_fits : 0 <= landing < 9)
    by (unfold landing; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (bits_split : 8 * position = 64 * landing + 8 * offset) by lia.
  apply Znth_eq_ext; [rewrite Zlength_upd_Znth, !Zlength_public_words; reflexivity |].
  rewrite Zlength_public_words. intros place is_place.
  rewrite Znth_public_words by lia. unfold public_word.
  destruct (Z.eq_dec place landing) as [-> | not_landing].
  - rewrite upd_Znth_same by (rewrite Zlength_public_words; lia). unfold public_word.
    rewrite bits_split, Z.pow_add_r by lia.
    replace (low + byte * (2 ^ (64 * landing) * 2 ^ (8 * offset)))
      with (low + byte * 2 ^ (8 * offset) * 2 ^ (64 * landing)) by ring.
    rewrite Z.div_add by lia.
    assert (low_below : low / 2 ^ (64 * landing) < 2 ^ (8 * offset)).
    { apply Z.div_lt_upper_bound; [lia |]. rewrite <- Z.pow_add_r, <- bits_split by lia. lia. }
    assert (low_natural : 0 <= low / 2 ^ (64 * landing)) by (apply Z.div_pos; lia).
    assert (sum_fits : low / 2 ^ (64 * landing) + byte * 2 ^ (8 * offset) < 2 ^ 64).
    { apply (Z.lt_le_trans _ (2 ^ (8 * offset) * 2 ^ 8)).
      - nia.
      - rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
    rewrite !Z.mod_small by nia. reflexivity.
  - rewrite upd_Znth_diff by (rewrite ?Zlength_public_words; lia). rewrite Znth_public_words by lia.
    unfold public_word.
    destruct (Z_lt_dec place landing) as [is_below | is_above].
    + replace (2 ^ (8 * position)) with (2 ^ (64 * place) * (2 ^ 64 * 2 ^ (8 * position - 64 * place - 64)))
        by (rewrite <- !Z.pow_add_r by lia; f_equal; lia).
      replace (low + byte * (2 ^ (64 * place) * (2 ^ 64 * 2 ^ (8 * position - 64 * place - 64))))
        with (low + byte * 2 ^ (8 * position - 64 * place - 64) * 2 ^ 64 * 2 ^ (64 * place)) by ring.
      rewrite Z.div_add by lia. rewrite Z.mod_add by lia. reflexivity.
    + assert (top_below : low + byte * 2 ^ (8 * position) < 2 ^ (64 * place)).
      { apply (Z.lt_le_trans _ (2 ^ (8 * position) * 2 ^ 8)); [nia |].
        rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
      assert (low_below : low < 2 ^ (64 * place)).
      { apply (Z.lt_le_trans _ (2 ^ (8 * position))); [lia | apply Z.pow_le_mono_r; lia]. }
      rewrite !Z.div_small by nia. reflexivity.
Qed.

Lemma public_words_zero : public_words 0 = Zrepeat 0 9.
Proof. reflexivity. Qed.

(* The word where a byte lands, as the code writes it. *)
Lemma word_with_byte : forall low byte position,
  0 <= low < 2 ^ (8 * position) -> 0 <= byte < 2 ^ 8 -> 0 <= position < 72 ->
  Int64.or (Int64.repr (public_word low (position / 8)))
    (Int64.shl (Int64.repr byte) (Int64.repr (8 * (position mod 8))))
  = Int64.repr (public_word low (position / 8) + byte * 2 ^ (8 * (position mod 8))).
Proof.
  intros low byte position low_fits byte_fits position_fits.
  pose proof (Z.div_mod position 8 ltac:(lia)) as position_split.
  pose proof (Z.mod_pos_bound position 8 ltac:(lia)) as offset_fits.
  assert (word_below : 0 <= public_word low (position / 8) < 2 ^ (8 * (position mod 8))).
  { unfold public_word. rewrite Z.mod_small.
    - split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
      rewrite <- Z.pow_add_r by lia. replace (64 * (position / 8) + 8 * (position mod 8)) with (8 * position) by lia.
      lia.
    - split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [lia |].
      rewrite <- Z.pow_add_r by lia. apply (Z.lt_le_trans _ (2 ^ (8 * position))); [lia |].
      apply Z.pow_le_mono_r; lia. }
  rewrite shl_is_product by lia. rewrite Int64.or_commut, or_is_sum by lia. f_equal. ring.
Qed.

Lemma body_public_number_from_bytes :
  semax_body Vprog Gprog f_p521_public_number_from_bytes public_number_from_bytes_spec.
Proof.
  start_function.
  rename H into length_fits. rename H0 into bytes_fit.
  forward_for_simple_bound 9 (EX place : Z,
    PROP ()
    LOCAL (temp _number number; temp _bytes bytes; temp _byte_count (Vlong (Int64.repr (Zlength numbers))))
    SEP (data_at number_share public_number_type (first_words (Zrepeat 0 9) place) number;
         data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes))%assert.
  - entailer!.
  - forward. entailer!.
    rewrite <- first_words_step by (rewrite ?Zlength_Zrepeat; lia). rewrite Znth_Zrepeat by lia. apply derives_refl.
  - rewrite first_words_all by (rewrite Zlength_Zrepeat; lia).
    replace (Zrepeat 0 9) with (public_words (low_value numbers 0))
      by (rewrite low_value_none; reflexivity).
    forward_for_simple_bound (Zlength numbers) (EX position : Z,
      PROP ()
      LOCAL (temp _number number; temp _bytes bytes; temp _byte_count (Vlong (Int64.repr (Zlength numbers))))
      SEP (data_at number_share public_number_type (words (public_words (low_value numbers position))) number;
           data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes))%assert.
    + entailer!.
    + cbv beta. forward.
      fold_constants. rewrite divu_word by rep_lia.
      assert (landing_fits : 0 <= i / 8 < 9) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
      forward_if (PROP ()
        LOCAL (temp _word_index (Vlong (Int64.repr (i / 8))); temp _position (Vlong (Int64.repr i));
               temp _number number; temp _bytes bytes; temp _byte_count (Vlong (Int64.repr (Zlength numbers))))
        SEP (data_at number_share public_number_type (words (public_words (low_value numbers i))) number;
             data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes)).
      * exfalso. change (let (q, _) := Z.div_eucl i 8 in q) with (i / 8) in H0.
        rewrite !Int64.unsigned_repr in H0 by rep_lia. lia.
      * forward. entailer!.
      * forward.
        fold_constants. rewrite modu_word, mul64_repr by rep_lia.
        pose proof (Z.mod_pos_bound i 8 ltac:(lia)) as offset_fits.
        rewrite Int64.unsigned_repr by rep_lia.
        forward.
        { rewrite Znth_words by (rewrite Zlength_public_words; lia). entailer!. }
        rewrite Znth_words, Znth_public_words by (rewrite ?Zlength_public_words; lia).
        forward.
        { entailer!. rewrite Znth_byte_values by lia. apply byte_is_int, byte_at_fits; auto; lia. }
        rewrite Znth_byte_values by lia.
        pose proof (byte_at_fits numbers (Zlength numbers - 1 - i) bytes_fit ltac:(lia)) as byte_fits.
        pose proof (low_value_fits numbers i bytes_fit ltac:(lia)) as low_fits.
        forward.
        { entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia. }
        entailer!.
        change (let (q, _) := Z.div_eucl i 8 in q) with (i / 8).
        unfold fits_byte in byte_fits. rewrite !Int.unsigned_repr by rep_lia.
        rewrite word_with_byte by lia.
        rewrite low_value_step by lia. rewrite public_words_with_byte by lia.
        rewrite words_upd_Znth. apply derives_refl.
    + rewrite low_value_all. entailer!.
Qed.
