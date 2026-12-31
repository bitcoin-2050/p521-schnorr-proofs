(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Bytes and limbs in C, from src/limbs.h and src/field.h: a big-endian number read into limbs of 58 bits and
   written back as 66 bytes, the comparison of 66 bytes with p, and an element read from or written to 66 bytes. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks Program Operands Specs Int128 ElementMemory
  CanonicalForm FieldQuestions.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.

(* ---- Bytes and limbs ---- *)

Lemma pow2_positive : forall bits, 0 <= bits -> 0 < 2 ^ bits.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

(* Dividing by 2^(58 j) a number with a multiple of a higher power added. *)
Lemma div_add_multiple : forall low byte low_bits high_bits, 0 <= low_bits <= high_bits ->
  (low + byte * 2 ^ high_bits) / 2 ^ low_bits = low / 2 ^ low_bits + byte * 2 ^ (high_bits - low_bits).
Proof.
  intros low byte low_bits high_bits bits_order.
  replace (byte * 2 ^ high_bits) with (byte * 2 ^ (high_bits - low_bits) * 2 ^ low_bits)
    by (rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia; f_equal; f_equal; lia).
  apply Z.div_add. apply Z.pow_nonzero; lia.
Qed.

(* A limb below the byte added: unchanged. *)
Lemma limb_below_byte : forall low byte place position,
  0 <= place -> limb_bits * place + limb_bits <= 8 * position ->
  (low + byte * 2 ^ (8 * position)) / 2 ^ (limb_bits * place) mod 2 ^ limb_bits
  = low / 2 ^ (limb_bits * place) mod 2 ^ limb_bits.
Proof.
  intros low byte place position place_natural is_below.
  rewrite div_add_multiple by (unfold limb_bits in *; lia).
  replace (8 * position - limb_bits * place) with (limb_bits + (8 * position - limb_bits * place - limb_bits)) by lia.
  rewrite Z.pow_add_r by (unfold limb_bits in *; lia).
  replace (byte * (2 ^ limb_bits * 2 ^ (8 * position - limb_bits * place - limb_bits)))
    with (byte * 2 ^ (8 * position - limb_bits * place - limb_bits) * 2 ^ limb_bits) by ring.
  apply Z.mod_add. apply Z.pow_nonzero; unfold limb_bits; lia.
Qed.

(* A limb above the number: zero. *)
Lemma limb_above_number : forall value place bits, 0 <= value < 2 ^ bits -> bits <= limb_bits * place ->
  value / 2 ^ (limb_bits * place) mod 2 ^ limb_bits = 0.
Proof.
  intros value place bits value_fits is_above.
  assert (2 ^ bits <= 2 ^ (limb_bits * place)) by (apply Z.pow_le_mono_r; [lia | assumption]).
  rewrite Z.div_small by lia. reflexivity.
Qed.

(* The limb where the byte lands: what it had, below bit `offset`, and the low bits of the byte above. *)
Lemma limb_of_byte : forall low byte place offset,
  0 <= place -> 0 <= offset < limb_bits -> 0 <= low < 2 ^ (limb_bits * place + offset) -> 0 <= byte < 2 ^ 8 ->
  (low + byte * 2 ^ (limb_bits * place + offset)) / 2 ^ (limb_bits * place) mod 2 ^ limb_bits
  = low / 2 ^ (limb_bits * place) + byte * 2 ^ offset mod 2 ^ limb_bits.
Proof.
  intros low byte place offset place_natural offset_fits low_fits byte_fits.
  rewrite div_add_multiple by (unfold limb_bits in *; lia).
  replace (limb_bits * place + offset - limb_bits * place) with offset by lia.
  assert (below_fits : 0 <= low / 2 ^ (limb_bits * place) < 2 ^ offset).
  { split; [apply Z.div_pos; [lia | apply pow2_positive; unfold limb_bits in *; lia]|].
    apply Z.div_lt_upper_bound; [apply pow2_positive; unfold limb_bits in *; lia|].
    rewrite <- Z.pow_add_r by (unfold limb_bits in *; lia). lia. }
  set (below := low / 2 ^ (limb_bits * place)) in *.
  assert (offset_bound : 2 ^ offset <= 2 ^ limb_bits) by (apply Z.pow_le_mono_r; lia).
  (* below + byte 2^offset, modulo 2^58: below stays, the byte loses its bits above 58. *)
  rewrite Z.add_mod by (apply Z.pow_nonzero; unfold limb_bits; lia).
  rewrite (Z.mod_small below) by lia.
  replace (2 ^ limb_bits) with (2 ^ (limb_bits - offset) * 2 ^ offset)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.mul_mod_distr_r by (apply Z.pow_nonzero; lia).
  pose proof (Z.mod_pos_bound byte (2 ^ (limb_bits - offset)) ltac:(apply pow2_positive; lia)).
  pose proof (pow2_positive offset ltac:(lia)).
  apply Z.mod_small. nia.
Qed.

(* The next limb: the high bits of the byte, when it crosses. *)
Lemma next_limb_of_byte : forall low byte place offset,
  0 <= place -> 0 <= offset < limb_bits -> 0 <= low < 2 ^ (limb_bits * place + offset) -> 0 <= byte < 2 ^ 8 ->
  (low + byte * 2 ^ (limb_bits * place + offset)) / 2 ^ (limb_bits * (place + 1)) mod 2 ^ limb_bits
  = byte / 2 ^ (limb_bits - offset).
Proof.
  intros low byte place offset place_natural offset_fits low_fits byte_fits.
  replace (limb_bits * (place + 1)) with (limb_bits * place + offset + (limb_bits - offset)) by ring.
  rewrite (Z.pow_add_r 2 (limb_bits * place + offset) (limb_bits - offset)) by (unfold limb_bits in *; lia).
  rewrite <- Z.div_div by (try apply Z.pow_nonzero; try apply pow2_positive; unfold limb_bits in *; lia).
  rewrite Z.div_add by (apply Z.pow_nonzero; unfold limb_bits in *; lia).
  rewrite (Z.div_small low) by lia. rewrite Z.add_0_l.
  apply Z.mod_small. split; [apply Z.div_pos; [lia | apply pow2_positive; lia]|].
  apply Z.div_lt_upper_bound; [apply pow2_positive; lia|].
  assert (2 ^ 8 <= 2 ^ limb_bits) by (apply Z.pow_le_mono_r; unfold limb_bits; lia).
  pose proof (pow2_positive (limb_bits - offset) ltac:(lia)). nia.
Qed.

Lemma big_endian_value_app : forall front back,
  big_endian_value (front ++ back) = big_endian_value front * 2 ^ (8 * Zlength back) + big_endian_value back.
Proof.
  intros front back. unfold big_endian_value. rewrite fold_left_app.
  assert (general : forall start, fold_left (fun value byte => 256 * value + byte) back start
                                  = start * 2 ^ (8 * Zlength back) + fold_left (fun value byte => 256 * value + byte) back 0).
  { induction back as [|byte others IH]; intros start; simpl.
    - rewrite ?Zlength_nil. change (Zlength (@nil Z)) with 0. simpl. ring.
    - rewrite (IH (256 * start + byte)).
      rewrite (IH (0 + byte)). rewrite Zlength_cons.
      replace (8 * Z.succ (Zlength others)) with (8 + 8 * Zlength others) by lia.
      rewrite Z.pow_add_r by (try rewrite Zlength_correct; lia). change (2 ^ 8) with 256. ring. }
  apply general.
Qed.

Lemma big_endian_value_fits : forall numbers, Forall fits_byte numbers ->
  0 <= big_endian_value numbers < 2 ^ (8 * Zlength numbers).
Proof.
  intros numbers all_fit. induction numbers as [|byte others IH] using rev_ind.
  - unfold big_endian_value. simpl. lia.
  - apply Forall_app in all_fit as [others_fit byte_fits]. inversion_clear byte_fits as [|? ? byte_fit _].
    specialize (IH others_fit).
    rewrite big_endian_value_app, Zlength_app, Zlength_cons, Zlength_nil.
    replace (big_endian_value [byte]) with byte by reflexivity.
    replace (8 * (Zlength others + Z.succ 0)) with (8 * Zlength others + 8) by lia.
    replace (8 * Z.succ 0) with 8 by lia.
    rewrite Z.pow_add_r by (try rewrite Zlength_correct; lia).
    unfold fits_byte in byte_fit. change (2 ^ 8) with 256 in *. nia.
Qed.

(* The number of the last `count` bytes. *)
Definition low_value (numbers : list Z) (count : Z) : Z :=
  big_endian_value (sublist (Zlength numbers - count) (Zlength numbers) numbers).

Lemma low_value_step : forall numbers count, 0 <= count < Zlength numbers ->
  low_value numbers (count + 1)
  = low_value numbers count + Znth (Zlength numbers - 1 - count) numbers * 2 ^ (8 * count).
Proof.
  intros numbers count is_count. unfold low_value.
  rewrite (sublist_split (Zlength numbers - (count + 1)) (Zlength numbers - count)) by lia.
  replace (sublist (Zlength numbers - (count + 1)) (Zlength numbers - count) numbers)
    with [Znth (Zlength numbers - 1 - count) numbers].
  2: { replace (Zlength numbers - count) with (Zlength numbers - (count + 1) + 1) by lia.
       rewrite sublist_len_1 by lia. f_equal. f_equal. lia. }
  rewrite big_endian_value_app, Zlength_sublist by lia.
  replace (Zlength numbers - (Zlength numbers - count)) with count by lia.
  replace (big_endian_value [Znth (Zlength numbers - 1 - count) numbers])
    with (Znth (Zlength numbers - 1 - count) numbers) by reflexivity.
  ring.
Qed.

Lemma low_value_fits : forall numbers count, Forall fits_byte numbers -> 0 <= count <= Zlength numbers ->
  0 <= low_value numbers count < 2 ^ (8 * count).
Proof.
  intros numbers count all_fit is_count. unfold low_value.
  pose proof (big_endian_value_fits (sublist (Zlength numbers - count) (Zlength numbers) numbers)) as fits.
  rewrite Zlength_sublist in fits by lia.
  replace (Zlength numbers - (Zlength numbers - count)) with count in fits by lia.
  apply fits. apply Forall_sublist. assumption.
Qed.

Lemma low_value_all : forall numbers, low_value numbers (Zlength numbers) = big_endian_value numbers.
Proof. intros numbers. unfold low_value. rewrite Z.sub_diag, sublist_same by lia. reflexivity. Qed.

Lemma low_value_none : forall numbers, low_value numbers 0 = 0.
Proof. intros numbers. unfold low_value. rewrite Z.sub_0_r, sublist_nil. reflexivity. Qed.

Lemma Zlength_limbs_of_number : forall count value, 0 <= count -> Zlength (limbs_of_number count value) = count.
Proof. intros count value is_natural. unfold limbs_of_number. rewrite Zlength_map, Zlength_upto. lia. Qed.

Lemma Znth_limbs_of_number : forall count value place, 0 <= place < count ->
  Znth place (limbs_of_number count value) = value / 2 ^ (limb_bits * place) mod 2 ^ limb_bits.
Proof.
  intros count value place is_place. unfold limbs_of_number.
  rewrite Znth_map by (rewrite Zlength_upto; lia). rewrite Znth_upto by lia. reflexivity.
Qed.

Lemma limbs_of_number_zero : forall count, 0 <= count -> limbs_of_number count 0 = Zrepeat 0 count.
Proof.
  intros count is_natural. apply Znth_eq_ext; rewrite ?Zlength_limbs_of_number, ?Zlength_Zrepeat by lia; [lia|].
  intros place is_place. rewrite Znth_limbs_of_number, Znth_Zrepeat by lia.
  rewrite Z.div_0_l by (apply Z.pow_nonzero; unfold limb_bits; lia). reflexivity.
Qed.

(* The limbs after one more byte: only the limb where it lands, and the next one, change. *)
Lemma limbs_after_byte : forall count low byte position,
  0 <= count -> 0 <= position -> 0 <= low < 2 ^ (8 * position) -> 0 <= byte < 2 ^ 8 ->
  forall place, 0 <= place < count ->
  place <> 8 * position / limb_bits -> place <> 8 * position / limb_bits + 1 ->
  Znth place (limbs_of_number count (low + byte * 2 ^ (8 * position))) = Znth place (limbs_of_number count low).
Proof.
  intros count low byte position count_natural position_natural low_fits byte_fits place is_place not_here
    not_next.
  rewrite !Znth_limbs_of_number by lia.
  pose proof (Z.div_mod (8 * position) limb_bits ltac:(unfold limb_bits; lia)) as split_bits.
  pose proof (Z.mod_pos_bound (8 * position) limb_bits ltac:(unfold limb_bits; lia)) as offset_fits.
  set (landing := 8 * position / limb_bits) in *. set (offset := 8 * position mod limb_bits) in *.
  destruct (Z_lt_dec place landing) as [is_below | is_above].
  - apply limb_below_byte; unfold limb_bits in *; lia.
  - assert (low_above : low / 2 ^ (limb_bits * place) mod 2 ^ limb_bits = 0).
    { apply (limb_above_number _ _ (8 * position)); unfold limb_bits in *; lia. }
    rewrite low_above. apply (limb_above_number _ _ (8 * position + 8)).
    + split; [nia|]. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256 in *. nia.
    + unfold limb_bits in *. lia.
Qed.

(* The limbs after one more byte, as the two writes of the code leave them. *)
Definition limbs_with_byte (count low byte position : Z) : list Z :=
  let landing := 8 * position / limb_bits in
  let offset := 8 * position mod limb_bits in
  let limbs := limbs_of_number count low in
  let first_write :=
    if landing <? count
    then upd_Znth landing limbs (low / 2 ^ (limb_bits * landing) + byte * 2 ^ offset mod 2 ^ limb_bits)
    else limbs in
  if andb (limb_bits <? offset + 8) (landing + 1 <? count)
  then upd_Znth (landing + 1) first_write (byte / 2 ^ (limb_bits - offset))
  else first_write.

Lemma limbs_with_byte_is_number : forall count low byte position,
  0 <= count -> 0 <= position -> 0 <= low < 2 ^ (8 * position) -> 0 <= byte < 2 ^ 8 ->
  limbs_with_byte count low byte position = limbs_of_number count (low + byte * 2 ^ (8 * position)).
Proof.
  intros count low byte position count_natural position_natural low_fits byte_fits.
  unfold limbs_with_byte.
  pose proof (Z.div_mod (8 * position) limb_bits ltac:(unfold limb_bits; lia)) as bits_split.
  pose proof (Z.mod_pos_bound (8 * position) limb_bits ltac:(unfold limb_bits; lia)) as offset_fits.
  set (landing := 8 * position / limb_bits) in *. set (offset := 8 * position mod limb_bits) in *.
  assert (landing_natural : 0 <= landing) by (unfold landing; apply Z.div_pos; unfold limb_bits; lia).
  assert (position_is : 8 * position = limb_bits * landing + offset) by lia.
  assert (low_fits' : 0 <= low < 2 ^ (limb_bits * landing + offset)) by (rewrite <- position_is; exact low_fits).
  symmetry. apply Znth_eq_ext.
  { rewrite Zlength_limbs_of_number by lia.
    destruct (andb (limb_bits <? offset + 8) (landing + 1 <? count)), (landing <? count);
      rewrite ?Zlength_upd_Znth, ?Zlength_limbs_of_number by lia; reflexivity. }
  rewrite (Zlength_limbs_of_number count) by lia.
  intros place is_place.
  rewrite (Znth_limbs_of_number count) by lia.
  destruct (Z.eq_dec place landing) as [-> | not_landing].
  - (* the limb where the byte lands *)
    destruct (andb (limb_bits <? offset + 8) (landing + 1 <? count)) eqn:crosses.
    + rewrite upd_Znth_diff by (destruct (landing <? count);
        rewrite ?Zlength_upd_Znth, ?Zlength_limbs_of_number; lia).
      destruct (Z.ltb_spec landing count) as [|]; [|lia].
      rewrite upd_Znth_same by (rewrite Zlength_limbs_of_number; lia).
      rewrite position_is. apply limb_of_byte; auto; lia.
    + destruct (Z.ltb_spec landing count) as [|]; [|lia].
      rewrite upd_Znth_same by (rewrite Zlength_limbs_of_number; lia).
      rewrite position_is. apply limb_of_byte; auto; lia.
  - destruct (Z.eq_dec place (landing + 1)) as [-> | not_next].
    + (* the next limb *)
      assert (old_next : low / 2 ^ (limb_bits * (landing + 1)) mod 2 ^ limb_bits = 0)
        by (apply (limb_above_number _ _ (8 * position)); unfold limb_bits in *; lia).
      destruct (andb (limb_bits <? offset + 8) (landing + 1 <? count)) eqn:crosses.
      * rewrite upd_Znth_same by (destruct (landing <? count);
          rewrite ?Zlength_upd_Znth, ?Zlength_limbs_of_number; lia).
        rewrite position_is. apply next_limb_of_byte; auto; lia.
      * assert (not_crossing : offset + 8 <= limb_bits).
        { apply andb_false_iff in crosses as [crosses | beyond]; [apply Z.ltb_ge in crosses; lia|].
          apply Z.ltb_ge in beyond. lia. }
        rewrite position_is, next_limb_of_byte by (auto; lia).
        assert (byte_small : byte / 2 ^ (limb_bits - offset) = 0).
        { apply Z.div_small. split; [lia|].
          apply (Z.lt_le_trans _ (2 ^ 8)); [lia | apply Z.pow_le_mono_r; lia]. }
        rewrite byte_small.
        destruct (landing <? count);
          rewrite ?Znth_upd_Znth_diff by lia;
          rewrite (Znth_limbs_of_number count) by lia; now rewrite old_next.
    + (* any other limb *)
      rewrite <- (Znth_limbs_of_number count (low + byte * 2 ^ (8 * position)) place) by lia.
      rewrite limbs_after_byte by (auto; lia).
      destruct (andb (limb_bits <? offset + 8) (landing + 1 <? count)), (landing <? count);
        rewrite ?Znth_upd_Znth_diff by lia;
        reflexivity.
Qed.

Lemma Znth_byte_values : forall numbers place, 0 <= place < Zlength numbers ->
  Znth place (byte_values numbers) = Vint (Int.repr (Znth place numbers)).
Proof. intros. unfold byte_values. now rewrite Znth_map. Qed.

(* The limb where a byte lands and the next one, as the code writes them. *)
Lemma landing_limb_word : forall limb byte offset,
  0 <= offset < limb_bits -> 0 <= limb < 2 ^ offset -> 0 <= byte < 2 ^ 8 ->
  Int64.or (Int64.repr limb)
    (Int64.and (Int64.shl (Int64.repr byte) (Int64.repr offset)) (Int64.repr (2 ^ limb_bits - 1)))
  = Int64.repr (limb + byte * 2 ^ offset mod 2 ^ limb_bits).
Proof.
  intros limb byte offset offset_fits limb_fits byte_fits.
  rewrite shl_is_product by (unfold limb_bits in *; lia).
  rewrite low_bits by (unfold limb_bits; lia).
  replace (2 ^ limb_bits) with (2 ^ (limb_bits - offset) * 2 ^ offset)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.mul_mod_distr_r by (apply Z.pow_nonzero; lia).
  rewrite Int64.or_commut, or_is_sum by lia. f_equal. ring.
Qed.

Lemma next_limb_word : forall byte shift_bits, 0 <= byte < 2 ^ 8 -> 0 <= shift_bits < 64 ->
  Int64.or (Int64.repr 0) (Int64.shru (Int64.repr byte) (Int64.repr shift_bits))
  = Int64.repr (byte / 2 ^ shift_bits).
Proof.
  intros byte shift_bits byte_fits shift_fits.
  rewrite Int64.or_zero_l, shift_right_word by (change (2 ^ 8) with 256 in *; lia). reflexivity.
Qed.

Lemma byte_is_int : forall byte, fits_byte byte -> is_int I8 Unsigned (Vint (Int.repr byte)).
Proof.
  intros byte byte_fits. unfold fits_byte in byte_fits. simpl.
  rewrite Int.unsigned_repr by rep_lia. rep_lia.
Qed.

Lemma byte_at_fits : forall numbers place, Forall fits_byte numbers -> 0 <= place < Zlength numbers ->
  fits_byte (Znth place numbers).
Proof. intros numbers place all_fit is_place. apply Forall_Znth; auto. Qed.

Lemma divu_word : forall dividend divisor, 0 <= dividend <= Int64.max_unsigned -> 0 < divisor <= Int64.max_unsigned ->
  Int64.divu (Int64.repr dividend) (Int64.repr divisor) = Int64.repr (dividend / divisor).
Proof. intros. unfold Int64.divu. rewrite !Int64.unsigned_repr by lia. reflexivity. Qed.

Lemma modu_word : forall dividend divisor, 0 <= dividend <= Int64.max_unsigned -> 0 < divisor <= Int64.max_unsigned ->
  Int64.modu (Int64.repr dividend) (Int64.repr divisor) = Int64.repr (dividend mod divisor).
Proof. intros. unfold Int64.modu. rewrite !Int64.unsigned_repr by lia. reflexivity. Qed.

Lemma words_upd_Znth : forall numbers place value,
  upd_Znth place (words numbers) (Vlong (Int64.repr value)) = words (upd_Znth place numbers value).
Proof. intros. unfold words. apply (upd_Znth_map (fun number => Vlong (Int64.repr number))). Qed.

Lemma limb_below_offset : forall low place offset, 0 <= place -> 0 <= offset < limb_bits ->
  0 <= low < 2 ^ (limb_bits * place + offset) ->
  0 <= low / 2 ^ (limb_bits * place) < 2 ^ offset.
Proof.
  intros low place offset place_natural offset_fits low_fits.
  split; [apply Z.div_pos; [lia | apply pow2_positive; unfold limb_bits in *; lia]|].
  apply Z.div_lt_upper_bound; [apply pow2_positive; unfold limb_bits in *; lia|].
  rewrite <- Z.pow_add_r by (unfold limb_bits in *; lia). lia.
Qed.

Lemma body_limbs_from_bytes : semax_body Vprog Gprog f_p521_limbs_from_bytes limbs_from_bytes_spec.
Proof.
  start_function.
  rename H into count_fits. rename H0 into length_fits. rename H1 into bytes_fit.
  forward_call (limbs, limbs_share, count).
  forward_for_simple_bound (Zlength numbers) (EX position : Z,
    PROP ()
    LOCAL (temp _limbs limbs; temp _limb_count (Vlong (Int64.repr count)); temp _bytes bytes;
           temp _byte_count (Vlong (Int64.repr (Zlength numbers))))
    SEP (data_at limbs_share (tarray tulong count) (words (limbs_of_number count (low_value numbers position)))
           limbs;
         data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes))%assert.
  - entailer!. rewrite low_value_none, limbs_of_number_zero by lia. apply derives_refl.
  - forward.
    { entailer!. rewrite Znth_byte_values by lia. apply byte_is_int, byte_at_fits; auto; lia. }
    rewrite Znth_byte_values by lia.
    pose proof (byte_at_fits numbers (Zlength numbers - 1 - i) bytes_fit ltac:(lia)) as byte_fits.
    set (byte := Znth (Zlength numbers - 1 - i) numbers) in *.
    pose proof (low_value_fits numbers i bytes_fit ltac:(lia)) as low_fits.
    set (low := low_value numbers i) in *.
    forward. forward. forward. forward.
    fold_constants. rewrite mul64_repr.
    rewrite divu_word, modu_word by rep_lia.
    rewrite Int64.unsigned_repr by (pose proof (Z.mod_pos_bound (8 * i) 58 ltac:(lia)); rep_lia).
    rewrite Int.unsigned_repr by (unfold fits_byte in byte_fits; rep_lia).
    pose proof (Z.div_mod (8 * i) 58 ltac:(lia)) as bits_split.
    pose proof (Z.mod_pos_bound (8 * i) 58 ltac:(lia)) as offset_fits.
    set (landing := 8 * i / 58) in *. set (offset := 8 * i mod 58) in *.
    assert (landing_natural : 0 <= landing) by (unfold landing; apply Z.div_pos; lia).
    assert (low_below : 0 <= low < 2 ^ (limb_bits * landing + offset))
      by (unfold limb_bits; rewrite <- bits_split; exact low_fits).
    pose proof (limb_below_offset low landing offset landing_natural ltac:(unfold limb_bits; lia) low_below)
      as landing_limb_fits.
    forward_if (PROP ()
      LOCAL (temp _offset_bits (Vint (Int.repr offset)); temp _limb_index (Vlong (Int64.repr landing));
             temp _bit_position (Vlong (Int64.repr (8 * i))); temp _byte (Vlong (Int64.repr byte));
             temp _position (Vlong (Int64.repr i)); temp _limbs limbs;
             temp _limb_count (Vlong (Int64.repr count)); temp _bytes bytes;
             temp _byte_count (Vlong (Int64.repr (Zlength numbers))))
      SEP (data_at limbs_share (tarray tulong count)
             (words (if landing <? count
                     then upd_Znth landing (limbs_of_number count low)
                            (low / 2 ^ (limb_bits * landing) + byte * 2 ^ offset mod 2 ^ limb_bits)
                     else limbs_of_number count low)) limbs;
           data_at bytes_share (tarray tuchar (Zlength numbers)) (byte_values numbers) bytes)).
    + assert (landing_below : landing < count) by lia.
      forward.
      { entailer!. rewrite Znth_words by (rewrite Zlength_limbs_of_number; lia). exact I. }
      rewrite Znth_words by (rewrite Zlength_limbs_of_number; lia).
      rewrite Znth_limbs_of_number by lia.
      rewrite (Z.mod_small (low / _)) by (assert (2 ^ offset <= 2 ^ limb_bits) by (apply Z.pow_le_mono_r; unfold limb_bits; lia); lia).
      forward.
      { entailer!; change (Int.unsigned Int64.iwordsize') with 64; lia. }
      rewrite (Int.unsigned_repr offset) by rep_lia. fold_constants.
      rewrite low_mask, landing_limb_word by (unfold fits_byte, limb_bits in *; lia).
      rewrite words_upd_Znth.
      destruct (Z.ltb_spec landing count); [|lia].
      entailer!.
    + forward. destruct (Z.ltb_spec landing count); [lia|]. entailer!.
    + forward.
      forward_if (temp _t'1 (Vint (Int.repr (if andb (limb_bits <? offset + 8) (landing + 1 <? count) then 1 else 0)))).
      * forward. entailer!.
        assert (crosses : (limb_bits <? offset + 8) = true).
        { unfold limb_bits. destruct (zlt 58 (offset + 8)); [apply Z.ltb_lt; lia | discriminate]. }
        rewrite crosses. cbn [andb].
        unfold Int64.cmpu, Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
        destruct (zlt (landing + 1) count); destruct (Z.ltb_spec (landing + 1) count); try lia; reflexivity.
      * forward. entailer!.
        assert (not_crossing : (limb_bits <? offset + 8) = false).
        { unfold limb_bits. destruct (zlt 58 (offset + 8)); [discriminate | apply Z.ltb_ge; lia]. }
        rewrite not_crossing. reflexivity.
      * forward_if.
        -- destruct (andb (limb_bits <? offset + 8) (landing + 1 <? count)) eqn:crosses;
           [|exfalso; apply H0; reflexivity].
           apply andb_true_iff in crosses as [crosses next_fits].
           apply Z.ltb_lt in crosses. apply Z.ltb_lt in next_fits.
           set (first_write := if landing <? count
           then upd_Znth landing (limbs_of_number count low)
           (low / 2 ^ (limb_bits * landing) + byte * 2 ^ offset mod 2 ^ limb_bits)
           else limbs_of_number count low) in *.
           assert (first_nine : Zlength first_write = count).
           { unfold first_write. destruct (landing <? count);
           rewrite ?Zlength_upd_Znth, Zlength_limbs_of_number; lia. }
           assert (next_was_zero : Znth (landing + 1) first_write = 0).
           { unfold first_write. destruct (landing <? count);
           rewrite ?Znth_upd_Znth_diff by lia; rewrite Znth_limbs_of_number by lia;
           apply (limb_above_number _ _ (8 * i)); unfold limb_bits in *; lia. }
           forward.
           { entailer!. rewrite Znth_words by lia. exact I. }
           rewrite Znth_words, next_was_zero by lia.
           forward.
           { entailer!; change (Int.unsigned Int64.iwordsize') with 64; lia. }
           rewrite sub_repr, Int.unsigned_repr by rep_lia.
           rewrite next_limb_word by (unfold fits_byte in byte_fits; lia).
           rewrite words_upd_Znth.
           rewrite low_value_step by lia. fold byte low.
           rewrite <- (limbs_with_byte_is_number count low byte i) by (unfold fits_byte in *; lia).
           unfold limbs_with_byte. cbv zeta.
           change (8 * i / limb_bits) with landing. change (8 * i mod limb_bits) with offset.
           fold first_write.
           replace (andb (limb_bits <? offset + 8) (landing + 1 <? count)) with true
           by (symmetry; apply andb_true_iff; split; apply Z.ltb_lt; unfold limb_bits in *; lia).
           entailer!.
        -- forward.
           destruct (andb (limb_bits <? offset + 8) (landing + 1 <? count)) eqn:crosses;
           [discriminate|].
           rewrite low_value_step by lia. fold byte low.
           rewrite <- (limbs_with_byte_is_number count low byte i) by (unfold fits_byte in *; lia).
           unfold limbs_with_byte. cbv zeta.
           change (8 * i / limb_bits) with landing. change (8 * i mod limb_bits) with offset.
           rewrite crosses.
           entailer!.
  - entailer!. rewrite low_value_all. apply derives_refl.
Qed.

(* ---- Below p or not ---- *)

Lemma complement_value : forall numbers,
  big_endian_value (map (fun byte => 255 - byte) numbers) + big_endian_value numbers = 2 ^ (8 * Zlength numbers) - 1.
Proof.
  intros numbers. induction numbers as [|byte others IH] using rev_ind.
  - reflexivity.
  - rewrite map_app, !big_endian_value_app. simpl map.
    replace (big_endian_value [255 - byte]) with (255 - byte) by reflexivity.
    replace (big_endian_value [byte]) with byte by reflexivity.
    rewrite Zlength_app, !Zlength_cons, Zlength_nil.
    replace (8 * (Zlength others + Z.succ 0)) with (8 * Zlength others + 8) by lia.
    replace (8 * Z.succ 0) with 8 by lia.
    rewrite Z.pow_add_r by (try rewrite Zlength_correct; lia). change (2 ^ 8) with 256. nia.
Qed.

Lemma big_endian_value_zero : forall numbers, Forall (fun number => 0 <= number) numbers ->
  big_endian_value numbers = 0 -> Forall (fun number => number = 0) numbers.
Proof.
  intros numbers. induction numbers as [|byte others IH] using rev_ind; intros all_nonneg is_zero; [constructor|].
  apply Forall_app in all_nonneg as [others_nonneg byte_nonneg]. inversion_clear byte_nonneg.
  rewrite big_endian_value_app in is_zero.
  replace (big_endian_value [byte]) with byte in is_zero by reflexivity.
  rewrite Zlength_cons, Zlength_nil in is_zero. change (8 * Z.succ 0) with 8 in is_zero.
  change (2 ^ 8) with 256 in is_zero.
  assert (0 <= big_endian_value others).
  { clear - others_nonneg. induction others as [|x rest IHrest] using rev_ind; [reflexivity|].
    apply Forall_app in others_nonneg as [rest_nonneg x_nonneg]. inversion_clear x_nonneg.
    rewrite big_endian_value_app. replace (big_endian_value [x]) with x by reflexivity.
    rewrite Zlength_cons, Zlength_nil. change (2 ^ (8 * Z.succ 0)) with 256. specialize (IHrest rest_nonneg). lia. }
  apply Forall_app. split; [apply IH; auto; lia | constructor; [lia | constructor]].
Qed.

(* The bytes after the first one are all 0xff exactly when their number is the largest. *)
Lemma all_ones_value : forall numbers, Forall fits_byte numbers ->
  (big_endian_value numbers = 2 ^ (8 * Zlength numbers) - 1 <-> Forall (fun byte => byte = 255) numbers).
Proof.
  intros numbers all_fit. pose proof (complement_value numbers) as complement.
  split.
  - intros is_largest.
    assert (complement_zero : big_endian_value (map (fun byte => 255 - byte) numbers) = 0) by lia.
    apply big_endian_value_zero in complement_zero.
    + rewrite Forall_forall in *. intros byte is_in.
      specialize (complement_zero (255 - byte) (in_map _ _ _ is_in)). lia.
    + rewrite Forall_forall in *. intros value is_in. apply in_map_iff in is_in as (byte & <- & is_in).
      specialize (all_fit byte is_in). unfold fits_byte in all_fit. lia.
  - intros all_ones.
    assert (complement_zero : big_endian_value (map (fun byte => 255 - byte) numbers) = 0).
    { assert (zero_map : map (fun byte => 255 - byte) numbers = map (fun _ => 0) numbers).
      { apply map_ext_in. intros byte is_in. rewrite Forall_forall in all_ones.
        rewrite (all_ones byte is_in). reflexivity. }
      rewrite zero_map. clear. induction numbers as [|byte others IH] using rev_ind; [reflexivity|].
      rewrite map_app, big_endian_value_app, IH. reflexivity. }
    lia.
Qed.

Lemma first_byte_split : forall numbers, Zlength numbers = 66 ->
  big_endian_value numbers = Znth 0 numbers * 2 ^ 520 + big_endian_value (sublist 1 66 numbers).
Proof.
  intros numbers has_sixty_six.
  rewrite <- (sublist_same 0 66 numbers) at 1 by lia.
  rewrite (sublist_split 0 1 66) by lia. rewrite big_endian_value_app, sublist_len_1 by lia.
  rewrite Zlength_sublist by lia. reflexivity.
Qed.

Lemma prime_value : field_prime = 1 * 2 ^ 520 + (2 ^ (8 * 65) - 1).
Proof. reflexivity. Qed.

(* The answer when the first byte is not 1. *)
Lemma below_prime_by_first_byte : forall numbers, Zlength numbers = 66 -> Forall fits_byte numbers ->
  Znth 0 numbers <> 1 -> (big_endian_value numbers <? field_prime) = (Znth 0 numbers <? 1).
Proof.
  intros numbers has_sixty_six all_fit not_one.
  rewrite first_byte_split by assumption.
  pose proof (big_endian_value_fits (sublist 1 66 numbers) (Forall_sublist _ _ _ _ all_fit)) as tail_fits.
  rewrite Zlength_sublist in tail_fits by lia. replace (66 - 1) with 65 in tail_fits by lia.
  pose proof (proj1 (Forall_Znth _ _) all_fit 0 ltac:(lia)) as first_fits. unfold fits_byte in first_fits.
  rewrite prime_value. change (2 ^ 520) with (2 ^ (8 * 65)).
  destruct (Z.ltb_spec (Znth 0 numbers) 1); apply Z.ltb_lt || apply Z.ltb_ge; nia.
Qed.

Lemma body_is_below_prime : semax_body Vprog Gprog f_p521_is_below_prime is_below_prime_spec.
Proof.
  start_function.
  rename H into has_sixty_six. rename H0 into all_fit.
  pose proof (big_endian_value_fits (sublist 1 66 numbers) (Forall_sublist _ _ _ _ all_fit)) as tail_fits.
  rewrite Zlength_sublist in tail_fits by lia. replace (66 - 1) with 65 in tail_fits by lia.
  forward.
  { entailer!. rewrite Znth_byte_values by lia. apply byte_is_int, byte_at_fits; auto; lia. }
  rewrite Znth_byte_values by lia.
  forward_if (PROP (Znth 0 numbers = 1) LOCAL (temp _bytes bytes)
              SEP (data_at sh (tarray tuchar 66) (byte_values numbers) bytes)).
  - forward.
    { entailer!. rewrite Znth_byte_values by lia. apply byte_is_int, byte_at_fits; auto; lia. }
    rewrite Znth_byte_values by lia.
    assert (not_one : Znth 0 numbers <> 1) by (intros is_one; rewrite is_one in H; contradiction).
    forward.
    entailer!. rewrite below_prime_by_first_byte by assumption.
    pose proof (proj1 (Forall_Znth _ _) all_fit 0 ltac:(lia)) as first_fits. unfold fits_byte in first_fits.
    unfold answer, Int.ltu. rewrite !Int.unsigned_repr by rep_lia.
    destruct (zlt (Znth 0 numbers) 1); destruct (Z.ltb_spec (Znth 0 numbers) 1); try lia; reflexivity.
  - forward. entailer!.
    destruct (Int.eq_dec (Int.repr (Znth 0 numbers)) (Int.repr 1)) as [same | different]; [|contradiction].
    pose proof (proj1 (Forall_Znth _ _) all_fit 0 ltac:(lia)) as first_fits. unfold fits_byte in first_fits.
    apply repr_inj_unsigned in same; rep_lia.
  - Intros. rename H into first_is_one.
    forward_for_simple_bound 66 (EX place : Z,
      PROP (1 <= place; Forall (fun byte => byte = 255) (sublist 1 place numbers))
      LOCAL (temp _bytes bytes)
      SEP (data_at sh (tarray tuchar 66) (byte_values numbers) bytes))%assert.
    + entailer!. rewrite sublist_nil. constructor.
    + rename H into place_fits. cbv beta. Intros. rename H into place_positive. rename H0 into ones_so_far.
      forward.
      { entailer!. rewrite Znth_byte_values by lia. apply byte_is_int, byte_at_fits; auto; lia. }
      rewrite Znth_byte_values by lia.
      pose proof (proj1 (Forall_Znth _ _) all_fit i ltac:(lia)) as byte_fits. unfold fits_byte in byte_fits.
      forward_if.
      * assert (not_ones : Znth i numbers <> 255) by (intros is_ones; rewrite is_ones in H; contradiction).
        forward. entailer!. f_equal.
        assert (tail_below : big_endian_value (sublist 1 66 numbers) < 2 ^ (8 * 65) - 1).
        { destruct (Z.eq_dec (big_endian_value (sublist 1 66 numbers)) (2 ^ (8 * 65) - 1)) as [is_max|]; [|lia].
          exfalso. apply not_ones.
          assert (tail_length : Zlength (sublist 1 66 numbers) = 65) by (rewrite Zlength_sublist; lia).
          rewrite <- tail_length in is_max.
          apply (proj1 (all_ones_value (sublist 1 66 numbers) (Forall_sublist _ _ _ _ all_fit))) in is_max.
          rewrite Forall_forall in is_max. apply is_max.
          replace (Znth i numbers) with (Znth (i - 1) (sublist 1 66 numbers)) by (rewrite Znth_sublist by lia; f_equal; lia).
          apply Znth_In. rewrite Zlength_sublist by lia. lia. }
        rewrite first_byte_split, first_is_one, prime_value by assumption.
        destruct (Z.ltb_spec (1 * 2 ^ 520 + big_endian_value (sublist 1 66 numbers)) (1 * 2 ^ 520 + (2 ^ (8 * 65) - 1)));
          [reflexivity | lia].
      * forward. entailer!.
        assert (is_ones : Znth i numbers = 255) by assumption.
        rewrite (sublist_split 1 i (i + 1)) by lia. rewrite sublist_len_1 by lia.
        apply Forall_app. split; [assumption | constructor; [assumption | constructor]].
    + Intros.
      match goal with ones : Forall _ (sublist 1 66 numbers) |- _ => rename ones into all_ones_tail end.
      forward. entailer!.
      apply (proj2 (all_ones_value (sublist 1 66 numbers) (Forall_sublist _ _ _ _ all_fit))) in all_ones_tail.
      rewrite Zlength_sublist in all_ones_tail by lia.
      rewrite first_byte_split, first_is_one, all_ones_tail, prime_value by assumption.
      replace (66 - 1) with 65 by lia. rewrite Z.ltb_irrefl. reflexivity.
Qed.

Lemma limbs_of_number_successor : forall count value, 0 <= count ->
  limbs_of_number (count + 1) value = value mod 2 ^ limb_bits :: limbs_of_number count (value / 2 ^ limb_bits).
Proof.
  intros count value is_natural. unfold limbs_of_number.
  rewrite Z2Nat.inj_add, Nat.add_1_r by lia. simpl upto. simpl map.
  rewrite Z.pow_0_r, Z.div_1_r. f_equal.
  rewrite map_map. apply map_ext_in. intros place is_place.
  apply In_upto in is_place.
  rewrite Z.div_div by (try apply Z.pow_nonzero; try apply pow2_positive; unfold limb_bits in *; lia).
  rewrite <- Z.pow_add_r by (unfold limb_bits in *; lia). f_equal. f_equal. f_equal. lia.
Qed.

Lemma limbs_of_number_value : forall count value, 0 <= count -> 0 <= value ->
  limbs_value (limbs_of_number count value) = value mod 2 ^ (limb_bits * count).
Proof.
  intros count value count_natural value_natural.
  rewrite <- (Z2Nat.id count count_natural). generalize value value_natural. clear value value_natural.
  induction (Z.to_nat count) as [|smaller IH]; intros value value_natural.
  - simpl. rewrite Z.mod_1_r. reflexivity.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, limbs_of_number_successor by lia.
    cbn [limbs_value]. rewrite IH by (apply Z.div_pos; [lia | apply pow2_positive; unfold limb_bits; lia]).
    rewrite Z.mul_add_distr_l, Z.mul_1_r.
    replace (limb_bits * Z.of_nat smaller + limb_bits) with (limb_bits + limb_bits * Z.of_nat smaller) by ring.
    rewrite Z.pow_add_r by (unfold limb_bits; lia).
    rewrite Z.rem_mul_r by (try apply Z.pow_nonzero; try apply pow2_positive; unfold limb_bits; lia).
    reflexivity.
Qed.

Lemma limbs_of_number_tight : forall value, is_tight (limbs_of_number 9 value).
Proof.
  intros value. split.
  - rewrite <- Zlength_correct, Zlength_limbs_of_number by lia. reflexivity.
  - intros place is_place. change (nth (Z.to_nat place) (limbs_of_number 9 value) 0) with
      (sum_at (limbs_of_number 9 value) place).
    rewrite sum_at_Znth, Znth_limbs_of_number by (unfold limb_count in *; lia).
    pose proof (Z.mod_pos_bound (value / 2 ^ (limb_bits * place)) (2 ^ limb_bits) ltac:(apply pow2_positive; unfold limb_bits; lia)).
    unfold tight_bound, limb_bits in *. destruct (place =? limb_count - 1); lia.
Qed.

Lemma body_field_from_bytes : semax_body Vprog Gprog f_p521_field_from_bytes field_from_bytes_spec.
Proof.
  start_function.
  rename H into has_sixty_six. rename H0 into all_fit.
  pose proof (big_endian_value_fits numbers all_fit) as value_fits. rewrite has_sixty_six in value_fits.
  forward_call (bytes, bytes_share, numbers).
  forward_if (big_endian_value numbers < field_prime).
  - forward. Exists zero_limbs.
    destruct (Z.ltb_spec (big_endian_value numbers) field_prime) as [is_below | not_below];
      [discriminate|].
    entailer!.
  - forward. entailer!.
    destruct (Z.ltb_spec (big_endian_value numbers) field_prime) as [is_below | not_below];
      [assumption | exfalso; apply H; reflexivity].
  - assert_PROP (field_compatible field_element_type [] element) as element_compatible by entailer!.
    rewrite empty_element_is_empty_limbs by assumption.
    forward_call (element, bytes, element_share, bytes_share, 9, numbers).
    { entailer!. simpl. rewrite isptr_offset_val_zero by auto. rewrite has_sixty_six. reflexivity. }
    { rewrite has_sixty_six. cancel. }
    rewrite has_sixty_six.
    forward.
    Exists (limbs_of_number 9 (big_endian_value numbers)).
    rewrite <- element_is_its_limbs by assumption.
    destruct (Z.ltb_spec (big_endian_value numbers) field_prime) as [is_below | not_below]; [|lia].
    entailer!. split; [apply limbs_of_number_tight|].
    rewrite limbs_of_number_value by lia. apply Z.mod_small.
    split; [lia|]. apply (Z.lt_le_trans _ field_prime); [assumption | apply Z.lt_le_incl; reflexivity].
Qed.

(* ---- Writing 66 bytes ---- *)

Lemma limbs_value_app : forall front back,
  limbs_value (front ++ back) = limbs_value front + 2 ^ (limb_bits * Zlength front) * limbs_value back.
Proof.
  intros front back. induction front as [|limb others IH]; cbn [app limbs_value].
  - rewrite Zlength_nil, Z.mul_0_r, Z.pow_0_r. ring.
  - rewrite IH, Zlength_cons, Z.mul_succ_r, Z.pow_add_r by (try rewrite Zlength_correct; unfold limb_bits; lia).
    ring.
Qed.

Lemma limbs_value_below : forall limbs, Forall (fun limb => 0 <= limb < 2 ^ limb_bits) limbs ->
  0 <= limbs_value limbs < 2 ^ (limb_bits * Zlength limbs).
Proof.
  intros limbs all_fit. induction all_fit as [|limb others limb_fits _ IH]; cbn [limbs_value].
  - rewrite Zlength_nil, Z.mul_0_r, Z.pow_0_r. lia.
  - rewrite Zlength_cons, Z.mul_succ_r, Z.pow_add_r by (try rewrite Zlength_correct; unfold limb_bits; lia).
    assert (0 < 2 ^ limb_bits) by (apply pow2_positive; unfold limb_bits; lia). nia.
Qed.

(* The byte at bit 58 k + offset of a number of nine limbs: the limb k shifted, and the low bits of the next. *)
Lemma byte_of_limbs : forall limbs place offset,
  Zlength limbs = 9 -> Forall (fun limb => 0 <= limb < 2 ^ limb_bits) limbs ->
  0 <= place < 9 -> 0 <= offset < limb_bits ->
  limbs_value limbs / 2 ^ (limb_bits * place + offset) mod 2 ^ 8
  = (Znth place limbs / 2 ^ offset
     + 2 ^ (limb_bits - offset) * (if place + 1 <? 9 then Znth (place + 1) limbs else 0)) mod 2 ^ 8.
Proof.
  intros limbs place offset has_nine all_fit is_place offset_fits.
  rewrite <- (sublist_same 0 9 limbs) at 1 by lia.
  rewrite (sublist_split 0 place 9), limbs_value_app by lia.
  rewrite Zlength_sublist by lia. rewrite Z.sub_0_r.
  pose proof (limbs_value_below (sublist 0 place limbs) (Forall_sublist _ _ _ _ all_fit)) as low_fits.
  rewrite Zlength_sublist, Z.sub_0_r in low_fits by lia.
  rewrite (sublist_split place (place + 1) 9), sublist_len_1 by lia.
  change (limbs_value ([Znth place limbs] ++ sublist (place + 1) 9 limbs))
    with (Znth place limbs + 2 ^ limb_bits * limbs_value (sublist (place + 1) 9 limbs)).
  set (low := limbs_value (sublist 0 place limbs)) in *.
  set (here := Znth place limbs).
  set (higher := limbs_value (sublist (place + 1) 9 limbs)).
  assert (here_fits : 0 <= here < 2 ^ limb_bits) by (apply (proj1 (Forall_Znth _ _) all_fit); lia).
  assert (higher_natural : 0 <= higher).
  { pose proof (limbs_value_below (sublist (place + 1) 9 limbs) (Forall_sublist _ _ _ _ all_fit)). lia. }
  rewrite Z.pow_add_r, <- Z.div_div by (try apply Z.pow_nonzero; try apply pow2_positive; unfold limb_bits in *; lia).
  rewrite (Z.mul_comm (2 ^ (limb_bits * place))), Z.div_add, (Z.div_small low), Z.add_0_l
    by (try apply Z.pow_nonzero; unfold limb_bits in *; lia).
  replace (here + 2 ^ limb_bits * higher) with (here + 2 ^ (limb_bits - offset) * higher * 2 ^ offset)
    by (rewrite <- Z.mul_assoc, (Z.mul_comm higher), Z.mul_assoc, <- Z.pow_add_r by lia;
        replace (limb_bits - offset + offset) with limb_bits by lia; reflexivity).
  rewrite Z.div_add by (apply Z.pow_nonzero; lia).
  (* the limbs above the next one weigh 2^(116 - offset): nothing modulo 2^8 *)
  destruct (Z.ltb_spec (place + 1) 9) as [has_next | is_last].
  - unfold higher.
    rewrite (sublist_split (place + 1) (place + 1 + 1) 9), sublist_len_1 by lia.
    change (limbs_value ([Znth (place + 1) limbs] ++ sublist (place + 1 + 1) 9 limbs))
      with (Znth (place + 1) limbs + 2 ^ limb_bits * limbs_value (sublist (place + 1 + 1) 9 limbs)).
    rewrite Z.mul_add_distr_l.
    assert (power_split : 2 ^ (limb_bits - offset) * 2 ^ limb_bits
                          = 2 ^ (limb_bits - offset + limb_bits - 8) * 2 ^ 8)
      by (rewrite <- !Z.pow_add_r by (unfold limb_bits in *; lia); f_equal; lia).
    replace (2 ^ (limb_bits - offset) * (2 ^ limb_bits * limbs_value (sublist (place + 1 + 1) 9 limbs)))
      with (limbs_value (sublist (place + 1 + 1) 9 limbs) * 2 ^ (limb_bits - offset + limb_bits - 8) * 2 ^ 8)
      by (rewrite Z.mul_assoc, power_split; ring).
    rewrite Z.add_assoc, Z.mod_add by discriminate. reflexivity.
  - assert (place = 8) as -> by lia. unfold higher. rewrite sublist_nil.
    change (limbs_value []) with 0. rewrite !Z.mul_0_r. reflexivity.
Qed.

Lemma Zlength_bytes_of_number : forall count value, 0 <= count -> Zlength (bytes_of_number count value) = count.
Proof. intros. unfold bytes_of_number. rewrite Zlength_map, Zlength_upto. lia. Qed.

Lemma Znth_bytes_of_number : forall count value place, 0 <= place < count ->
  Znth place (bytes_of_number count value) = value / 2 ^ (8 * (count - 1 - place)) mod 2 ^ 8.
Proof.
  intros. unfold bytes_of_number. rewrite Znth_map by (rewrite Zlength_upto; lia).
  rewrite Znth_upto by lia. reflexivity.
Qed.

Lemma bytes_of_number_fit : forall count value, 0 <= count -> Forall fits_byte (bytes_of_number count value).
Proof.
  intros count value is_natural. apply Forall_Znth. intros place is_place.
  rewrite Zlength_bytes_of_number in is_place by lia. rewrite Znth_bytes_of_number by lia.
  apply Z.mod_pos_bound. reflexivity.
Qed.

Lemma bytes_of_number_successor : forall count value, 0 <= count ->
  bytes_of_number (count + 1) value = bytes_of_number count (value / 2 ^ 8) ++ [value mod 2 ^ 8].
Proof.
  intros count value is_natural. apply Znth_eq_ext.
  { rewrite Zlength_app, !Zlength_bytes_of_number by lia. reflexivity. }
  rewrite Zlength_bytes_of_number by lia. intros place is_place.
  rewrite Znth_bytes_of_number by lia.
  destruct (Z_lt_dec place count) as [is_front | is_last].
  - rewrite Znth_app1 by (rewrite Zlength_bytes_of_number; lia).
    rewrite Znth_bytes_of_number, Z.div_div, <- Z.pow_add_r by (try apply Z.pow_nonzero; lia).
    f_equal. f_equal. f_equal. lia.
  - assert (place = count) as -> by lia.
    rewrite Znth_app2 by (rewrite Zlength_bytes_of_number; lia).
    rewrite Zlength_bytes_of_number, Z.sub_diag by lia. simpl.
    replace (count + 1 - 1 - count) with 0 by lia. rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r. reflexivity.
Qed.

Lemma big_endian_value_of_bytes : forall count value, 0 <= count -> 0 <= value ->
  big_endian_value (bytes_of_number count value) = value mod 2 ^ (8 * count).
Proof.
  intros count value count_natural value_natural.
  rewrite <- (Z2Nat.id count count_natural). generalize value value_natural. clear value value_natural.
  induction (Z.to_nat count) as [|smaller IH]; intros value value_natural.
  - unfold bytes_of_number. simpl. rewrite Z.mod_1_r. reflexivity.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, bytes_of_number_successor by lia.
    rewrite big_endian_value_app, IH by (apply Z.div_pos; [lia | apply pow2_positive; lia]).
    rewrite Zlength_cons, Zlength_nil. change (8 * Z.succ 0) with 8.
    replace (big_endian_value [value mod 2 ^ 8]) with (value mod 2 ^ 8) by reflexivity.
    rewrite Z.mul_add_distr_l, Z.mul_1_r.
    replace (8 * Z.of_nat smaller + 8) with (8 + 8 * Z.of_nat smaller) by ring.
    rewrite Z.pow_add_r by lia.
    rewrite Z.rem_mul_r by (try apply Z.pow_nonzero; try apply pow2_positive; lia). ring.
Qed.

Lemma stored_byte_value : forall sum, 0 <= sum ->
  Int.zero_ext 8 (Int.zero_ext 8 (Int.repr (Int64.Z_mod_modulus (Z.land (Int64.Z_mod_modulus sum) 255))))
  = Int.repr (sum mod 2 ^ 8).
Proof.
  intros sum is_natural. rewrite !Int64.Z_mod_modulus_eq. change Int64.modulus with (2 ^ 64).
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite (Z.mod_mod_divide sum (2 ^ 64) (2 ^ 8)) by (exists (2 ^ 56); reflexivity).
  pose proof (Z.mod_pos_bound sum (2 ^ 8) ltac:(lia)).
  rewrite (Z.mod_small (sum mod 2 ^ 8)) by lia.
  assert (in_range : Int.zero_ext 8 (Int.repr (sum mod 2 ^ 8)) = Int.repr (sum mod 2 ^ 8)).
  { apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia. change (two_p 8 - 1) with (2 ^ 8 - 1). lia. }
  rewrite !in_range. reflexivity.
Qed.

Lemma encoded_byte : forall numbers position landing offset,
  Zlength numbers = 9 -> Forall (fun limb => 0 <= limb < 2 ^ limb_bits) numbers ->
  0 <= position < 66 -> 8 * position = limb_bits * landing + offset -> 0 <= offset < limb_bits ->
  0 <= landing < 9 ->
  (Znth landing numbers / 2 ^ offset +
   (if andb (limb_bits <? offset + 8) (landing + 1 <? 9)
    then Znth (landing + 1) numbers * 2 ^ (limb_bits - offset) else 0)) mod 2 ^ 8
  = Znth (65 - position) (bytes_of_number 66 (limbs_value numbers)).
Proof.
  intros numbers position landing offset has_nine all_fit position_fits bits_split offset_fits landing_fits.
  rewrite Znth_bytes_of_number by lia.
  replace (8 * (66 - 1 - (65 - position))) with (limb_bits * landing + offset) by lia.
  rewrite byte_of_limbs by assumption.
  destruct (Z.ltb_spec (landing + 1) 9) as [has_next | is_last];
    destruct (Z.ltb_spec limb_bits (offset + 8)) as [crosses | stays]; cbn [andb].
  - f_equal. ring.
  - (* the next limb weighs 2^(58 - offset), at least 2^8: nothing in this byte *)
    replace (2 ^ (limb_bits - offset) * Znth (landing + 1) numbers)
      with (Znth (landing + 1) numbers * 2 ^ (limb_bits - offset - 8) * 2 ^ 8)
      by (rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia; replace (limb_bits - offset - 8 + 8) with (limb_bits - offset) by lia; ring).
    rewrite Z.add_0_r, Z.mod_add by discriminate. reflexivity.
  - rewrite !Z.mul_0_r, !Z.add_0_r. reflexivity.
  - rewrite !Z.mul_0_r, !Z.add_0_r. reflexivity.
Qed.

Lemma written_bytes_step : forall (numbers : list Z) position,
  Zlength numbers = 66 -> 0 <= position < 66 ->
  upd_Znth (66 - 1 - position) (Zrepeat Vundef (66 - position) ++ byte_values (sublist (66 - position) 66 numbers))
    (Vint (Int.repr (Znth (65 - position) numbers)))
  = Zrepeat Vundef (66 - (position + 1)) ++ byte_values (sublist (66 - (position + 1)) 66 numbers).
Proof. intros. unfold byte_values. list_solve. Qed.

Lemma body_bytes_from_limbs : semax_body Vprog Gprog f_p521_bytes_from_limbs bytes_from_limbs_spec.
Proof.
  start_function.
  rename H into has_nine. rename H0 into all_fit.
  set (value := limbs_value numbers).
  set (encoding := bytes_of_number 66 value).
  forward_for_simple_bound 66 (EX position : Z,
    PROP ()
    LOCAL (temp _bytes bytes; temp _limbs limbs)
    SEP (data_at bytes_share (tarray tuchar 66)
           (Zrepeat Vundef (66 - position) ++ byte_values (sublist (66 - position) 66 encoding)) bytes;
         data_at limbs_share (tarray tulong 9) (words numbers) limbs))%assert.
  - entailer!.
  - forward. forward. forward.
    fold_constants. rewrite mul64_repr, divu_word, modu_word by rep_lia.
    rewrite Int64.unsigned_repr by (pose proof (Z.mod_pos_bound (8 * i) 58 ltac:(lia)); rep_lia).
    pose proof (Z.div_mod (8 * i) 58 ltac:(lia)) as bits_split.
    pose proof (Z.mod_pos_bound (8 * i) 58 ltac:(lia)) as offset_fits.
    set (landing := 8 * i / 58) in *. set (offset := 8 * i mod 58) in *.
    assert (landing_fits : 0 <= landing < 9) by (unfold landing; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    forward.
    { entailer!. rewrite Znth_words by lia. exact I. }
    rewrite Znth_words by lia.
    forward.
    { entailer!; change (Int.unsigned Int64.iwordsize') with 64; lia. }
    rewrite (Int.unsigned_repr offset) by rep_lia.
    assert (landing_limb_fits : 0 <= Znth landing numbers < 2 ^ limb_bits)
      by (apply (proj1 (Forall_Znth _ _) all_fit); lia).
    rewrite shift_right_word by (unfold limb_bits in *; lia).
    forward.
    forward_if (temp _t'1 (Vint (Int.repr (if andb (limb_bits <? offset + 8) (landing + 1 <? 9) then 1 else 0)))).
    + forward. entailer!.
      assert (crosses : (limb_bits <? offset + 8) = true).
      { unfold limb_bits. destruct (zlt 58 (offset + 8)); [apply Z.ltb_lt; lia | discriminate]. }
      rewrite crosses. cbn [andb].
      unfold Int64.cmpu, Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
      destruct (zlt (landing + 1) 9); destruct (Z.ltb_spec (landing + 1) 9); try lia; reflexivity.
    + forward. entailer!.
      assert (not_crossing : (limb_bits <? offset + 8) = false).
      { unfold limb_bits. destruct (zlt 58 (offset + 8)); [discriminate | apply Z.ltb_ge; lia]. }
      rewrite not_crossing. reflexivity.
    +
      forward_if (temp _byte_bits (Vlong (Int64.repr (Znth landing numbers / 2 ^ offset +
        (if andb (limb_bits <? offset + 8) (landing + 1 <? 9)
         then Znth (landing + 1) numbers * 2 ^ (limb_bits - offset) else 0))))).
      * destruct (andb (limb_bits <? offset + 8) (landing + 1 <? 9)) eqn:crosses;
          [|exfalso; match goal with not_zero : Int.repr _ <> Int.zero |- _ => apply not_zero end; reflexivity].
        apply andb_true_iff in crosses as [crosses next_fits].
        apply Z.ltb_lt in crosses. apply Z.ltb_lt in next_fits.
        assert (next_limb_fits : 0 <= Znth (landing + 1) numbers < 2 ^ limb_bits)
          by (apply (proj1 (Forall_Znth _ _) all_fit); lia).
        forward.
        { entailer!. rewrite Znth_words by lia. exact I. }
        rewrite Znth_words by lia.
        forward.
        { entailer!; change (Int.unsigned Int64.iwordsize') with 64; unfold limb_bits in *; lia. }
        entailer!.
        unfold limb_bits in *. symmetry.
        rewrite shl_is_product by lia.
        rewrite Int64.or_commut, or_is_sum; [f_equal; f_equal; ring | lia |].
        assert (0 <= Znth landing numbers / 2 ^ offset < 2 ^ (58 - offset)).
        { split; [apply Z.div_pos; [lia | apply pow2_positive; lia]|].
          apply Z.div_lt_upper_bound; [apply pow2_positive; lia|].
          rewrite <- Z.pow_add_r by lia.
          replace (offset + (58 - offset)) with 58 by lia. lia. }
        lia.
      * forward.
        destruct (andb (limb_bits <? offset + 8) (landing + 1 <? 9)) eqn:crosses;
          [match goal with is_zero : Int.repr _ = Int.zero |- _ => discriminate is_zero end|].
        entailer!.
      * assert (byte_sum_natural : 0 <= Znth landing numbers / 2 ^ offset +
          (if andb (limb_bits <? offset + 8) (landing + 1 <? 9)
           then Znth (landing + 1) numbers * 2 ^ (limb_bits - offset) else 0)).
        { apply Z.add_nonneg_nonneg; [apply Z.div_pos; [lia | apply pow2_positive; lia]|].
          destruct (andb _ _) eqn:crosses_here; [|lia]. apply Z.mul_nonneg_nonneg; [|apply Z.pow_nonneg; lia].
          apply andb_true_iff in crosses_here as [_ next_here]. apply Z.ltb_lt in next_here.
          apply (proj1 (Forall_Znth _ _) all_fit); lia. }
        forward.
        rewrite stored_byte_value by assumption.
        rewrite (encoded_byte numbers i landing offset) by (first [assumption | unfold limb_bits in *; lia]).
        fold value encoding.
        rewrite written_bytes_step by (try (unfold encoding; rewrite Zlength_bytes_of_number); lia).
        entailer!.
  - entailer!.
Qed.

Lemma body_field_to_bytes : semax_body Vprog Gprog f_p521_field_to_bytes field_to_bytes_spec.
Proof.
  start_function.
  rename H into is_tight_element.
  forward_call (v_canonical, element, Tsh, element_share, limbs).
  Intros canonical. rename H into is_canonical.
  pose proof is_canonical as [[has_nine [canonical_fit below_prime]] _].
  assert (canonical_nine : Zlength canonical = 9) by (rewrite Zlength_correct; unfold limb_count in has_nine; lia).
  forward_call (bytes, v_canonical, bytes_share, Tsh, canonical).
  Exists (bytes_of_number 66 (limbs_value canonical)).
  entailer!.
  assert (canonical_natural : 0 <= limbs_value canonical).
  { apply limbs_value_nonneg. eapply Forall_impl; [|exact canonical_fit]. intros limb limb_fits. simpl in limb_fits. lia. }
  split; [apply bytes_of_number_fit; lia|].
  assert (below_bytes : limbs_value canonical < 2 ^ (8 * 66))
    by (apply (Z.lt_trans _ field_prime); [assumption | reflexivity]).
  rewrite big_endian_value_of_bytes, Z.mod_small by lia.
  apply canonical_value. assumption.
Qed.
