(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The 128-bit functions of src/int128.h, in their portable version: two 64-bit words, and a product by
   halves. Each one computes on whole numbers what its name says; a number of 2^128 or more loses its
   higher bits, and the functions above show that they never reach it. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Program Specs.
Local Open Scope Z_scope.

(* The simplifications of VST leave powers, quotients and rests as they are written. *)
Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.

Lemma body_uint128_set : semax_body Vprog Gprog f_p521_uint128_set uint128_set_spec.
Proof.
  start_function. unfold fits_word in *.
  forward. forward. entailer!.
  unfold uint128. rewrite Z.div_small by lia. apply derives_refl.
Qed.

Lemma body_uint128_low_word : semax_body Vprog Gprog f_p521_uint128_low_word uint128_low_word_spec.
Proof. start_function. unfold uint128. forward. forward. Qed.

(* The carry of the low words. *)
Lemma add_word_high : forall value word,
  0 <= value -> fits_word word ->
  (value + word) / 2 ^ 64
    = value / 2 ^ 64 + (if (value + word) mod 2 ^ 64 <? word then 1 else 0).
Proof.
  unfold fits_word. intros value word is_natural word_fits.
  pose proof (Z.div_mod value (2 ^ 64) ltac:(lia)) as split_value.
  pose proof (Z.mod_pos_bound value (2 ^ 64) ltac:(lia)) as rest_fits.
  set (high := value / 2 ^ 64) in *. set (low := value mod 2 ^ 64) in *.
  assert (sum_split : value + word = high * 2 ^ 64 + (low + word)) by lia.
  rewrite sum_split, Z.div_add_l, (Z.add_comm (high * _)), Z.mod_add by lia. f_equal.
  destruct (Z_lt_dec (low + word) (2 ^ 64)).
  - rewrite Z.div_small, Z.mod_small by lia. destruct (Z.ltb_spec (low + word) word); lia.
  - assert (above : low + word = 1 * 2 ^ 64 + (low + word - 2 ^ 64)) by lia.
    rewrite above, Z.div_add_l, Z.div_small by lia.
    rewrite (Z.add_comm (1 * _)), Z.mod_add, Z.mod_small by lia.
    destruct (Z.ltb_spec (low + word - 2 ^ 64) word); lia.
Qed.

(* The comparison by which the code finds this carry. *)
Lemma ltu_sum : forall value word,
  fits_word word ->
  Int64.ltu (Int64.repr (value + word)) (Int64.repr word) = ((value + word) mod 2 ^ 64 <? word).
Proof.
  unfold fits_word. intros value word word_fits.
  assert (max_word : Int64.max_unsigned = 2 ^ 64 - 1) by reflexivity.
  unfold Int64.ltu. rewrite Int64.unsigned_repr_eq, Int64.unsigned_repr by lia.
  change Int64.modulus with (2 ^ 64).
  destruct (Z.ltb_spec ((value + word) mod 2 ^ 64) word); [apply zlt_true | apply zlt_false]; lia.
Qed.

Lemma body_uint128_add_word : semax_body Vprog Gprog f_p521_uint128_add_word uint128_add_word_spec.
Proof.
  start_function. unfold uint128.
  forward. forward.
  rewrite add64_repr.
  forward_if (temp _t'1 (Vint (Int.repr (if (value + word) mod 2 ^ 64 <? word then 1 else 0)))).
  { rewrite ltu_sum in H1 by assumption. forward. rewrite H1. entailer!. }
  { rewrite ltu_sum in H1 by assumption. forward. rewrite H1. entailer!. }
  forward. forward. forward. forward.
  entailer!. unfold uint128. rewrite add_word_high by assumption.
  destruct ((value + word) mod 2 ^ 64 <? word); apply derives_refl.
Qed.

(* ---- The halves of a word ---- *)

Lemma low_half : forall word, fits_word word ->
  Int64.and (Int64.repr word) (Int64.repr 4294967295) = Int64.repr (word mod 2 ^ 32).
Proof.
  intros word _. rewrite and64_repr. change 4294967295 with (Z.ones 32).
  now rewrite Z.land_ones by lia.
Qed.

Lemma high_half : forall word, fits_word word ->
  Int64.shru (Int64.repr word) (Int64.repr 32) = Int64.repr (word / 2 ^ 32).
Proof.
  unfold fits_word. intros word word_fits.
  assert (max_word : Int64.max_unsigned = 2 ^ 64 - 1) by reflexivity.
  rewrite Int64.shru_div_two_p, !Int64.unsigned_repr by lia. now rewrite two_p_correct.
Qed.

Lemma half_bounds : forall word, fits_word word ->
  0 <= word mod 2 ^ 32 < 2 ^ 32 /\ 0 <= word / 2 ^ 32 < 2 ^ 32.
Proof.
  unfold fits_word. intros word word_fits. split; [apply Z.mod_pos_bound; lia|].
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma product_of_halves : forall left right,
  0 <= left < 2 ^ 32 -> 0 <= right < 2 ^ 32 -> 0 <= left * right <= (2 ^ 32 - 1) * (2 ^ 32 - 1).
Proof. intros. nia. Qed.

(* ---- The product by halves ---- *)

(* The sum of what weighs 2^32: the high half of the low product, and the low halves of the middle ones. *)
Definition middle_sum (left right : Z) : Z :=
  (left mod 2 ^ 32 * (right mod 2 ^ 32)) / 2 ^ 32
    + (left / 2 ^ 32 * (right mod 2 ^ 32)) mod 2 ^ 32
    + (left mod 2 ^ 32 * (right / 2 ^ 32)) mod 2 ^ 32.

Definition product_low (left right : Z) : Z :=
  middle_sum left right mod 2 ^ 32 * 2 ^ 32 + (left mod 2 ^ 32 * (right mod 2 ^ 32)) mod 2 ^ 32.

Definition product_high (left right : Z) : Z :=
  left / 2 ^ 32 * (right / 2 ^ 32)
    + (left / 2 ^ 32 * (right mod 2 ^ 32)) / 2 ^ 32
    + (left mod 2 ^ 32 * (right / 2 ^ 32)) / 2 ^ 32
    + middle_sum left right / 2 ^ 32.

Lemma product_split : forall left right,
  left * right = product_high left right * 2 ^ 64 + product_low left right.
Proof.
  intros left right. unfold product_high, product_low.
  pose proof (Z.div_mod left (2 ^ 32) ltac:(lia)) as split_left.
  pose proof (Z.div_mod right (2 ^ 32) ltac:(lia)) as split_right.
  pose proof (Z.div_mod (middle_sum left right) (2 ^ 32) ltac:(lia)) as split_middle.
  unfold middle_sum in split_middle at 1.
  set (left_low := left mod 2 ^ 32) in *. set (left_high := left / 2 ^ 32) in *.
  set (right_low := right mod 2 ^ 32) in *. set (right_high := right / 2 ^ 32) in *.
  pose proof (Z.div_mod (left_low * right_low) (2 ^ 32) ltac:(lia)) as split_low.
  pose proof (Z.div_mod (left_high * right_low) (2 ^ 32) ltac:(lia)) as split_first.
  pose proof (Z.div_mod (left_low * right_high) (2 ^ 32) ltac:(lia)) as split_second.
  assert (expanded : left * right = left_high * right_high * 2 ^ 64
    + (left_high * right_low + left_low * right_high) * 2 ^ 32 + left_low * right_low).
  { rewrite split_left, split_right. change (2 ^ 64) with (2 ^ 32 * 2 ^ 32). ring. }
  rewrite expanded. change (2 ^ 64) with (2 ^ 32 * 2 ^ 32). lia.
Qed.

Lemma middle_sum_fits : forall left right, fits_word left -> fits_word right ->
  0 <= middle_sum left right < 3 * 2 ^ 32.
Proof.
  intros left right left_fits right_fits.
  destruct (half_bounds left left_fits) as [left_low_fits left_high_fits].
  destruct (half_bounds right right_fits) as [right_low_fits right_high_fits].
  pose proof (product_of_halves _ _ left_low_fits right_low_fits) as low_fits.
  pose proof (Z.mod_pos_bound (left / 2 ^ 32 * (right mod 2 ^ 32)) (2 ^ 32) ltac:(lia)).
  pose proof (Z.mod_pos_bound (left mod 2 ^ 32 * (right / 2 ^ 32)) (2 ^ 32) ltac:(lia)).
  assert (0 <= (left mod 2 ^ 32 * (right mod 2 ^ 32)) / 2 ^ 32 < 2 ^ 32).
  { split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia. }
  unfold middle_sum. lia.
Qed.

Lemma product_low_fits : forall left right, fits_word (product_low left right).
Proof.
  intros left right. unfold fits_word, product_low.
  pose proof (Z.mod_pos_bound (middle_sum left right) (2 ^ 32) ltac:(lia)).
  pose proof (Z.mod_pos_bound (left mod 2 ^ 32 * (right mod 2 ^ 32)) (2 ^ 32) ltac:(lia)).
  lia.
Qed.

(* ---- Two parts of a word that share no bit ---- *)

Lemma parts_share_no_bit : forall high low bits,
  0 <= bits -> 0 <= low < 2 ^ bits -> Z.land (high * 2 ^ bits) low = 0.
Proof.
  intros high low bits is_natural low_fits. apply Z.bits_inj'. intros place is_place.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_dec place bits).
  - now rewrite Z.mul_pow2_bits_low by lia.
  - rewrite <- (Z.mod_small low (2 ^ bits)) by assumption.
    rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r.
Qed.

(* Joining them with an "or" adds them. *)
Lemma or_is_sum : forall high low bits,
  0 <= bits -> 0 <= low < 2 ^ bits ->
  Int64.or (Int64.repr (high * 2 ^ bits)) (Int64.repr low) = Int64.repr (high * 2 ^ bits + low).
Proof.
  intros high low bits is_natural low_fits.
  rewrite <- Int64.add_is_or, add64_repr; [reflexivity|].
  now rewrite and64_repr, parts_share_no_bit by assumption.
Qed.

(* A left shift multiplies. *)
Lemma shl_is_product : forall word bits, 0 <= bits < 64 ->
  Int64.shl (Int64.repr word) (Int64.repr bits) = Int64.repr (word * 2 ^ bits).
Proof.
  intros word bits bits_fit.
  assert (max_word : Int64.max_unsigned = 2 ^ 64 - 1) by reflexivity.
  rewrite Int64.shl_mul_two_p, Int64.unsigned_repr, two_p_correct, mul64_repr by lia. reflexivity.
Qed.

(* The low word of the product, as the code joins its two halves. *)
Lemma joined_halves : forall middle low,
  Int64.or (Int64.shl (Int64.repr middle) (Int64.repr 32)) (Int64.repr (low mod 2 ^ 32))
    = Int64.repr (middle mod 2 ^ 32 * 2 ^ 32 + low mod 2 ^ 32).
Proof.
  intros middle low.
  pose proof (Z.mod_pos_bound low (2 ^ 32) ltac:(lia)) as low_fits.
  rewrite shl_is_product, or_is_sum by lia.
  apply Int64.eqm_samerepr. exists (middle / 2 ^ 32).
  change Int64.modulus with (2 ^ 32 * 2 ^ 32).
  pose proof (Z.div_mod middle (2 ^ 32) ltac:(lia)). lia.
Qed.

Lemma body_uint128_add_product :
  semax_body Vprog Gprog f_p521_uint128_add_product uint128_add_product_spec.
Proof.
  start_function.
  rename H0 into left_fits. rename H1 into right_fits.
  destruct (half_bounds left left_fits) as [left_low_fits left_high_fits].
  destruct (half_bounds right right_fits) as [right_low_fits right_high_fits].
  pose proof (product_of_halves _ _ left_low_fits right_low_fits) as low_product_fits.
  pose proof (product_of_halves _ _ left_high_fits right_low_fits) as first_middle_fits.
  pose proof (product_of_halves _ _ left_low_fits right_high_fits) as second_middle_fits.
  pose proof (middle_sum_fits left right left_fits right_fits) as middle_fits.
  forward. rewrite low_half by assumption.
  forward. rewrite high_half by assumption.
  forward. rewrite low_half by assumption.
  forward. rewrite high_half by assumption.
  forward. rewrite mul64_repr.
  forward. rewrite mul64_repr.
  forward. rewrite mul64_repr.
  forward. rewrite mul64_repr.
  forward.
  rewrite high_half, !low_half, !add64_repr by (unfold fits_word; lia).
  fold (middle_sum left right).
  forward. rewrite low_half by (unfold fits_word; lia). rewrite joined_halves.
  fold (product_low left right).
  forward. rewrite !high_half, !add64_repr by (unfold fits_word; lia).
  fold (product_high left right).
  forward_call (address, sh, value, product_low left right).
  { apply product_low_fits. }
  unfold uint128.
  forward. forward. rewrite add64_repr.
  entailer!. unfold uint128.
  rewrite (product_split left right).
  replace (value + (product_high left right * 2 ^ 64 + product_low left right))
    with (value + product_low left right + product_high left right * 2 ^ 64) by lia.
  rewrite Z.div_add by lia.
  replace (Int64.repr (value + product_low left right + product_high left right * 2 ^ 64))
    with (Int64.repr (value + product_low left right)); [apply derives_refl|].
  apply Int64.eqm_samerepr. exists (- product_high left right).
  change Int64.modulus with (2 ^ 64). lia.
Qed.

(* ---- The shift ---- *)

(* A right shift of a number, on its two words. *)
Lemma shifted_low_word : forall value bits,
  0 <= value -> 1 <= bits <= 63 ->
  Int64.or (Int64.shru (Int64.repr value) (Int64.repr bits))
    (Int64.shl (Int64.repr (value / 2 ^ 64)) (Int64.repr (64 - bits)))
  = Int64.repr (value / 2 ^ bits).
Proof.
  intros value bits is_natural bits_fit.
  assert (max_word : Int64.max_unsigned = 2 ^ 64 - 1) by reflexivity.
  assert (0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (word_split : 2 ^ 64 = 2 ^ (64 - bits) * 2 ^ bits)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  pose proof (Z.mod_pos_bound value (2 ^ 64) ltac:(lia)) as low_fits.
  rewrite Int64.shru_div_two_p, Int64.unsigned_repr_eq, (Int64.unsigned_repr bits), two_p_correct by lia.
  change Int64.modulus with (2 ^ 64).
  rewrite shl_is_product by lia. rewrite Int64.or_commut, or_is_sum.
  - f_equal. pose proof (Z.div_mod value (2 ^ 64) ltac:(lia)) as value_split.
    rewrite value_split at 3. rewrite word_split at 3.
    replace (2 ^ (64 - bits) * 2 ^ bits * (value / 2 ^ 64))
      with (value / 2 ^ 64 * 2 ^ (64 - bits) * 2 ^ bits) by ring.
    now rewrite Z.div_add_l by lia.
  - lia.
  - split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
Qed.

Lemma shifted_high_word : forall value bits,
  0 <= value < 2 ^ 128 -> 1 <= bits <= 63 ->
  Int64.shru (Int64.repr (value / 2 ^ 64)) (Int64.repr bits) = Int64.repr (value / 2 ^ bits / 2 ^ 64).
Proof.
  intros value bits value_fits bits_fit.
  assert (max_word : Int64.max_unsigned = 2 ^ 64 - 1) by reflexivity.
  assert (0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (0 <= value / 2 ^ 64 < 2 ^ 64).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  rewrite Int64.shru_div_two_p, !Int64.unsigned_repr, two_p_correct by lia.
  f_equal. rewrite !Z.div_div by lia. f_equal. ring.
Qed.

Lemma body_uint128_shift_right :
  semax_body Vprog Gprog f_p521_uint128_shift_right uint128_shift_right_spec.
Proof.
  start_function. unfold uint128.
  assert (max_half : Int.max_unsigned = 2 ^ 32 - 1) by reflexivity.
  assert (shift_kept : Int.unsigned (Int.repr shift_bits) = shift_bits) by (apply Int.unsigned_repr; lia).
  assert (rest_kept : Int.unsigned (Int.sub (Int.repr 64) (Int.repr shift_bits)) = 64 - shift_bits)
    by (rewrite sub_repr; apply Int.unsigned_repr; lia).
  forward. forward. forward.
  { entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia. }
  forward. forward.
  { entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia. }
  entailer!.
  rewrite ?shift_kept, ?rest_kept, shifted_low_word, shifted_high_word by lia. apply derives_refl.
Qed.

(* ---- The sum ---- *)

(* A 64-bit word holds a number modulo 2^64. *)
Lemma repr_mod : forall value, Int64.repr (value mod 2 ^ 64) = Int64.repr value.
Proof.
  intros value. apply Int64.eqm_samerepr. exists (- (value / 2 ^ 64)).
  change Int64.modulus with (2 ^ 64). pose proof (Z.div_mod value (2 ^ 64) ltac:(lia)). lia.
Qed.

(* The high words add up, with the carry of the low ones. *)
Lemma sum_high : forall value addend,
  (value + addend mod 2 ^ 64) / 2 ^ 64 + addend / 2 ^ 64 = (value + addend) / 2 ^ 64.
Proof.
  intros value addend. pose proof (Z.div_mod addend (2 ^ 64) ltac:(lia)) as addend_split.
  rewrite <- Z.div_add by lia. f_equal. lia.
Qed.

Lemma body_uint128_add : semax_body Vprog Gprog f_p521_uint128_add uint128_add_spec.
Proof.
  start_function. unfold uint128 at 2.
  pose proof (Z.mod_pos_bound addend (2 ^ 64) ltac:(lia)) as low_fits.
  forward. forward.
  rewrite <- (repr_mod addend).
  forward_call (address, sh, value, addend mod 2 ^ 64).
  unfold uint128 at 1.
  forward. forward.
  entailer!. rewrite sum_high. unfold uint128.
  rewrite <- (repr_mod (value + addend mod 2 ^ 64)), Z.add_mod_idemp_r, !repr_mod by lia.
  cancel.
Qed.
