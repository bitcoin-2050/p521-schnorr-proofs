(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What a multiplication needs to know of the signed digits: how many they are, and that the multiple that each asks
   for is in the table of its window. That they stand for their number is proved in Lean, on the same function. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification SignedDigits MultiplicationFormulas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma length_digits_from : forall count window value place skipped carry,
  length (digits_from window value count place skipped carry) = count.
Proof.
  induction count as [| count same]; intros; [reflexivity |]. cbn [digits_from]. destruct skipped.
  - destruct (_ =? carry); [cbn; now rewrite same |]. destruct (_ <=? _); cbn; now rewrite same.
  - cbn. now rewrite same.
Qed.

Lemma length_signed_digits : forall window value bit_length,
  length (signed_digits window value bit_length) = Z.to_nat (bit_length + 1).
Proof. intros. apply length_digits_from. Qed.

(* The digit is within the window, and its multiple is one of the 2^(window - 2) of the table. *)
Definition fits_window (window digit : Z) : Prop :=
  - 2 ^ (window - 1) < digit < 2 ^ (window - 1) /\ 0 <= odd_multiple_index digit < 2 ^ (window - 2).

Lemma zero_fits : forall window, 2 <= window -> fits_window window 0.
Proof.
  intros window is_window. unfold fits_window, odd_multiple_index.
  pose proof (Z.pow_pos_nonneg 2 (window - 1) ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (window - 2) ltac:(lia) ltac:(lia)). change (Z.abs 0 / 2) with 0. lia.
Qed.

Lemma odd_digit_fits : forall window digit, 2 <= window -> digit mod 2 = 1 ->
  - 2 ^ (window - 1) < digit < 2 ^ (window - 1) -> fits_window window digit.
Proof.
  intros window digit is_window is_odd is_small. split; [exact is_small |]. unfold odd_multiple_index.
  assert (is_double : 2 ^ (window - 1) = 2 * 2 ^ (window - 2))
    by (replace (window - 1) with (Z.succ (window - 2)) by lia; apply Z.pow_succ_r; lia).
  split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; lia.
Qed.

(* A window whose lowest bit is not the carry gives an odd number below its size. *)
Lemma window_is_odd : forall value place window carry, 2 <= window -> 0 <= carry <= 1 ->
  value / 2 ^ place mod 2 <> carry ->
  (value / 2 ^ place mod 2 ^ window + carry) mod 2 = 1 /\
  0 < value / 2 ^ place mod 2 ^ window + carry < 2 ^ window.
Proof.
  intros value place window carry is_window is_bit is_other. set (bits := value / 2 ^ place) in *.
  assert (is_double : 2 ^ window = 2 * 2 ^ (window - 1))
    by (replace window with (Z.succ (window - 1)) at 1 by lia; apply Z.pow_succ_r; lia).
  pose proof (Z.pow_pos_nonneg 2 (window - 1) ltac:(lia) ltac:(lia)) as is_positive.
  pose proof (Z.mod_pos_bound bits (2 ^ window) ltac:(lia)) as is_below.
  assert (same_bit : bits mod 2 ^ window mod 2 = bits mod 2).
  { apply Z.mod_mod_divide. exists (2 ^ (window - 1)). lia. }
  pose proof (Z.mod_pos_bound bits 2 ltac:(lia)).
  assert (is_odd : (bits mod 2 ^ window + carry) mod 2 = 1).
  { rewrite Zplus_mod, same_bit. assert (carry = 0 \/ carry = 1) as [-> | ->] by lia;
      assert (bits mod 2 = 0 \/ bits mod 2 = 1) as [is_zero | is_one] by lia; rewrite ?is_zero, ?is_one in *;
      first [reflexivity | lia]. }
  split; [exact is_odd |].
  assert (is_not_end : bits mod 2 ^ window + carry <> 2 ^ window)
    by (intros is_end; rewrite is_end, is_double, Z.mul_comm, Z.mod_mul in is_odd; lia).
  assert (is_not_zero : bits mod 2 ^ window + carry <> 0) by (intros is_zero; rewrite is_zero in is_odd; discriminate).
  lia.
Qed.

Lemma digits_from_fit : forall count window value place skipped carry, 2 <= window -> 0 <= carry <= 1 ->
  Forall (fits_window window) (digits_from window value count place skipped carry).
Proof.
  induction count as [| count they_fit]; intros window value place skipped carry is_window is_bit; [constructor |].
  cbn [digits_from]. destruct skipped as [| skipped].
  - destruct (Z.eqb_spec (value / 2 ^ place mod 2) carry) as [is_carry | is_other].
    + constructor; [now apply zero_fits | now apply they_fit].
    + destruct (window_is_odd value place window carry is_window is_bit is_other) as [is_odd is_below].
      assert (is_double : 2 ^ window = 2 * 2 ^ (window - 1))
        by (replace window with (Z.succ (window - 1)) at 1 by lia; apply Z.pow_succ_r; lia).
      destruct (Z.leb_spec (2 ^ (window - 1)) (value / 2 ^ place mod 2 ^ window + carry)) as [is_large | is_small].
      * constructor; [| apply they_fit; lia]. apply odd_digit_fits; [exact is_window | | ].
        -- rewrite Zminus_mod, is_odd, is_double, Z.mul_comm, Z.mod_mul by lia. reflexivity.
        -- assert (is_not_half : value / 2 ^ place mod 2 ^ window + carry <> 2 ^ (window - 1)).
           { intros is_half. rewrite is_half in is_odd.
             replace (window - 1) with (Z.succ (window - 2)) in is_odd by lia.
             rewrite Z.pow_succ_r, Z.mul_comm, Z.mod_mul in is_odd by lia. discriminate. }
           lia.
      * constructor; [| apply they_fit; lia]. apply odd_digit_fits; [exact is_window | exact is_odd | lia].
  - constructor; [now apply zero_fits | now apply they_fit].
Qed.

Lemma signed_digits_fit : forall window value bit_length, 2 <= window ->
  Forall (fits_window window) (signed_digits window value bit_length).
Proof. intros. apply digits_from_fit; lia. Qed.
