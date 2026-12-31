(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The signed digits of a public number in C, `p521_wnaf_digits` of src/wnaf.h: the loop writes, place by place,
   the digits that `signed_digits` gives. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Specs CanonicalForm SignedDigits ScalarSpecs ScalarReading
  PublicNumbers.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.

(* ---- The digits, place by place ---- *)

Lemma length_digits_from : forall window value count place skipped carry,
  length (digits_from window value count place skipped carry) = count.
Proof.
  intros window value count. induction count as [| others induction_hypothesis]; intros place skipped carry;
    [reflexivity |].
  cbn [digits_from]. destruct skipped as [| still]; [| cbn [length]; rewrite induction_hypothesis; reflexivity].
  destruct (_ =? _); [cbn [length]; rewrite induction_hypothesis; reflexivity |].
  destruct (_ <=? _); cbn [length]; rewrite induction_hypothesis; reflexivity.
Qed.

Lemma Zlength_signed_digits : forall window value bit_length, 0 <= bit_length ->
  Zlength (signed_digits window value bit_length) = bit_length + 1.
Proof.
  intros window value bit_length is_natural. unfold signed_digits.
  rewrite Zlength_correct, length_digits_from. lia.
Qed.

(* The places that a digit covers are zero, then the walk goes on from the place after them. *)
Lemma digits_from_skipped : forall window value count place skipped carry,
  digits_from window value count place skipped carry
  = repeat 0 (Nat.min skipped count)
    ++ digits_from window value (count - skipped) (place + Z.of_nat skipped) O carry.
Proof.
  intros window value count. induction count as [| others induction_hypothesis]; intros place skipped carry.
  - rewrite Nat.min_0_r. reflexivity.
  - destruct skipped as [| still].
    + rewrite Z.add_0_r. reflexivity.
    + cbn [digits_from Nat.min repeat app Nat.sub]. rewrite induction_hypothesis. f_equal. f_equal. f_equal. lia.
Qed.

(* Where the loop of the code stands: the digits from place `bit` on are those that a walk from there gives. *)
Definition walks_on (window value bit_length bit carry : Z) : Prop :=
  bit <= bit_length + 1 ->
  sublist bit (bit_length + 1) (signed_digits window value bit_length)
  = digits_from window value (Z.to_nat (bit_length + 1 - bit)) bit O carry.

Lemma walks_on_start : forall window value bit_length, 0 <= bit_length -> walks_on window value bit_length 0 0.
Proof.
  intros window value bit_length is_natural _. rewrite sublist_same by (rewrite ?Zlength_signed_digits; lia).
  rewrite Z.sub_0_r. reflexivity.
Qed.

(* The digits from a place: the one there, then the others. *)
Lemma sublist_digit_and_rest : forall (digits : list Z) bit length, 0 <= bit < length -> length = Zlength digits ->
  sublist bit length digits = Znth bit digits :: sublist (bit + 1) length digits.
Proof. intros digits bit length is_place is_length. subst length. list_solve. Qed.

(* A bit equal to the carry gives a zero, and the walk goes on from the next place. *)
Lemma walks_on_without_digit : forall window value bit_length bit carry,
  0 <= bit_length -> 0 <= bit <= bit_length -> walks_on window value bit_length bit carry ->
  value / 2 ^ bit mod 2 = carry ->
  Znth bit (signed_digits window value bit_length) = 0 /\ walks_on window value bit_length (bit + 1) carry.
Proof.
  intros window value bit_length bit carry length_natural is_place walking same_bit.
  specialize (walking ltac:(lia)).
  rewrite sublist_digit_and_rest in walking by (rewrite ?Zlength_signed_digits; lia).
  replace (Z.to_nat (bit_length + 1 - bit)) with (S (Z.to_nat (bit_length + 1 - (bit + 1)))) in walking by lia.
  cbn [digits_from] in walking. rewrite same_bit, Z.eqb_refl in walking.
  injection walking as digit_is rest_is. split; [exact digit_is |]. intros _. exact rest_is.
Qed.

(* The digit that a window gives, and the carry after it. *)
Definition window_digit (window value bit carry : Z) : Z :=
  let raw := value / 2 ^ bit mod 2 ^ window + carry in
  if 2 ^ (window - 1) <=? raw then raw - 2 ^ window else raw.

Definition window_carry (window value bit carry : Z) : Z :=
  let raw := value / 2 ^ bit mod 2 ^ window + carry in
  if 2 ^ (window - 1) <=? raw then 1 else 0.

(* A bit that is not the carry gives the digit of its window, zeros where the window covers, and the walk goes on
   after the window. *)
Lemma walks_on_with_digit : forall window value bit_length bit carry,
  1 <= window -> 0 <= bit_length -> 0 <= bit <= bit_length -> walks_on window value bit_length bit carry ->
  value / 2 ^ bit mod 2 <> carry ->
  Znth bit (signed_digits window value bit_length) = window_digit window value bit carry /\
  (forall place, bit < place < bit + window -> place <= bit_length ->
     Znth place (signed_digits window value bit_length) = 0) /\
  walks_on window value bit_length (bit + window) (window_carry window value bit carry).
Proof.
  intros window value bit_length bit carry window_positive length_natural is_place walking other_bit.
  specialize (walking ltac:(lia)).
  rewrite sublist_digit_and_rest in walking by (rewrite ?Zlength_signed_digits; lia).
  replace (Z.to_nat (bit_length + 1 - bit)) with (S (Z.to_nat (bit_length + 1 - (bit + 1)))) in walking by lia.
  cbn [digits_from] in walking. apply Z.eqb_neq in other_bit. rewrite other_bit in walking.
  unfold window_digit, window_carry.
  set (raw := value / 2 ^ bit mod 2 ^ window + carry) in *.
  set (rest := sublist (bit + 1) (bit_length + 1) (signed_digits window value bit_length)) in *.
  assert (rest_length : Zlength rest = bit_length + 1 - (bit + 1))
    by (unfold rest; rewrite Zlength_sublist by (rewrite ?Zlength_signed_digits; lia); lia).
  assert (rest_place : forall place, bit < place <= bit_length ->
            Znth place (signed_digits window value bit_length) = Znth (place - (bit + 1)) rest)
    by (intros place is_inside; unfold rest; rewrite Znth_sublist by lia; f_equal; lia).
  destruct (2 ^ (window - 1) <=? raw);
    injection walking as digit_is rest_is; rewrite digits_from_skipped in rest_is;
    (split; [exact digit_is | split]).
  all: try (intros place is_inside is_below; rewrite rest_place by lia; rewrite rest_is;
            rewrite app_Znth1 by (rewrite Zlength_correct, repeat_length; lia);
            exact (Znth_repeat (A := Z) _ _)).
  all: intros is_below_end;
       assert (zeros_length : Zlength (repeat 0 (Nat.min (Z.to_nat window - 1)
                                (Z.to_nat (bit_length + 1 - (bit + 1))))) = window - 1)
         by (rewrite Zlength_correct, repeat_length; lia);
       replace (sublist (bit + window) (bit_length + 1) (signed_digits window value bit_length))
         with (sublist (window - 1) (bit_length + 1 - (bit + 1)) rest)
         by (unfold rest; rewrite sublist_sublist by (rewrite ?Zlength_signed_digits; lia); f_equal; lia);
       rewrite rest_is, sublist_app2 by (rewrite ?Zlength_correct, ?length_digits_from in *; lia);
       rewrite zeros_length, sublist_same by (rewrite ?Zlength_correct, ?length_digits_from; lia);
       f_equal; lia.
Qed.

(* ---- What the array holds ---- *)

(* The digits below `written`, and the zeros that the code wrote first everywhere else. *)
Definition written_digits (digits : list Z) (written : Z) : list Z :=
  map (fun place => if place <? written then Znth place digits else 0) (upto (Z.to_nat (Zlength digits))).

Lemma Zlength_written_digits : forall digits written, Zlength (written_digits digits written) = Zlength digits.
Proof.
  intros digits written. unfold written_digits. rewrite Zlength_map, Zlength_upto.
  rewrite Z2Nat.id by (apply Zlength_nonneg). reflexivity.
Qed.

Lemma Znth_written_digits : forall digits written place, 0 <= place < Zlength digits ->
  Znth place (written_digits digits written) = if place <? written then Znth place digits else 0.
Proof.
  intros digits written place is_place. unfold written_digits.
  rewrite Znth_map by (rewrite Zlength_upto, Z2Nat.id by apply Zlength_nonneg; lia).
  rewrite Znth_upto by (rewrite Z2Nat.id by apply Zlength_nonneg; lia). reflexivity.
Qed.

Lemma written_digits_none : forall digits, written_digits digits 0 = Zrepeat 0 (Zlength digits).
Proof.
  intros digits. apply Znth_eq_ext; rewrite Zlength_written_digits, ?Zlength_Zrepeat by apply Zlength_nonneg;
    [reflexivity |].
  intros place is_place. rewrite Znth_written_digits, Znth_Zrepeat by lia.
  destruct (Z.ltb_spec place 0); [lia | reflexivity].
Qed.

Lemma written_digits_all : forall digits written, Zlength digits <= written -> written_digits digits written = digits.
Proof.
  intros digits written all_written. apply Znth_eq_ext; rewrite ?Zlength_written_digits; [reflexivity |].
  intros place is_place. rewrite Znth_written_digits by lia.
  destruct (Z.ltb_spec place written); [reflexivity | lia].
Qed.

Lemma written_digits_step : forall digits written, 0 <= written < Zlength digits ->
  upd_Znth written (written_digits digits written) (Znth written digits) = written_digits digits (written + 1).
Proof.
  intros digits written is_place. apply Znth_eq_ext;
    rewrite ?Zlength_upd_Znth, ?Zlength_written_digits; [reflexivity |].
  intros place is_inside. rewrite Znth_written_digits by lia.
  destruct (Z.eq_dec place written) as [-> | different].
  - rewrite upd_Znth_same by (rewrite Zlength_written_digits; lia).
    destruct (Z.ltb_spec written (written + 1)); [reflexivity | lia].
  - rewrite upd_Znth_diff by (rewrite ?Zlength_written_digits; lia). rewrite Znth_written_digits by lia.
    destruct (Z.ltb_spec place written), (Z.ltb_spec place (written + 1)); try reflexivity; lia.
Qed.

(* Places that hold a zero need no writing. *)
Lemma written_digits_over_zeros : forall digits written further, written <= further ->
  (forall place, written <= place < further -> place < Zlength digits -> Znth place digits = 0) ->
  written_digits digits further = written_digits digits written.
Proof.
  intros digits written further is_further zeros. apply Znth_eq_ext; rewrite ?Zlength_written_digits;
    [reflexivity |].
  intros place is_place. rewrite !Znth_written_digits by lia.
  destruct (Z.ltb_spec place further), (Z.ltb_spec place written); try reflexivity; try lia.
  apply zeros; lia.
Qed.

(* ---- The loop of the code ---- *)

Lemma int_power_of_two : forall bits, 0 <= bits < 31 -> Int.shl (Int.repr 1) (Int.repr bits) = Int.repr (2 ^ bits).
Proof.
  intros bits bits_fit. rewrite Int.shl_mul_two_p, Int.unsigned_repr by rep_lia.
  rewrite two_p_correct, mul_repr, Z.mul_1_l. reflexivity.
Qed.

Lemma window_digit_bounds : forall window value bit carry, 2 <= window <= 15 -> 0 <= carry <= 1 ->
  - 2 ^ (window - 1) <= window_digit window value bit carry <= 2 ^ (window - 1) /\
  0 <= window_carry window value bit carry <= 1.
Proof.
  intros window value bit carry window_fits carry_fits. unfold window_digit, window_carry.
  pose proof (Z.mod_pos_bound (value / 2 ^ bit) (2 ^ window) ltac:(lia)) as window_bounds.
  assert (twice : 2 ^ window = 2 * 2 ^ (window - 1))
    by (rewrite <- (Z.pow_1_r 2) at 2; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  destruct (Z.leb_spec (2 ^ (window - 1)) (value / 2 ^ bit mod 2 ^ window + carry)); lia.
Qed.

Lemma body_wnaf_digits : semax_body Vprog Gprog f_p521_wnaf_digits wnaf_digits_spec.
Proof.
  start_function.
  rename H into length_fits. rename H0 into value_fits. rename H1 into window_fits.
  pose proof (Zlength_signed_digits window value bit_length ltac:(lia)) as digits_length.
  set (digits_list := signed_digits window value bit_length) in *.
  forward_loop (EX place : Z,
    PROP (0 <= place <= bit_length + 1)
    LOCAL (temp _i (Vlong (Int64.repr place)); temp _digits digits; temp _number number;
           temp _bit_length (Vlong (Int64.repr bit_length)); temp _window (Vint (Int.repr window)))
    SEP (data_at digits_share (tarray tshort (bit_length + 1))
           (digit_values (Zrepeat 0 place) ++ Zrepeat Vundef (bit_length + 1 - place)) digits;
         data_at number_share public_number_type (words (public_words value)) number))%assert
    break: (PROP ()
    LOCAL (temp _digits digits; temp _number number;
           temp _bit_length (Vlong (Int64.repr bit_length)); temp _window (Vint (Int.repr window)))
    SEP (data_at digits_share (tarray tshort (bit_length + 1)) (digit_values (Zrepeat 0 (bit_length + 1))) digits;
         data_at number_share public_number_type (words (public_words value)) number))%assert.
  - forward. Exists 0. entailer!. rewrite data_at__tarray. apply derives_refl.
  - Intros place. rename H into place_fits.
    forward_if.
    + forward. forward. Exists (place + 1). entailer!.
      apply derives_refl'. f_equal. unfold digit_values. list_solve.
    + forward. entailer!.
      assert (place_is : place = bit_length + 1) by lia. subst place.
      rewrite Z.sub_diag, Zrepeat_0, app_nil_r. apply derives_refl.
  - forward.
    { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
    forward.
    { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
    forward. forward. forward. fold_constants.
    rewrite sub_repr, !int_power_of_two by lia.
    replace (Zrepeat 0 (bit_length + 1)) with (written_digits digits_list 0)
      by (rewrite written_digits_none, digits_length; reflexivity).
    forward_loop (EX bit : Z, EX carry : Z, EX count : Z,
      PROP (0 <= bit <= bit_length + window; 0 <= carry <= 1; 0 <= count <= bit; count <= bit_length + 1;
            walks_on window value bit_length bit carry;
            forall place, count <= place < bit -> place <= bit_length -> Znth place digits_list = 0)
      LOCAL (temp _bit (Vlong (Int64.repr bit)); temp _digit_count (Vlong (Int64.repr count));
             temp _carry (Vint (Int.repr carry)); temp _full_range (Vint (Int.repr (2 ^ window)));
             temp _half_range (Vint (Int.repr (2 ^ (window - 1)))); temp _digits digits; temp _number number;
             temp _bit_length (Vlong (Int64.repr bit_length)); temp _window (Vint (Int.repr window)))
      SEP (data_at digits_share (tarray tshort (bit_length + 1)) (digit_values (written_digits digits_list bit))
             digits;
           data_at number_share public_number_type (words (public_words value)) number))%assert
    break: (EX count : Z,
      PROP (0 <= count <= bit_length + 1;
            forall place, count <= place <= bit_length -> Znth place digits_list = 0)
      LOCAL (temp _digit_count (Vlong (Int64.repr count)))
      SEP (data_at digits_share (tarray tshort (bit_length + 1)) (digit_values digits_list) digits;
           data_at number_share public_number_type (words (public_words value)) number))%assert.
    + Exists 0 0 0. entailer!. exact (walks_on_start window value bit_length ltac:(lia)).
    + Intros bit carry count.
      rename H into bit_fits. rename H0 into carry_fits. rename H1 into count_fits. rename H2 into count_below.
      rename H3 into walking. rename H4 into zeros_before.
      assert (value_small : 0 <= value < public_number_bound).
      { unfold public_number_bound. split; [lia |].
        apply (Z.lt_le_trans _ (2 ^ bit_length)); [lia | apply Z.pow_le_mono_r; lia]. }
      forward_if.
      * forward_call (number, number_share, value, bit, 1).
        forward_if.
        -- forward. forward.
           change (let (q, _) := Z.div_eucl value (2 ^ bit) in q) with (value / 2 ^ bit) in H0.
           change (2 ^ 1) with 2 in *.
           assert (same_bit : value / 2 ^ bit mod 2 = carry).
           { pose proof (Z.mod_pos_bound (value / 2 ^ bit) 2 ltac:(lia)). apply repr_inj_unsigned in H0; rep_lia. }
           destruct (walks_on_without_digit window value bit_length bit carry ltac:(lia) ltac:(lia) walking same_bit)
             as [zero_here walking_next].
           Exists (bit + 1) carry count. entailer!.
           { intros place is_place is_below. destruct (Z.eq_dec place bit) as [-> | other];
               [exact zero_here | apply zeros_before; lia]. }
           { rewrite (written_digits_over_zeros digits_list bit (bit + 1)); [apply derives_refl | lia |].
             intros place is_place _. replace place with bit by lia. exact zero_here. }
        -- change (let (q, _) := Z.div_eucl value (2 ^ bit) in q) with (value / 2 ^ bit) in H0.
           change (2 ^ 1) with 2 in *.
           assert (other_bit : value / 2 ^ bit mod 2 <> carry) by (intros same; rewrite same in H0; contradiction).
           destruct (walks_on_with_digit window value bit_length bit carry ltac:(lia) ltac:(lia) ltac:(lia) walking
             other_bit) as (digit_here & zeros_after & walking_next).
           destruct (window_digit_bounds window value bit carry window_fits carry_fits)
             as [digit_bounds next_carry_bounds].
           assert (window_value_fits : 0 <= value / 2 ^ bit mod 2 ^ window < 2 ^ 15).
           { pose proof (Z.mod_pos_bound (value / 2 ^ bit) (2 ^ window) ltac:(lia)).
             assert (2 ^ window <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). lia. }
           assert (half_fits : 2 ^ (window - 1) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia).
           assert (twice : 2 ^ window = 2 * 2 ^ (window - 1))
             by (rewrite <- (Z.pow_1_r 2) at 2; rewrite <- Z.pow_add_r by lia; f_equal; lia).
           forward_call (number, number_share, value, bit, window).
           forward.
           { entailer!. change (let (q, _) := Z.div_eucl value (2 ^ bit) in q) with (value / 2 ^ bit).
             rewrite !Int.signed_repr by rep_lia. rep_lia. }
           forward.
           rewrite add_repr.
           forward_if (PROP ()
             LOCAL (temp _carry (Vint (Int.repr (window_carry window value bit carry)));
                    temp _digit (Vint (Int.repr (window_digit window value bit carry)));
                    temp _bit (Vlong (Int64.repr bit)); temp _digit_count (Vlong (Int64.repr count));
                    temp _full_range (Vint (Int.repr (2 ^ window)));
                    temp _half_range (Vint (Int.repr (2 ^ (window - 1))));
                    temp _digits digits; temp _number number; temp _bit_length (Vlong (Int64.repr bit_length));
                    temp _window (Vint (Int.repr window)))
             SEP (data_at number_share public_number_type (words (public_words value)) number;
                  data_at digits_share (tarray tshort (bit_length + 1))
                    (digit_values (written_digits digits_list bit)) digits)).
           { change (let (q, _) := Z.div_eucl value (2 ^ bit) in q) with (value / 2 ^ bit) in H1.
             rewrite !Int.signed_repr in H1 by rep_lia.
             forward.
             { entailer!. change (let (q, _) := Z.div_eucl value (2 ^ bit) in q) with (value / 2 ^ bit).
               rewrite !Int.signed_repr by rep_lia. rep_lia. }
             forward.
             entailer!. unfold window_carry, window_digit.
             destruct (Z.leb_spec (2 ^ (window - 1)) (value / 2 ^ bit mod 2 ^ window + carry)); [| lia].
             split; reflexivity. }
           { forward. entailer!.
             change (let (q, _) := Z.div_eucl value (2 ^ bit) in q) with (value / 2 ^ bit) in H1.
             rewrite !Int.signed_repr in H1 by rep_lia.
             unfold window_carry, window_digit.
             destruct (Z.leb_spec (2 ^ (window - 1)) (value / 2 ^ bit mod 2 ^ window + carry)); [lia |].
             split; reflexivity. }
           forward. forward. forward.
           Exists (bit + window) (window_carry window value bit carry) (bit + 1). entailer!.
           { intros place is_place is_below. apply zeros_after; lia. }
           { assert (digit_short : - two_p (16 - 1) <= Int.signed (Int.repr (window_digit window value bit carry))
                                   <= two_p (16 - 1) - 1)
               by (rewrite Int.signed_repr by rep_lia; change (two_p (16 - 1)) with (2 ^ 15); lia).
             rewrite !sign_ext_inrange by (rewrite ?sign_ext_inrange by assumption; assumption).
             rewrite <- digit_here. fold digits_list.
             rewrite (upd_Znth_map (fun digit : Z => Vint (Int.repr digit))).
             rewrite written_digits_step by lia.
             rewrite (written_digits_over_zeros digits_list (bit + 1) (bit + window)); [apply derives_refl | lia |].
             intros place is_place is_below. apply zeros_after; lia. }
      * forward. Exists count. entailer!.
        { intros place is_place. apply zeros_before; lia. }
        { rewrite written_digits_all by lia. apply derives_refl. }
    + Intros count. forward. Exists count. entailer!.
      apply Forall_Znth. rewrite Zlength_sublist by lia. intros place is_place.
      rewrite Znth_sublist by lia. apply H0. lia.
Qed.
