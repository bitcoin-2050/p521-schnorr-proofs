(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The only form of an element below p, in C: `p521_field_canonical_limbs` of src/field.h and the two
   functions it calls. Two carries leave limbs of 58 bits, 57 at the top, so a number of at most p; adding
   one then recognises p, which becomes zero. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification CarryPass Masks Program Operands WordPlacement CanonicalValues
  PointMemory Specs ElementMemory.
Local Open Scope Z_scope.

(* ---- One carry, on whole numbers ---- *)

Lemma nine_numbers_fit : forall (numbers : list Z) bound,
  Zlength numbers = 9 -> Forall (fun limb => 0 <= limb < bound) numbers ->
  forall place, (place < 9)%nat -> 0 <= nth place numbers 0 < bound.
Proof.
  intros numbers bound has_nine all_fit place is_place.
  rewrite Forall_forall in all_fit. apply all_fit, nth_In.
  rewrite Zlength_correct in has_nine. lia.
Qed.

(* The carries stay at 2 or below when every limb is below 2^59. *)
Lemma ripple_carry_into_fits : forall numbers,
  (forall place, (place < 9)%nat -> 0 <= nth place numbers 0 < 2 ^ 59) ->
  forall place, (place <= 9)%nat -> 0 <= ripple_carry_into numbers place <= 2.
Proof.
  intros numbers numbers_fit place. induction place as [|below IH]; intros is_place; [simpl; lia|].
  simpl ripple_carry_into. specialize (IH ltac:(lia)). specialize (numbers_fit below ltac:(lia)).
  split; [apply Z.div_pos; unfold limb_bits; lia|].
  apply Z.lt_succ_r, Z.div_lt_upper_bound; unfold limb_bits; lia.
Qed.

(* The limbs while the loop runs: those below `place` are carried, the others not yet. *)
Definition ripple_partial (numbers : list Z) (place : Z) : list Z :=
  map (fun limb_place => if limb_place <? place
                         then (Znth limb_place numbers + ripple_carry_into numbers (Z.to_nat limb_place))
                                mod 2 ^ limb_bits
                         else Znth limb_place numbers) [0; 1; 2; 3; 4; 5; 6; 7; 8].

Lemma ripple_partial_start : forall numbers, Zlength numbers = 9 -> ripple_partial numbers 0 = numbers.
Proof.
  intros numbers has_nine. rewrite Zlength_correct in has_nine.
  destruct (nine_numbers numbers has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->). reflexivity.
Qed.

Lemma Zlength_ripple_partial : forall numbers place, Zlength (ripple_partial numbers place) = 9.
Proof. reflexivity. Qed.

Lemma Znth_ripple_partial_unread : forall numbers place, 0 <= place < 9 ->
  Znth place (ripple_partial numbers place) = Znth place numbers.
Proof.
  intros numbers place is_place. unfold ripple_partial.
  rewrite Znth_map by (rewrite Zlength_correct; cbn; lia).
  replace (Znth place [0; 1; 2; 3; 4; 5; 6; 7; 8]) with place.
  - now rewrite Z.ltb_irrefl.
  - assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
            place = 7 \/ place = 8) as cases by lia.
    destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma ripple_partial_step : forall numbers place, 0 <= place < 9 ->
  upd_Znth place (words (ripple_partial numbers place))
    (Vlong (Int64.repr ((Znth place numbers + ripple_carry_into numbers (Z.to_nat place)) mod 2 ^ limb_bits)))
  = words (ripple_partial numbers (place + 1)).
Proof.
  intros numbers place is_place.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
          place = 7 \/ place = 8) as cases by lia.
  destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma ripple_carry_into_step : forall numbers place, 0 <= place ->
  ripple_carry_into numbers (Z.to_nat (place + 1))
  = (Znth place numbers + ripple_carry_into numbers (Z.to_nat place)) / 2 ^ limb_bits.
Proof.
  intros numbers place is_place. rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. simpl ripple_carry_into.
  unfold Znth. destruct (Z_lt_dec place 0); [lia|]. reflexivity.
Qed.

Lemma ripple_partial_end : forall numbers,
  Zlength numbers = 9 ->
  upd_Znth 0 (upd_Znth 8 (words (ripple_partial numbers 8)) (Vlong (Int64.repr (ripple_top numbers mod 2 ^ top_limb_bits))))
    (Vlong (Int64.repr ((Znth 0 numbers + 0) mod 2 ^ limb_bits + ripple_top numbers / 2 ^ top_limb_bits)))
  = words (rippled_limbs numbers).
Proof.
  intros numbers has_nine. rewrite Zlength_correct in has_nine.
  destruct (nine_numbers numbers has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->).
  unfold ripple_partial, rippled_limbs. cbn -[Z.pow Z.div Z.modulo ripple_top ripple_carry_into].
  rewrite Z.add_0_r. reflexivity.
Qed.

(* The words of the code: a sum, its low 58 bits, and its carry. *)
Lemma shift_right_word : forall value bits, 0 <= value < 2 ^ 64 -> 0 <= bits < 64 ->
  Int64.shru (Int64.repr value) (Int64.repr bits) = Int64.repr (value / 2 ^ bits).
Proof.
  intros value bits value_fits bits_fit.
  rewrite Int64.shru_div_two_p, !Int64.unsigned_repr, two_p_correct; try reflexivity;
    unfold Int64.max_unsigned, Int64.modulus; simpl; lia.
Qed.
Lemma rippled_value : forall numbers, Zlength numbers = 9 ->
  limbs_value numbers
  = limbs_value (rippled_limbs numbers) + ripple_top numbers / 2 ^ top_limb_bits * field_prime.
Proof.
  intros numbers has_nine. rewrite Zlength_correct in has_nine.
  destruct (nine_numbers numbers has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->).
  unfold rippled_limbs. cbn [map rippled_limb]. unfold ripple_top. cbn [nth ripple_carry_into limbs_value].
  rewrite !Z.add_0_r.
  assert (radix_positive : 0 < 2 ^ limb_bits) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  assert (top_radix_positive : 0 < 2 ^ top_limb_bits) by (apply Z.pow_pos_nonneg; unfold top_limb_bits; lia).
  set (radix := 2 ^ limb_bits) in *. set (top_radix := 2 ^ top_limb_bits) in *.
  set (c1 := n0 / radix). pose proof (Z.div_mod n0 radix ltac:(lia)) as e0. fold c1 in e0.
  set (r0 := n0 mod radix) in *.
  set (c2 := (n1 + c1) / radix). pose proof (Z.div_mod (n1 + c1) radix ltac:(lia)) as e1. fold c2 in e1.
  set (r1 := (n1 + c1) mod radix) in *.
  set (c3 := (n2 + c2) / radix). pose proof (Z.div_mod (n2 + c2) radix ltac:(lia)) as e2. fold c3 in e2.
  set (r2 := (n2 + c2) mod radix) in *.
  set (c4 := (n3 + c3) / radix). pose proof (Z.div_mod (n3 + c3) radix ltac:(lia)) as e3. fold c4 in e3.
  set (r3 := (n3 + c3) mod radix) in *.
  set (c5 := (n4 + c4) / radix). pose proof (Z.div_mod (n4 + c4) radix ltac:(lia)) as e4. fold c5 in e4.
  set (r4 := (n4 + c4) mod radix) in *.
  set (c6 := (n5 + c5) / radix). pose proof (Z.div_mod (n5 + c5) radix ltac:(lia)) as e5. fold c6 in e5.
  set (r5 := (n5 + c5) mod radix) in *.
  set (c7 := (n6 + c6) / radix). pose proof (Z.div_mod (n6 + c6) radix ltac:(lia)) as e6. fold c7 in e6.
  set (r6 := (n6 + c6) mod radix) in *.
  set (c8 := (n7 + c7) / radix). pose proof (Z.div_mod (n7 + c7) radix ltac:(lia)) as e7. fold c8 in e7.
  set (r7 := (n7 + c7) mod radix) in *.
  set (top := n8 + c8) in *.
  set (excess := top / top_radix). pose proof (Z.div_mod top top_radix ltac:(lia)) as e8. fold excess in e8.
  set (r8 := top mod top_radix) in *.
  assert (prime_is : field_prime = radix ^ 8 * top_radix - 1) by apply weight_of_bit_521.
  rewrite prime_is.
  assert (top_is : top = n8 + c8) by reflexivity.
  clearbody c1 c2 c3 c4 c5 c6 c7 c8 r0 r1 r2 r3 r4 r5 r6 r7 r8 excess top.
  assert (n0 = radix * c1 + r0) as -> by lia.
  assert (n1 = radix * c2 + r1 - c1) as -> by lia.
  assert (n2 = radix * c3 + r2 - c2) as -> by lia.
  assert (n3 = radix * c4 + r3 - c3) as -> by lia.
  assert (n4 = radix * c5 + r4 - c4) as -> by lia.
  assert (n5 = radix * c6 + r5 - c5) as -> by lia.
  assert (n6 = radix * c7 + r6 - c6) as -> by lia.
  assert (n7 = radix * c8 + r7 - c7) as -> by lia.
  assert (n8 = top_radix * excess + r8 - c8) as -> by lia.
  ring.
Qed.
Lemma rippled_limbs_shape : forall numbers, Zlength numbers = 9 ->
  exists r1 r2 r3 r4 r5 r6 r7 r8,
    rippled_limbs numbers
      = [nth 0 numbers 0 mod 2 ^ limb_bits + ripple_top numbers / 2 ^ top_limb_bits; r1; r2; r3; r4; r5; r6; r7; r8] /\
    0 <= r1 < 2 ^ limb_bits /\ 0 <= r2 < 2 ^ limb_bits /\ 0 <= r3 < 2 ^ limb_bits /\
    0 <= r4 < 2 ^ limb_bits /\ 0 <= r5 < 2 ^ limb_bits /\ 0 <= r6 < 2 ^ limb_bits /\
    0 <= r7 < 2 ^ limb_bits /\ 0 <= r8 < 2 ^ top_limb_bits.
Proof.
  intros numbers has_nine.
  assert (radix_positive : 0 < 2 ^ limb_bits) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  assert (top_radix_positive : 0 < 2 ^ top_limb_bits) by (apply Z.pow_pos_nonneg; unfold top_limb_bits; lia).
  eexists _, _, _, _, _, _, _, _. split; [reflexivity|].
  repeat split; apply Z.mod_pos_bound; assumption.
Qed.

(* A tight element: the top limb with its carry is below 2^58 + 2. *)
Lemma ripple_top_of_tight : forall limbs, is_tight limbs -> 0 <= ripple_top limbs <= 2 ^ 58 + 1.
Proof.
  intros limbs is_tight_element.
  destruct (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  assert (fit_59 : forall place, (place < 9)%nat -> 0 <= nth place limbs 0 < 2 ^ 59).
  { intros place is_place. specialize (limbs_fit (Z.of_nat place) ltac:(lia)).
    unfold Znth in limbs_fit. destruct (Z_lt_dec (Z.of_nat place) 0); [lia|]. now rewrite Nat2Z.id in limbs_fit. }
  pose proof (ripple_carry_into_fits limbs fit_59 8 ltac:(lia)) as carry_fits.
  destruct is_tight_element as [_ top_fits]. specialize (top_fits 8 ltac:(unfold limb_count; lia)).
  unfold tight_bound in top_fits. simpl in top_fits.
  unfold ripple_top. lia.
Qed.

Lemma limbs_value_nonneg : forall limbs, Forall (fun limb => 0 <= limb) limbs -> 0 <= limbs_value limbs.
Proof.
  intros limbs all_nonneg. induction all_nonneg as [|limb higher_limbs is_nonneg _ IH]; simpl; [lia|].
  assert (0 < 2 ^ limb_bits) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia). nia.
Qed.

Lemma radix_number : 2 ^ limb_bits = 288230376151711744.
Proof. reflexivity. Qed.

Lemma top_radix_number : 2 ^ top_limb_bits = 144115188075855872.
Proof. reflexivity. Qed.

Lemma prime_number : field_prime =
  6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151.
Proof. reflexivity. Qed.

(* Two carries leave limbs of 58 bits, and 57 at the top: the number is below 2^521. *)
Theorem twice_rippled_fit : forall limbs, is_tight limbs ->
  let twice := rippled_limbs (rippled_limbs limbs) in
  Zlength twice = 9 /\ Forall (fun limb => 0 <= limb < 2 ^ limb_bits) twice /\ Znth 8 twice < 2 ^ top_limb_bits.
Proof.
  intros limbs is_tight_element twice.
  pose proof (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  pose proof (ripple_top_of_tight limbs is_tight_element) as top_fits.
  destruct (rippled_limbs_shape limbs has_nine)
    as (m1 & m2 & m3 & m4 & m5 & m6 & m7 & m8 & once_is & m1_fits & m2_fits & m3_fits & m4_fits & m5_fits &
        m6_fits & m7_fits & m8_fits).
  set (m0 := nth 0 limbs 0 mod 2 ^ limb_bits + ripple_top limbs / 2 ^ top_limb_bits) in once_is.
  assert (m0_fits : 0 <= m0 <= 2 ^ limb_bits + 1).
  { assert (0 <= nth 0 limbs 0 mod 2 ^ limb_bits < 2 ^ limb_bits)
      by (apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; unfold limb_bits; lia).
    assert (0 <= ripple_top limbs / 2 ^ top_limb_bits <= 2).
    { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; unfold top_limb_bits; lia]|].
      apply Z.lt_succ_r, Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; unfold top_limb_bits; lia|].
      unfold top_limb_bits. lia. }
    unfold m0. lia. }
  clearbody m0.
  assert (once_nine : Zlength (rippled_limbs limbs) = 9) by now rewrite once_is.
  destruct (rippled_limbs_shape (rippled_limbs limbs) once_nine)
    as (k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & twice_is & k1_fits & k2_fits & k3_fits & k4_fits & k5_fits &
        k6_fits & k7_fits & k8_fits).
  fold twice in twice_is.
  pose proof (rippled_value (rippled_limbs limbs) once_nine) as twice_value. fold twice in twice_value.
  set (excess := ripple_top (rippled_limbs limbs) / 2 ^ top_limb_bits) in *.
  assert (excess_natural : 0 <= excess).
  { apply Z.div_pos; [|apply Z.pow_pos_nonneg; unfold top_limb_bits; lia].
    unfold ripple_top. rewrite once_is. simpl nth.
    assert (fit_59 : forall place, (place < 9)%nat -> 0 <= nth place (rippled_limbs limbs) 0 < 2 ^ 59).
    { rewrite once_is. unfold limb_bits, top_limb_bits in *.
      intros [|[|[|[|[|[|[|[|[|place]]]]]]]]] is_place; simpl; lia. }
    pose proof (ripple_carry_into_fits _ fit_59 8 ltac:(lia)). rewrite once_is in H. lia. }
  rewrite once_is in twice_value, twice_is. cbn [nth] in twice_is.
  set (k0 := m0 mod 2 ^ limb_bits + excess) in twice_is.
  assert (k0_fits : 0 <= k0 < 2 ^ limb_bits).
  { assert (0 <= m0 mod 2 ^ limb_bits < 2 ^ limb_bits)
      by (apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; unfold limb_bits; lia).
    rewrite twice_is in twice_value. cbn [limbs_value] in twice_value.
    rewrite radix_number, top_radix_number, prime_number in *.
    assert (k0_nonneg : 0 <= k0) by (unfold k0; rewrite radix_number; lia).
    destruct (Z.eq_dec excess 0) as [no_excess | some_excess].
    - unfold k0. rewrite radix_number. lia.
    - clearbody k0. lia. }
  rewrite twice_is. split; [reflexivity|]. split.
  - repeat constructor; unfold top_limb_bits, limb_bits in *; lia.
  - exact (proj2 k8_fits).
Qed.
Theorem twice_rippled_congruent : forall limbs, Zlength limbs = 9 ->
  is_congruent field_prime (limbs_value (rippled_limbs (rippled_limbs limbs))) (limbs_value limbs).
Proof.
  intros limbs has_nine.
  assert (once_nine : Zlength (rippled_limbs limbs) = 9) by reflexivity.
  pose proof (rippled_value limbs has_nine) as once_value.
  pose proof (rippled_value (rippled_limbs limbs) once_nine) as twice_value.
  unfold is_congruent. rewrite once_value, twice_value.
  rewrite <- Z.add_assoc, Z.mul_comm, <- (Z.mul_comm field_prime), <- Z.mul_add_distr_l.
  rewrite Z.mul_comm, Z.mod_add by discriminate. reflexivity.
Qed.

(* ---- Adding one, to recognise p ---- *)

Fixpoint one_carry_into (numbers : list Z) (place : nat) : Z :=
  match place with
  | O => 1
  | S below => (nth below numbers 0 + one_carry_into numbers below) / 2 ^ limb_bits
  end.

Definition plus_one_top (numbers : list Z) : Z := nth 8 numbers 0 + one_carry_into numbers 8.

Definition plus_one_limb (numbers : list Z) (place : Z) : Z :=
  if place =? 8 then plus_one_top numbers mod 2 ^ top_limb_bits
  else (nth (Z.to_nat place) numbers 0 + one_carry_into numbers (Z.to_nat place)) mod 2 ^ limb_bits.

Definition plus_one_limbs (numbers : list Z) : list Z :=
  map (plus_one_limb numbers) [0; 1; 2; 3; 4; 5; 6; 7; 8].

Lemma plus_one_value : forall numbers, Zlength numbers = 9 ->
  limbs_value numbers + 1
  = limbs_value (plus_one_limbs numbers) + plus_one_top numbers / 2 ^ top_limb_bits * (field_prime + 1).
Proof.
  intros numbers has_nine. rewrite Zlength_correct in has_nine.
  destruct (nine_numbers numbers has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->).
  unfold plus_one_limbs, plus_one_limb. cbn [map Z.eqb Pos.eqb]. unfold plus_one_top.
  cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add nth one_carry_into limbs_value].
  assert (radix_positive : 0 < 2 ^ limb_bits) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  assert (top_radix_positive : 0 < 2 ^ top_limb_bits) by (apply Z.pow_pos_nonneg; unfold top_limb_bits; lia).
  set (radix := 2 ^ limb_bits) in *. set (top_radix := 2 ^ top_limb_bits) in *.
  set (c1 := (n0 + 1) / radix). pose proof (Z.div_mod (n0 + 1) radix ltac:(lia)) as e0. fold c1 in e0.
  set (r0 := (n0 + 1) mod radix) in *.
  set (c2 := (n1 + c1) / radix). pose proof (Z.div_mod (n1 + c1) radix ltac:(lia)) as e1. fold c2 in e1.
  set (r1 := (n1 + c1) mod radix) in *.
  set (c3 := (n2 + c2) / radix). pose proof (Z.div_mod (n2 + c2) radix ltac:(lia)) as e2. fold c3 in e2.
  set (r2 := (n2 + c2) mod radix) in *.
  set (c4 := (n3 + c3) / radix). pose proof (Z.div_mod (n3 + c3) radix ltac:(lia)) as e3. fold c4 in e3.
  set (r3 := (n3 + c3) mod radix) in *.
  set (c5 := (n4 + c4) / radix). pose proof (Z.div_mod (n4 + c4) radix ltac:(lia)) as e4. fold c5 in e4.
  set (r4 := (n4 + c4) mod radix) in *.
  set (c6 := (n5 + c5) / radix). pose proof (Z.div_mod (n5 + c5) radix ltac:(lia)) as e5. fold c6 in e5.
  set (r5 := (n5 + c5) mod radix) in *.
  set (c7 := (n6 + c6) / radix). pose proof (Z.div_mod (n6 + c6) radix ltac:(lia)) as e6. fold c7 in e6.
  set (r6 := (n6 + c6) mod radix) in *.
  set (c8 := (n7 + c7) / radix). pose proof (Z.div_mod (n7 + c7) radix ltac:(lia)) as e7. fold c8 in e7.
  set (r7 := (n7 + c7) mod radix) in *.
  set (top := n8 + c8) in *.
  set (excess := top / top_radix). pose proof (Z.div_mod top top_radix ltac:(lia)) as e8. fold excess in e8.
  set (r8 := top mod top_radix) in *.
  assert (prime_is : field_prime = radix ^ 8 * top_radix - 1) by apply weight_of_bit_521.
  rewrite prime_is.
  assert (top_is : top = n8 + c8) by reflexivity.
  clearbody c1 c2 c3 c4 c5 c6 c7 c8 r0 r1 r2 r3 r4 r5 r6 r7 r8 excess top.
  assert (n0 = radix * c1 + r0 - 1) as -> by lia.
  assert (n1 = radix * c2 + r1 - c1) as -> by lia.
  assert (n2 = radix * c3 + r2 - c2) as -> by lia.
  assert (n3 = radix * c4 + r3 - c3) as -> by lia.
  assert (n4 = radix * c5 + r4 - c4) as -> by lia.
  assert (n5 = radix * c6 + r5 - c5) as -> by lia.
  assert (n6 = radix * c7 + r6 - c6) as -> by lia.
  assert (n7 = radix * c8 + r7 - c7) as -> by lia.
  assert (n8 = top_radix * excess + r8 - c8) as -> by lia.
  ring.
Qed.
Lemma plus_one_limbs_shape : forall numbers,
  exists p0 p1 p2 p3 p4 p5 p6 p7 p8,
    plus_one_limbs numbers = [p0; p1; p2; p3; p4; p5; p6; p7; p8] /\
    0 <= p0 < 2 ^ limb_bits /\ 0 <= p1 < 2 ^ limb_bits /\ 0 <= p2 < 2 ^ limb_bits /\
    0 <= p3 < 2 ^ limb_bits /\ 0 <= p4 < 2 ^ limb_bits /\ 0 <= p5 < 2 ^ limb_bits /\
    0 <= p6 < 2 ^ limb_bits /\ 0 <= p7 < 2 ^ limb_bits /\ 0 <= p8 < 2 ^ top_limb_bits.
Proof.
  intros numbers.
  assert (radix_positive : 0 < 2 ^ limb_bits) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  assert (top_radix_positive : 0 < 2 ^ top_limb_bits) by (apply Z.pow_pos_nonneg; unfold top_limb_bits; lia).
  eexists _, _, _, _, _, _, _, _, _. split; [reflexivity|].
  unfold plus_one_limb. cbn [Z.eqb Pos.eqb].
  repeat split; apply Z.mod_pos_bound; assumption.
Qed.

Lemma one_carry_into_nonneg : forall numbers,
  (forall place, (place < 9)%nat -> 0 <= nth place numbers 0) ->
  forall place, (place <= 9)%nat -> 0 <= one_carry_into numbers place.
Proof.
  intros numbers numbers_nonneg place. induction place as [|below IH]; intros is_place; [simpl; lia|].
  cbn [one_carry_into]. specialize (IH ltac:(lia)). specialize (numbers_nonneg below ltac:(lia)).
  apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; unfold limb_bits; lia].
Qed.

(* Nine limbs of 58 bits, 57 at the top: adding one goes past bit 520 exactly for p, and leaves zero. *)
Theorem plus_one_recognises_prime : forall numbers,
  Zlength numbers = 9 -> Forall (fun limb => 0 <= limb < 2 ^ limb_bits) numbers ->
  Znth 8 numbers < 2 ^ top_limb_bits ->
  plus_one_top numbers / 2 ^ top_limb_bits = (if limbs_value numbers =? field_prime then 1 else 0) /\
  (limbs_value numbers = field_prime -> plus_one_limbs numbers = zero_limbs).
Proof.
  intros numbers has_nine limbs_fit top_fits.
  pose proof (plus_one_value numbers has_nine) as value_is.
  assert (excess_nonneg : 0 <= plus_one_top numbers / 2 ^ top_limb_bits).
  { apply Z.div_pos; [|apply Z.pow_pos_nonneg; unfold top_limb_bits; lia].
    unfold plus_one_top.
    pose proof (nine_numbers_fit numbers _ has_nine limbs_fit) as fit.
    pose proof (one_carry_into_nonneg numbers ltac:(intros; apply fit; lia) 8 ltac:(lia)).
    specialize (fit 8%nat ltac:(lia)). lia. }
  destruct (plus_one_limbs_shape numbers)
    as (p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & plus_is & p0_fits & p1_fits & p2_fits & p3_fits & p4_fits &
        p5_fits & p6_fits & p7_fits & p8_fits).
  rewrite plus_is in value_is |- *.
  set (excess := plus_one_top numbers / 2 ^ top_limb_bits) in *. clearbody excess.
  rewrite Zlength_correct in has_nine.
  destruct (nine_numbers numbers has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->).
  repeat match goal with fit : Forall _ (_ :: _) |- _ => inversion_clear fit end.
  change (Znth 8 _) with n8 in top_fits.
  cbn [limbs_value] in value_is |- *.
  rewrite radix_number, top_radix_number, prime_number in *.
  destruct (Z.eqb_spec (n0 + 288230376151711744 * (n1 + 288230376151711744 * (n2 + 288230376151711744 *
    (n3 + 288230376151711744 * (n4 + 288230376151711744 * (n5 + 288230376151711744 * (n6 +
    288230376151711744 * (n7 + 288230376151711744 * (n8 + 288230376151711744 * 0)))))))))
    6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
    as [is_prime | is_not_prime].
  - assert (excess = 1) as -> by lia. split; [reflexivity|]. intros _.
    unfold zero_limbs. change (Zrepeat 0 9) with [0; 0; 0; 0; 0; 0; 0; 0; 0].
    repeat (apply (f_equal2 (@cons Z)); [lia|]). reflexivity.
  - split; [lia|]. intros is_prime. contradiction.
Qed.
(* What the canonical form computes: two carries, then p becomes zero. *)
Definition canonical_of (limbs : list Z) : list Z :=
  let twice := rippled_limbs (rippled_limbs limbs) in
  if limbs_value twice =? field_prime then zero_limbs else twice.

Lemma reduced_value_at_most_prime : forall limbs,
  Zlength limbs = 9 -> Forall (fun limb => 0 <= limb < 2 ^ limb_bits) limbs -> Znth 8 limbs < 2 ^ top_limb_bits ->
  0 <= limbs_value limbs <= field_prime.
Proof.
  intros limbs has_nine limbs_fit top_fits. rewrite Zlength_correct in has_nine.
  destruct (nine_numbers limbs has_nine) as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & ->).
  repeat match goal with fit : Forall _ (_ :: _) |- _ => inversion_clear fit end.
  change (Znth 8 _) with n8 in top_fits. cbn [limbs_value].
  rewrite radix_number, top_radix_number, prime_number in *. lia.
Qed.

Theorem canonical_of_is_canonical : forall limbs, is_tight limbs -> is_canonical_form limbs (canonical_of limbs).
Proof.
  intros limbs is_tight_element.
  pose proof (twice_rippled_fit limbs is_tight_element) as (twice_nine & twice_fit & twice_top).
  pose proof (twice_rippled_congruent limbs (proj1 (tight_limbs_fit limbs is_tight_element))) as congruent.
  pose proof (reduced_value_at_most_prime _ twice_nine twice_fit twice_top) as value_fits.
  unfold canonical_of. cbv zeta.
  destruct (Z.eqb_spec (limbs_value (rippled_limbs (rippled_limbs limbs))) field_prime) as [is_prime | is_not_prime].
  - split.
    + split; [reflexivity|]. split; [repeat constructor; unfold limb_bits; lia | reflexivity].
    + unfold is_congruent in *. rewrite <- congruent, is_prime, Z.mod_same by discriminate. reflexivity.
  - split; [|assumption]. split; [rewrite <- Zlength_correct; assumption|]. split; [assumption | lia].
Qed.
(* The constants of the code, as numbers. *)
Ltac fold_constants :=
  repeat match goal with
  | |- context [Int.unsigned (Int.repr ?number)] => change (Int.unsigned (Int.repr number)) with number
  | |- context [Int.signed (Int.repr ?number)] => change (Int.signed (Int.repr number)) with number
  end.

Lemma Znth_ripple_partial_read : forall numbers place limb_place, 0 <= limb_place < place -> limb_place < 9 ->
  Znth limb_place (ripple_partial numbers place)
  = (Znth limb_place numbers + ripple_carry_into numbers (Z.to_nat limb_place)) mod 2 ^ limb_bits.
Proof.
  intros numbers place limb_place is_read is_place. unfold ripple_partial.
  rewrite Znth_map by (rewrite Zlength_correct; cbn; lia).
  replace (Znth limb_place [0; 1; 2; 3; 4; 5; 6; 7; 8]) with limb_place.
  - destruct (Z.ltb_spec limb_place place); [reflexivity | lia].
  - assert (limb_place = 0 \/ limb_place = 1 \/ limb_place = 2 \/ limb_place = 3 \/ limb_place = 4 \/
            limb_place = 5 \/ limb_place = 6 \/ limb_place = 7 \/ limb_place = 8) as cases by lia.
    destruct cases as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma ripple_carry_into_zero : forall numbers, ripple_carry_into numbers 0 = 0.
Proof. reflexivity. Qed.

Lemma top_place : Z.to_nat 8 = 8%nat.
Proof. reflexivity. Qed.

Local Opaque ripple_partial rippled_limbs ripple_carry_into.

Lemma body_ripple_carry : semax_body Vprog Gprog f_p521_field_ripple_carry ripple_carry_spec.
Proof.
  start_function.
  rename H into has_nine. rename H0 into numbers_fit.
  pose proof (nine_numbers_fit numbers _ has_nine numbers_fit) as fit_59.
  pose proof (ripple_carry_into_fits numbers fit_59) as carries_fit.
  assert (Znth_fits : forall place, 0 <= place < 9 -> 0 <= Znth place numbers < 2 ^ 59).
  { intros place is_place. unfold Znth. destruct (Z_lt_dec place 0); [lia|]. apply fit_59. lia. }
  forward.
  forward_for_simple_bound 8 (EX place : Z,
    PROP ()
    LOCAL (temp _carry (Vlong (Int64.repr (ripple_carry_into numbers (Z.to_nat place)))); temp _limbs limbs)
    SEP (data_at sh (tarray tulong 9) (words (ripple_partial numbers place)) limbs))%assert.
  - entailer!. rewrite ripple_partial_start by assumption. apply derives_refl.
  - forward.
    { rewrite Znth_words by (rewrite Zlength_ripple_partial; lia). entailer!. }
    rewrite Znth_words by (rewrite Zlength_ripple_partial; lia).
    rewrite Znth_ripple_partial_unread by lia.
    specialize (carries_fit (Z.to_nat i) ltac:(lia)). specialize (Znth_fits i ltac:(lia)).
    forward. forward. forward.
    fold_constants. rewrite add64_repr, low_mask, low_bits by (unfold limb_bits; lia).
    rewrite shift_right_word by lia.
    entailer!.
    + rewrite ripple_carry_into_step by lia. reflexivity.
    + rewrite ripple_partial_step by lia. apply derives_refl.
  - specialize (carries_fit 8%nat ltac:(lia)). pose proof (Znth_fits 8 ltac:(lia)) as top_fits.
    forward.
    change (9 - 1) with 8 in *. rewrite Znth_words by (rewrite Zlength_ripple_partial; lia).
    rewrite Znth_ripple_partial_unread by lia.
    forward. forward.
    fold_constants. change (9 - 1) with 8 in *. rewrite top_place in *.
    rewrite add64_repr, top_mask, low_bits by (unfold top_limb_bits; lia).
    assert (top_is : Znth 8 numbers + ripple_carry_into numbers 8 = ripple_top numbers) by reflexivity.
    rewrite top_is.
    assert (top_fits_word : 0 <= ripple_top numbers < 2 ^ 64) by (rewrite <- top_is; lia).
    forward.
    rewrite upd_Znth_diff by (unfold words; rewrite ?Zlength_map, ?Zlength_ripple_partial; lia).
    rewrite Znth_words by (rewrite Zlength_ripple_partial; lia).
    rewrite Znth_ripple_partial_read by lia.
    forward.
    fold_constants. rewrite shift_right_word by (try assumption; lia).
    rewrite add64_repr.
    entailer!.
Qed.
Lemma one_carry_into_fits : forall numbers,
  (forall place, (place < 9)%nat -> 0 <= nth place numbers 0 < 2 ^ limb_bits) ->
  forall place, (place <= 9)%nat -> 0 <= one_carry_into numbers place <= 1.
Proof.
  intros numbers numbers_fit place. induction place as [|below IH]; intros is_place; [simpl; lia|].
  cbn [one_carry_into]. specialize (IH ltac:(lia)). specialize (numbers_fit below ltac:(lia)).
  split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; unfold limb_bits; lia]|].
  apply Z.lt_succ_r, Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; unfold limb_bits; lia|]. lia.
Qed.

Lemma one_carry_into_step : forall numbers place, 0 <= place ->
  one_carry_into numbers (Z.to_nat (place + 1))
  = (Znth place numbers + one_carry_into numbers (Z.to_nat place)) / 2 ^ limb_bits.
Proof.
  intros numbers place is_place. rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. cbn [one_carry_into].
  unfold Znth. destruct (Z_lt_dec place 0); [lia|]. reflexivity.
Qed.

Lemma Znth_plus_one_limbs : forall numbers place, 0 <= place < 8 ->
  Znth place (plus_one_limbs numbers)
  = (Znth place numbers + one_carry_into numbers (Z.to_nat place)) mod 2 ^ limb_bits.
Proof.
  intros numbers place is_place.
  assert (place = 0 \/ place = 1 \/ place = 2 \/ place = 3 \/ place = 4 \/ place = 5 \/ place = 6 \/
          place = 7) as cases by lia.
  destruct cases as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

Lemma Zlength_plus_one_limbs : forall numbers, Zlength (plus_one_limbs numbers) = 9.
Proof. reflexivity. Qed.

Lemma plus_one_limbs_fit : forall numbers, Forall fits_word (plus_one_limbs numbers).
Proof.
  intros numbers.
  destruct (plus_one_limbs_shape numbers)
    as (p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & -> & p0_fits & p1_fits & p2_fits & p3_fits & p4_fits &
        p5_fits & p6_fits & p7_fits & p8_fits).
  unfold fits_word, limb_bits, top_limb_bits in *. repeat constructor; lia.
Qed.

(* A read of a word, and the check that it is one. *)
Ltac read_word := forward; try (entailer!; rewrite ?Znth_words by (try rewrite ?Zlength_map; lia); exact I).

Local Opaque plus_one_limbs one_carry_into.

Lemma body_turn_prime_into_zero :
  semax_body Vprog Gprog f_p521_field_turn_prime_into_zero turn_prime_into_zero_spec.
Proof.
  start_function.
  rename H into has_nine. rename H0 into numbers_fit. rename H1 into top_fits.
  pose proof (nine_numbers_fit numbers _ has_nine numbers_fit) as fit_58.
  pose proof (one_carry_into_fits numbers fit_58) as carries_fit.
  assert (Znth_fits : forall place, 0 <= place < 9 -> 0 <= Znth place numbers < 2 ^ limb_bits).
  { intros place is_place. unfold Znth. destruct (Z_lt_dec place 0); [lia|]. apply fit_58. lia. }
  pose proof (plus_one_recognises_prime numbers has_nine numbers_fit top_fits) as [top_bit prime_zero].
  forward.
  forward_for_simple_bound 8 (EX place : Z,
    PROP ()
    LOCAL (temp _carry (Vlong (Int64.repr (one_carry_into numbers (Z.to_nat place)))); temp _limbs limbs;
           lvar _plus_one (tarray tulong 9) v_plus_one)
    SEP (data_at Tsh (tarray tulong 9) (first_words (plus_one_limbs numbers) place) v_plus_one;
         data_at sh (tarray tulong 9) (words numbers) limbs))%assert.
  - entailer!.
  - read_word.
    rewrite Znth_words by lia.
    specialize (carries_fit (Z.to_nat i) ltac:(lia)). specialize (Znth_fits i ltac:(lia)).
    forward. forward. forward.
    fold_constants. rewrite add64_repr, low_mask, low_bits by (unfold limb_bits; lia).
    rewrite shift_right_word by (unfold limb_bits in *; lia).
    entailer!.
    + rewrite one_carry_into_step by lia. reflexivity.
    + rewrite <- first_words_step by (rewrite ?Zlength_plus_one_limbs; lia).
      rewrite Znth_plus_one_limbs by lia. apply derives_refl.
  - specialize (carries_fit 8%nat ltac:(lia)). pose proof (Znth_fits 8 ltac:(lia)) as eighth_fits.
    read_word.
    change (9 - 1) with 8 in *. rewrite Znth_words by lia.
    forward. forward.
    fold_constants. rewrite top_place in *.
    rewrite add64_repr, top_mask, low_bits by (unfold top_limb_bits; lia).
    assert (top_is : Znth 8 numbers + one_carry_into numbers 8 = plus_one_top numbers) by reflexivity.
    rewrite top_is.
    assert (top_fits_word : 0 <= plus_one_top numbers < 2 ^ 64) by (rewrite <- top_is; unfold limb_bits in *; lia).
    assert (shift_is : Int64.shru (Int64.repr (plus_one_top numbers)) (Int64.repr 57)
      = Int64.repr (if limbs_value numbers =? field_prime then 1 else 0)).
    { rewrite shift_right_word by (try assumption; lia). rewrite <- top_bit. reflexivity. }
    forward_call (if limbs_value numbers =? field_prime then 1 else 0).
    { entailer!. fold_constants. now rewrite shift_is. }
    { destruct (limbs_value numbers =? field_prime); [right | left]; reflexivity. }
    change (9 - 1) with 8 in *.
    change (Int64.repr (plus_one_top numbers mod 2 ^ top_limb_bits))
      with (Int64.repr (Znth 8 (plus_one_limbs numbers))).
    rewrite (first_words_step _ 8), first_words_all by (rewrite ?Zlength_plus_one_limbs; lia).
    forward_call (selected_is_no Tsh, limbs, v_plus_one, limbs, sh,
      (if limbs_value numbers =? field_prime then 1 else 0) =? 1, plus_one_limbs numbers, numbers, 9).
    { unfold words_before. cancel. }
    { repeat split; auto; try apply plus_one_limbs_fit.
      eapply Forall_impl; [|exact numbers_fit].
      intros limb limb_fits. unfold fits_word, limb_bits in *. lia. }
    unfold kept_words.
    entailer!.
    destruct (Z.eqb_spec (limbs_value numbers) field_prime) as [is_prime | is_not_prime].
    + rewrite prime_zero by assumption. apply derives_refl.
    + apply derives_refl.
Qed.
Local Transparent rippled_limbs.

Lemma once_rippled_fit : forall limbs, is_tight limbs ->
  Forall (fun limb => 0 <= limb < 2 ^ 59) (rippled_limbs limbs).
Proof.
  intros limbs is_tight_element.
  pose proof (tight_limbs_fit limbs is_tight_element) as [has_nine _].
  pose proof (ripple_top_of_tight limbs is_tight_element) as top_fits.
  destruct (rippled_limbs_shape limbs has_nine)
    as (m1 & m2 & m3 & m4 & m5 & m6 & m7 & m8 & -> & m1_fits & m2_fits & m3_fits & m4_fits & m5_fits &
        m6_fits & m7_fits & m8_fits).
  assert (0 <= nth 0 limbs 0 mod 2 ^ limb_bits < 2 ^ limb_bits)
    by (apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  assert (0 <= ripple_top limbs / 2 ^ top_limb_bits <= 2).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; unfold top_limb_bits; lia]|].
    apply Z.lt_succ_r, Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; unfold top_limb_bits; lia|].
    unfold top_limb_bits. lia. }
  unfold limb_bits, top_limb_bits in *. repeat constructor; lia.
Qed.

Lemma body_canonical_limbs : semax_body Vprog Gprog f_p521_field_canonical_limbs canonical_limbs_spec.
Proof.
  start_function.
  rename H into is_tight_element.
  pose proof (tight_limbs_fit limbs is_tight_element) as [has_nine limbs_fit].
  assert_PROP (field_compatible field_element_type [] element) as element_is_compatible by entailer!.
  rewrite (element_is_its_limbs element_share) by assumption.
  forward_call (operand_apart element_share, canonical, element, canonical_share, limbs, 9);
    cbn [value_before kept_value]; try cancel.
  forward_call (canonical, canonical_share, limbs).
  { apply Forall_Znth. intros place is_place. apply limbs_fit. lia. }
  forward_call (canonical, canonical_share, rippled_limbs limbs).
  { now apply once_rippled_fit. }
  pose proof (twice_rippled_fit limbs is_tight_element) as (twice_nine & twice_fit & twice_top).
  forward_call (canonical, canonical_share, rippled_limbs (rippled_limbs limbs)).
  Exists (canonical_of limbs).
  rewrite <- (element_is_its_limbs element_share) by assumption.
  entailer!. now apply canonical_of_is_canonical.
Qed.
