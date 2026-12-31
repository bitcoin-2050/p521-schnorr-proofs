(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The formulas that the C of the points is proved against, and those that Lean proves to be the additions of the
   curve: modulo p, the same functions. *)

From Stdlib Require Import List ZArith Lia Bool.
From P521SchnorrC Require Import Specification PointFormulas.
Require Import ImportSpecification SameNumbers.
Import ListNotations.
Local Open Scope Z_scope.

(* The number of Lean, as an integer of Rocq. *)
Abbreviation integer value := (Z.of_nat (number value)).

(* A number of Lean and an integer that are the same modulo p. *)
Definition stands (value : Lean.Nat) (integer_value : Z) : Prop :=
  is_congruent field_prime (integer value) integer_value.

(* ---- The operations as Lean writes them, through its classes ---- *)

Lemma integer_add : forall x y,
  integer (HAdd_hAdd_inst7 _ _ _ (instHAdd_inst1 Lean.Nat instAddNat) x y) = integer x + integer y.
Proof. intros. rewrite <- Nat2Z.inj_add. f_equal. exact (same_add x y). Qed.
Lemma integer_mul : forall x y,
  integer (HMul_hMul_inst7 _ _ _ (instHMul_inst1 Lean.Nat instMulNat) x y) = integer x * integer y.
Proof. intros. rewrite <- Nat2Z.inj_mul. f_equal. exact (same_mul x y). Qed.
Lemma integer_div : forall x y,
  integer (HDiv_hDiv_inst7 _ _ _ (instHDiv_inst1 Lean.Nat Nat_instDiv) x y) = integer x / integer y.
Proof. intros. rewrite <- Nat2Z.inj_div. f_equal. exact (same_div x y). Qed.
Lemma integer_mod : forall x y, 0 < integer y ->
  integer (HMod_hMod_inst7 _ _ _ (instHMod_inst1 Lean.Nat Nat_instMod) x y) = integer x mod integer y.
Proof. intros x y some. rewrite <- Nat2Z.inj_mod. f_equal. apply (same_mod x y). lia. Qed.
Lemma integer_sub : forall x y, integer y <= integer x ->
  integer (HSub_hSub_inst7 _ _ _ (instHSub_inst1 Lean.Nat instSubNat) x y) = integer x - integer y.
Proof. intros x y enough. rewrite <- Nat2Z.inj_sub by lia. f_equal. exact (same_sub x y). Qed.
Lemma integer_pow : forall x y,
  integer (HPow_hPow_inst7 _ _ _ (instHPow_inst3 Lean.Nat Lean.Nat (instPowNat_inst1 Lean.Nat instNatPowNat)) x y)
  = integer x ^ integer y.
Proof. intros. rewrite <- Nat2Z.inj_pow. f_equal. exact (same_pow x y). Qed.

(* A literal of Lean, replaced by the integer it is. *)
Ltac numerals :=
  repeat match goal with
  | |- context [integer (OfNat_ofNat_inst1 Lean.Nat ?value (instOfNatNat ?value))] =>
      let literal := constr:(integer (OfNat_ofNat_inst1 Lean.Nat value (instOfNatNat value))) in
      let known := eval vm_compute in literal in change literal with known
  end.

Lemma integer_prime : integer P521Schnorr_Export_prime = field_prime.
Proof.
  unfold P521Schnorr_Export_prime. rewrite integer_sub; rewrite integer_pow; numerals; [reflexivity|].
  apply Z.leb_le. vm_compute. reflexivity.
Qed.

Local Opaque P521Schnorr_Export_prime.

Lemma prime_is_positive : 0 < field_prime.
Proof. reflexivity. Qed.

(* ---- What stands for a number, through the operations ---- *)

Lemma stands_itself : forall value, stands value (integer value).
Proof. reflexivity. Qed.

Lemma stands_add : forall x y a b, stands x a -> stands y b ->
  stands (HAdd_hAdd_inst7 _ _ _ (instHAdd_inst1 Lean.Nat instAddNat) x y) (a + b).
Proof. unfold stands. intros. rewrite integer_add. now apply congruent_plus. Qed.

Lemma stands_mul : forall x y a b, stands x a -> stands y b ->
  stands (HMul_hMul_inst7 _ _ _ (instHMul_inst1 Lean.Nat instMulNat) x y) (a * b).
Proof. unfold stands. intros. rewrite integer_mul. now apply congruent_mult. Qed.

Lemma stands_pow : forall x exponent a power, stands x a -> integer exponent = power ->
  stands (HPow_hPow_inst7 _ _ _ (instHPow_inst3 Lean.Nat Lean.Nat (instPowNat_inst1 Lean.Nat instNatPowNat)) x exponent)
    (a ^ power).
Proof. unfold stands. intros. subst power. rewrite integer_pow. apply congruent_power; [lia | assumption]. Qed.

Lemma stands_difference : forall x y a b, stands x a -> stands y b -> stands (P521Schnorr_Export_difference x y)
    (a - b).
Proof.
  unfold stands. intros x y a b x_stands y_stands. unfold P521Schnorr_Export_difference.
  pose proof prime_is_positive as positive. pose proof (Z.mod_pos_bound (integer y) field_prime positive) as y_fits.
  rewrite integer_mod by (now rewrite integer_prime).
  rewrite integer_add, integer_sub, integer_mod, integer_prime
    by (rewrite ?integer_mod; rewrite ?integer_prime; lia).
  unfold is_congruent. rewrite Z.mod_mod by lia.
  replace (integer x + (field_prime - integer y mod field_prime)) with (integer x - integer y mod field_prime + 1 *
    field_prime) by ring.
  rewrite Z.mod_add by lia. apply congruent_minus; [exact x_stands|].
  unfold is_congruent. rewrite Z.mod_mod by lia. exact y_stands.
Qed.

(* A formula, operation by operation; its literals, its exponents and its variables. *)
Ltac formula_stands :=
  repeat first
    [ assumption
    | match goal with
      | |- stands (P521Schnorr_Export_difference _ _) _ => apply stands_difference
      | |- stands (HAdd_hAdd_inst7 _ _ _ _ _ _) _ => apply stands_add
      | |- stands (HMul_hMul_inst7 _ _ _ _ _ _) _ => apply stands_mul
      | |- stands (HPow_hPow_inst7 _ _ _ _ _ _) _ => apply stands_pow; [| numerals; reflexivity]
      | |- stands (OfNat_ofNat_inst1 _ _ _) _ => unfold stands; numerals; reflexivity
      end ].

(* ---- The formulas ---- *)

Lemma same_doubled_slope : forall x z a c, stands x a -> stands z c ->
  stands (P521Schnorr_Export_doubledSlope x z) (doubled_slope a c).
Proof. intros. unfold P521Schnorr_Export_doubledSlope, doubled_slope. formula_stands. Qed.

Lemma same_doubled_x : forall x y z a b c, stands x a -> stands y b -> stands z c ->
  stands (P521Schnorr_Export_doubledX x y z) (doubled_x a b c).
Proof.
  intros. unfold P521Schnorr_Export_doubledX, doubled_x. pose proof (same_doubled_slope x z a c ltac:(assumption)
    ltac:(assumption)).
  formula_stands.
Qed.

Lemma same_doubled_y : forall x y z a b c, stands x a -> stands y b -> stands z c ->
  stands (P521Schnorr_Export_doubledY x y z) (doubled_y a b c).
Proof.
  intros x y z a b c x_stands y_stands z_stands. unfold P521Schnorr_Export_doubledY, doubled_y.
  pose proof (same_doubled_slope x z a c x_stands z_stands).
  pose proof (same_doubled_x x y z a b c x_stands y_stands z_stands). formula_stands.
Qed.

Lemma same_doubled_z : forall y z b c, stands y b -> stands z c -> stands (P521Schnorr_Export_doubledZ y z)
    (doubled_z b c).
Proof. intros. unfold P521Schnorr_Export_doubledZ, doubled_z. formula_stands. Qed.

(* Three numbers of Lean and three integers, modulo p. *)
Definition three_stand (point : Prod_inst3 Lean.Nat (Prod_inst3 Lean.Nat Lean.Nat)) (numbers : jacobian_numbers) :
    Prop :=
  match point, numbers with
  | Prod_mk_inst3 _ _ x (Prod_mk_inst3 _ _ y z), (a, b, c) => stands x a /\ stands y b /\ stands z c
  end.

(* The double. *)
Theorem same_double : forall x y z a b c, stands x a -> stands y b -> stands z c ->
  three_stand (P521Schnorr_Export_doubled x y z) (doubled (a, b, c)).
Proof.
  intros. cbn [three_stand P521Schnorr_Export_doubled doubled].
  auto using same_doubled_x, same_doubled_y, same_doubled_z.
Qed.

Lemma same_common_x : forall x other_z a c, stands x a -> stands other_z c ->
  stands (P521Schnorr_Export_commonX x other_z) (common_x a c).
Proof. intros. unfold P521Schnorr_Export_commonX, common_x. formula_stands. Qed.

Lemma same_common_y : forall y other_z b c, stands y b -> stands other_z c ->
  stands (P521Schnorr_Export_commonY y other_z) (common_y b c).
Proof. intros. unfold P521Schnorr_Export_commonY, common_y. formula_stands. Qed.

Lemma same_finished : forall first_x first_y x_gap twice_y_gap four_gap_squared sum_z a b h r i c,
  stands first_x a -> stands first_y b -> stands x_gap h -> stands twice_y_gap r -> stands four_gap_squared i ->
  stands sum_z c ->
  three_stand (P521Schnorr_Export_finished first_x first_y x_gap twice_y_gap four_gap_squared sum_z)
    (finished_x a h r i, finished_y a b h r i, c).
Proof.
  intros. cbn [three_stand P521Schnorr_Export_finished].
  assert (x_stands : stands (P521Schnorr_Export_finishedX first_x x_gap twice_y_gap four_gap_squared)
    (finished_x a h r i))
    by (unfold P521Schnorr_Export_finishedX, finished_x; formula_stands).
  split; [exact x_stands | split; [|assumption]].
  unfold P521Schnorr_Export_finishedY, finished_y. formula_stands.
Qed.

(* The sum of two points that the short formulas can add. *)
Theorem same_unchecked_sum : forall x1 y1 z1 x2 y2 z2 a1 b1 c1 a2 b2 c2,
  stands x1 a1 -> stands y1 b1 -> stands z1 c1 -> stands x2 a2 -> stands y2 b2 -> stands z2 c2 ->
  three_stand (P521Schnorr_Export_uncheckedSum x1 y1 z1 x2 y2 z2) (unchecked_sum (a1, b1, c1) (a2, b2, c2)).
Proof.
  intros. unfold P521Schnorr_Export_uncheckedSum, unchecked_sum. cbv zeta.
  assert (gap_stands : stands (P521Schnorr_Export_sumXGap x1 z1 x2 z2) (common_x a2 c1 - common_x a1 c2))
    by (apply stands_difference; now apply same_common_x).
  apply same_finished; try exact gap_stands.
  - now apply same_common_x.
  - now apply same_common_y.
  - unfold P521Schnorr_Export_sumTwiceYGap. apply stands_mul; [unfold stands; numerals; reflexivity|].
    apply stands_difference; now apply same_common_y.
  - formula_stands.
  - unfold P521Schnorr_Export_sumZ. formula_stands.
Qed.

Theorem same_unchecked_sum_with_affine : forall x1 y1 z1 x2 y2 a1 b1 c1 a2 b2,
  stands x1 a1 -> stands y1 b1 -> stands z1 c1 -> stands x2 a2 -> stands y2 b2 ->
  three_stand (P521Schnorr_Export_uncheckedSumWithAffine x1 y1 z1 x2 y2)
    (unchecked_sum_with_affine (a1, b1, c1) (a2, b2)).
Proof.
  intros. unfold P521Schnorr_Export_uncheckedSumWithAffine, unchecked_sum_with_affine. cbv zeta.
  assert (gap_stands : stands (P521Schnorr_Export_affineXGap x1 z1 x2) (common_x a2 c1 - a1))
    by (apply stands_difference; [now apply same_common_x | assumption]).
  apply same_finished; try exact gap_stands; try assumption.
  - unfold P521Schnorr_Export_affineTwiceYGap. apply stands_mul; [unfold stands; numerals; reflexivity|].
    apply stands_difference; [now apply same_common_y | assumption].
  - formula_stands.
  - unfold P521Schnorr_Export_affineSumZ. formula_stands.
Qed.

(* ---- The questions ---- *)

Lemma same_question : forall x y, truth (Nat_beq x y) = (integer x =? integer y).
Proof. intros. rewrite same_beq. destruct (Nat.eqb_spec (number x) (number y)); symmetry;
  [apply Z.eqb_eq | apply Z.eqb_neq]; lia. Qed.

Lemma integer_modulo_prime : forall value a, stands value a ->
  integer (HMod_hMod_inst7 _ _ _ (instHMod_inst1 Lean.Nat Nat_instMod) value P521Schnorr_Export_prime) = a mod
    field_prime.
Proof. intros value a value_stands. rewrite integer_mod by (now rewrite integer_prime). rewrite integer_prime. exact
  value_stands. Qed.

Lemma same_is_zero : forall value a, stands value a -> truth (P521Schnorr_Export_isZero value) = is_zero a.
Proof.
  intros value a value_stands. unfold P521Schnorr_Export_isZero, is_zero.
  rewrite same_question, (integer_modulo_prime _ _ value_stands). numerals. reflexivity.
Qed.

Lemma same_is_odd : forall value a, stands value a -> truth (P521Schnorr_Export_isOdd value) = is_odd a.
Proof.
  intros value a value_stands. unfold P521Schnorr_Export_isOdd, is_odd.
  rewrite same_question, integer_mod by (numerals; reflexivity).
  rewrite (integer_modulo_prime _ _ value_stands). numerals. reflexivity.
Qed.

Lemma same_is_same : forall left right a b, stands left a -> stands right b ->
  truth (P521Schnorr_Export_isSame left right) = is_same a b.
Proof.
  intros left right a b left_stands right_stands. unfold P521Schnorr_Export_isSame, is_same.
  now rewrite same_question, (integer_modulo_prime _ _ left_stands), (integer_modulo_prime _ _ right_stands).
Qed.

Lemma same_and : forall x y, truth (Bool_and x y) = (truth x && truth y)%bool.
Proof. intros [] []; reflexivity. Qed.
Lemma same_not : forall x, truth (Bool_not x) = negb (truth x).
Proof. intros []; reflexivity. Qed.

(* The two sides of a choice. *)
Lemma choice_stands : forall choice question yes no yes_numbers no_numbers, truth choice = question ->
  three_stand yes yes_numbers -> three_stand no no_numbers ->
  three_stand (cond _ choice yes no) (if question then yes_numbers else no_numbers).
Proof. intros [] question yes no yes_numbers no_numbers <- yes_stands no_stands; assumption. Qed.

(* The sum of any two points: equal, opposite and infinity included. *)
Theorem same_checked_sum : forall x1 y1 z1 x2 y2 z2 a1 b1 c1 a2 b2 c2,
  stands x1 a1 -> stands y1 b1 -> stands z1 c1 -> stands x2 a2 -> stands y2 b2 -> stands z2 c2 ->
  three_stand (P521Schnorr_Export_checkedSum x1 y1 z1 x2 y2 z2) (checked_sum (a1, b1, c1) (a2, b2, c2)).
Proof.
  intros. unfold P521Schnorr_Export_checkedSum, checked_sum.
  apply choice_stands; [now apply same_is_zero | cbn [three_stand]; auto |].
  apply choice_stands; [now apply same_is_zero | cbn [three_stand]; auto |].
  set (sums := unchecked_sum _ _). set (doubles := doubled _).
  replace (if negb (is_same (common_x a1 c2) (common_x a2 c1)) then sums
           else if is_same (common_y b1 c2) (common_y b2 c1) then doubles else (1, 1, 0))
    with (if is_same (common_x a1 c2) (common_x a2 c1)
          then if is_same (common_y b1 c2) (common_y b2 c1) then doubles else (1, 1, 0) else sums)
    by (destruct (is_same (common_x a1 c2) (common_x a2 c1)); reflexivity).
  apply choice_stands; [apply same_is_same; now apply same_common_x | | now apply same_unchecked_sum].
  apply choice_stands; [apply same_is_same; now apply same_common_y | now apply same_double |].
  cbn [three_stand]. unfold stands. numerals. repeat split.
Qed.

Theorem same_opposite : forall y b, stands y b -> stands (P521Schnorr_Export_oppositeY y) (0 - b).
Proof. intros. unfold P521Schnorr_Export_oppositeY. formula_stands. Qed.

Theorem same_affine_point : forall x y z affine_x affine_y a b c a' b',
  stands x a -> stands y b -> stands z c -> stands affine_x a' -> stands affine_y b' ->
  truth (P521Schnorr_Export_isAffinePoint x y z affine_x affine_y) = is_affine_point (a, b, c) (a', b').
Proof.
  intros x y z affine_x affine_y a b c a' b' x_stands y_stands z_stands affine_x_stands affine_y_stands.
  unfold P521Schnorr_Export_isAffinePoint, is_affine_point. rewrite !same_and, same_not.
  rewrite (same_is_zero _ _ z_stands), (same_is_same _ _ _ _ x_stands (same_common_x _ _ _ _ affine_x_stands z_stands)),
    (same_is_same _ _ _ _ y_stands (same_common_y _ _ _ _ affine_y_stands z_stands)). reflexivity.
Qed.

Theorem same_point_equality : forall x1 y1 z1 x2 y2 z2 a1 b1 c1 a2 b2 c2,
  stands x1 a1 -> stands y1 b1 -> stands z1 c1 -> stands x2 a2 -> stands y2 b2 -> stands z2 c2 ->
  truth (P521Schnorr_Export_isSamePoint x1 y1 z1 x2 y2 z2) = is_same_point (a1, b1, c1) (a2, b2, c2).
Proof.
  intros x1 y1 z1 x2 y2 z2 a1 b1 c1 a2 b2 c2 x1_stands y1_stands z1_stands x2_stands y2_stands z2_stands.
  unfold P521Schnorr_Export_isSamePoint, is_same_point. rewrite !same_and, !same_not.
  rewrite (same_is_zero _ _ z1_stands), (same_is_zero _ _ z2_stands),
    (same_is_same _ _ _ _ (same_common_x _ _ _ _ x1_stands z2_stands) (same_common_x _ _ _ _ x2_stands z1_stands)),
    (same_is_same _ _ _ _ (same_common_y _ _ _ _ y1_stands z2_stands) (same_common_y _ _ _ _ y2_stands z1_stands)).
  reflexivity.
Qed.
