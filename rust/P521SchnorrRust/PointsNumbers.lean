/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsFormulas

/-!
# Multiples of a point that the kernel computes

The addition of the specification divides, by a power of 521 bits that nothing can compute as it is written. Here
points are three numbers, added by the formulas without a division, so that the kernel can compute a multiple of G
and compare it with a point of a table. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-- X, Y and Z of a point. -/
abbrev PointNumbers := Nat × Nat × Nat

/-- The three numbers stand for this point. -/
def NumbersStandFor (numbers : PointNumbers) (point : CurvePoint) : Prop :=
  IsJacobianForm numbers.1 numbers.2.1 numbers.2.2 point

/-- Twice a point, by the formula `dbl-2001-b`. -/
def doubledNumbers (numbers : PointNumbers) : PointNumbers :=
  let zSquared := numbers.2.2 ^ 2 % fieldPrime
  let ySquared := numbers.2.1 ^ 2 % fieldPrime
  let xYSquared := numbers.1 * ySquared % fieldPrime
  let slope := 3 * (differenceModulo numbers.1 zSquared * (numbers.1 + zSquared)) % fieldPrime
  let doubledX := differenceModulo (slope ^ 2) (8 * xYSquared)
  (doubledX, differenceModulo (slope * differenceModulo (4 * xYSquared) doubledX) (8 * ySquared ^ 2),
    2 * numbers.2.1 * numbers.2.2 % fieldPrime)

/-- A point and a finite one, by the formula `madd-2007-bl`, with the cases that it leaves out. -/
def addedNumbers (numbers : PointNumbers) (x y : Nat) : PointNumbers :=
  let zSquared := numbers.2.2 ^ 2 % fieldPrime
  let xGap := differenceModulo (x * zSquared) numbers.1
  let yGap := differenceModulo (y * (numbers.2.2 * zSquared)) numbers.2.1
  if numbers.2.2 % fieldPrime = 0 then (x, y, 1)
  else if xGap = 0 then
    if yGap = 0 then doubledNumbers numbers else (1, 1, 0)
  else
    let twiceYGap := 2 * yGap % fieldPrime
    let fourGapSquared := 4 * xGap ^ 2 % fieldPrime
    let gapCubed := xGap * fourGapSquared % fieldPrime
    let scaledX := numbers.1 * fourGapSquared % fieldPrime
    let sumX := differenceModulo (differenceModulo (twiceYGap ^ 2) gapCubed) (2 * scaledX)
    (sumX, differenceModulo (twiceYGap * differenceModulo scaledX sumX) (2 * (numbers.2.1 * gapCubed)),
      2 * numbers.2.2 * xGap % fieldPrime)

/-- The three numbers stand for the finite point of these coordinates. -/
def AreNumbersOf (numbers : PointNumbers) (x y : Nat) : Prop :=
  numbers.2.2 % fieldPrime ≠ 0 ∧ x < fieldPrime ∧ y < fieldPrime ∧
    numbers.1 % fieldPrime = x * numbers.2.2 ^ 2 % fieldPrime ∧
    numbers.2.1 % fieldPrime = y * numbers.2.2 ^ 3 % fieldPrime

instance (numbers : PointNumbers) (x y : Nat) : Decidable (AreNumbersOf numbers x y) := by
  unfold AreNumbersOf
  infer_instance

/-! ## They are the additions of the specification -/

theorem doubledNumbers_standFor {numbers : PointNumbers} {point : CurvePoint}
    (standFor : NumbersStandFor numbers point) (isOnCurve : IsOnCurve point) :
    NumbersStandFor (doubledNumbers numbers) (pointSum point point) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  refine double_isJacobianForm (F := F) standFor isOnCurve rfl ?_ ?_ ?_
  · simp only [doubledNumbers, cast_differenceModulo, cast_modulo, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_ofNat]
  · simp only [doubledNumbers, cast_differenceModulo, cast_modulo, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_ofNat]
  · simp only [doubledNumbers, cast_modulo, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- A number below p is zero in the field when it is zero. -/
theorem differenceModulo_eq_zero_iff {F : Type} [Field F] [CharP F fieldPrime] (left right : Nat) :
    differenceModulo left right = 0 ↔ (left : F) = right := by
  rw [← Nat.mod_eq_of_lt (differenceModulo_lt left right), ← cast_eq_zero (F := F), cast_differenceModulo, sub_eq_zero]

theorem addedNumbers_standFor {numbers : PointNumbers} {point : CurvePoint} {x y : Nat}
    (standFor : NumbersStandFor numbers point) (isOnCurve : IsOnCurve point)
    (addedIsOnCurve : IsOnCurve (.finite x y)) :
    NumbersStandFor (addedNumbers numbers x y) (pointSum point (.finite x y)) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  unfold addedNumbers
  simp only
  match point with
  | .infinity =>
    have isZero : numbers.2.2 % fieldPrime = 0 := by
      rw [← cast_eq_zero (F := F)]
      exact (isJacobianForm_infinity_iff (F := F) _ _ _).mp standFor
    rw [ite_eq_left isZero]
    change IsJacobianForm x y 1 (.finite x y)
    rw [isJacobianForm_finite_iff (F := F)]
    simp
  | .finite firstX firstY =>
    have isForm := (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp standFor
    obtain ⟨isNotInfinity, isX, isY⟩ := isForm
    have isNotZero : ¬numbers.2.2 % fieldPrime = 0 := by rwa [← cast_eq_zero (F := F)]
    rw [ite_eq_right isNotZero]
    have sameX : differenceModulo (x * (numbers.2.2 ^ 2 % fieldPrime)) numbers.1 = 0 ↔ firstX = x := by
      rw [differenceModulo_eq_zero_iff (F := F), Nat.cast_mul, cast_modulo, Nat.cast_pow, isX,
        mul_left_inj' (pow_ne_zero 2 isNotInfinity), cast_injective addedIsOnCurve.1 isOnCurve.1]
      exact eq_comm
    have sameY : differenceModulo (y * (numbers.2.2 * (numbers.2.2 ^ 2 % fieldPrime))) numbers.2.1 = 0 ↔
        firstY = y := by
      rw [differenceModulo_eq_zero_iff (F := F), Nat.cast_mul, Nat.cast_mul, cast_modulo, Nat.cast_pow, isY,
        ← pow_succ', mul_left_inj' (pow_ne_zero 3 isNotInfinity),
        cast_injective addedIsOnCurve.2.1 isOnCurve.2.1]
      exact eq_comm
    split
    case isTrue isGapZero =>
      have isSameX := sameX.mp isGapZero
      subst isSameX
      split
      case isTrue isGapZero =>
        have isSameY := sameY.mp isGapZero
        subst isSameY
        exact doubledNumbers_standFor standFor isOnCurve
      case isFalse isGapNotZero =>
        rw [pointSum_of_sameX isOnCurve addedIsOnCurve (mt sameY.mpr isGapNotZero)]
        rfl
    case isFalse isGapNotZero =>
      refine (sum_isJacobianForm (F := F) isOnCurve addedIsOnCurve (scale := numbers.2.2) isNotInfinity isX isY
        (xGap := differenceModulo (x * (numbers.2.2 ^ 2 % fieldPrime)) numbers.1)
        (twiceYGap := 2 * differenceModulo (y * (numbers.2.2 * (numbers.2.2 ^ 2 % fieldPrime))) numbers.2.1)
        ?_ ?_ rfl ?_ ?_ ?_).1 (mt sameX.mpr isGapNotZero)
      · rw [cast_differenceModulo, Nat.cast_mul, cast_modulo, Nat.cast_pow, isX]
        ring
      · rw [cast_differenceModulo, Nat.cast_mul, Nat.cast_mul, cast_modulo, Nat.cast_pow, isY]
        ring
      · simp only [cast_differenceModulo, cast_modulo, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      · simp only [cast_differenceModulo, cast_modulo, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      · simp only [cast_modulo, Nat.cast_mul, Nat.cast_ofNat]

/-- Two points that the same three numbers stand for are one. -/
theorem numbersOf_isUnique {numbers : PointNumbers} {point : CurvePoint} {x y : Nat}
    (standFor : NumbersStandFor numbers point) (isOnCurve : IsOnCurve point) (areNumbers : AreNumbersOf numbers x y) :
    point = .finite x y := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨isNotZero, xIsBelow, yIsBelow, isX, isY⟩ := areNumbers
  match point with
  | .infinity =>
    have isZero := (isJacobianForm_infinity_iff (F := F) _ _ _).mp standFor
    exact absurd ((cast_eq_zero (F := F) _).mp isZero) isNotZero
  | .finite firstX firstY =>
    obtain ⟨isNotInfinity, isFirstX, isFirstY⟩ := (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp standFor
    have isSecondX := (cast_eq_iff (F := F) _ _).mpr isX
    have isSecondY := (cast_eq_iff (F := F) _ _).mpr isY
    rw [Nat.cast_mul, Nat.cast_pow, isFirstX, mul_left_inj' (pow_ne_zero 2 isNotInfinity),
      cast_injective isOnCurve.1 xIsBelow] at isSecondX
    rw [Nat.cast_mul, Nat.cast_pow, isFirstY, mul_left_inj' (pow_ne_zero 3 isNotInfinity),
      cast_injective isOnCurve.2.1 yIsBelow] at isSecondY
    rw [isSecondX, isSecondY]

end P521Schnorr
