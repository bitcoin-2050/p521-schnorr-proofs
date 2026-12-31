/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsGroup

/-!
# The formulas of the points, in a field of characteristic p

The formulas with three coordinates that both libraries use, `dbl-2001-b`, `add-2007-bl` and `madd-2007-bl`
of the Explicit-Formulas Database, against the addition of the specification. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

variable {F : Type} [Field F] [CharP F fieldPrime]

/-! ## The forms, in the field -/

theorem isJacobianForm_infinity_iff (xNumerator yNumerator zDenominator : Nat) :
    IsJacobianForm xNumerator yNumerator zDenominator .infinity ↔ (zDenominator : F) = 0 := by
  rw [IsJacobianForm, ← cast_eq_iff (F := F), Nat.cast_zero]

theorem isJacobianForm_finite_iff (xNumerator yNumerator zDenominator x y : Nat) :
    IsJacobianForm xNumerator yNumerator zDenominator (.finite x y) ↔ (zDenominator : F) ≠ 0 ∧
      (xNumerator : F) = x * zDenominator ^ 2 ∧
      (yNumerator : F) = y * zDenominator ^ 3 := by
  rw [IsJacobianForm, ← cast_eq_iff (F := F), ← cast_eq_iff (F := F), ← cast_eq_iff (F := F)]
  push_cast
  rfl

theorem isAffineForm_finite_iff (xCoordinate yCoordinate x y : Nat) :
    IsAffineForm xCoordinate yCoordinate (.finite x y) ↔
      (xCoordinate : F) = x ∧ (yCoordinate : F) = y := by
  rw [IsAffineForm, ← cast_eq_iff (F := F), ← cast_eq_iff (F := F)]

/-! ## The sum on a line, with three coordinates -/

/-- Three numbers stand for the sum on a line when they are its two coordinates in the field, scaled. -/
theorem isJacobianForm_sumOnLine {xNumerator yNumerator zDenominator slope firstX firstY secondX : Nat}
    {slopeValue : F} (isSlope : (slope : F) = slopeValue)
    (isNotZero : (zDenominator : F) ≠ 0)
    (isX : (xNumerator : F) = (slopeValue ^ 2 - (firstX + secondX)) * zDenominator ^ 2)
    (isY : (yNumerator : F) =
      (slopeValue * (firstX - (slopeValue ^ 2 - (firstX + secondX))) - firstY) * zDenominator ^ 3) :
    IsJacobianForm xNumerator yNumerator zDenominator (sumOnLine slope firstX firstY secondX) := by
  simp only [sumOnLine]
  rw [isJacobianForm_finite_iff (F := F)]
  simp only [cast_differenceModulo, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, isSlope]
  exact ⟨isNotZero, isX, isY⟩

/-! ## The double -/

/-- `dbl-2001-b` gives `P + P`, for every point of the curve. -/
theorem double_isJacobianForm {point : CurvePoint} {xNumerator yNumerator zDenominator : Nat}
    {doubledX doubledY doubledZ : Nat} (isPoint : IsJacobianForm xNumerator yNumerator zDenominator point)
    (isOnCurve : IsOnCurve point) {slope : F}
    (isSlope : slope = 3 * ((xNumerator - zDenominator ^ 2) * (xNumerator + zDenominator ^ 2)))
    (isDoubledX : (doubledX : F) = slope ^ 2 - 8 * (xNumerator * yNumerator ^ 2))
    (isDoubledY : (doubledY : F) =
      slope * (4 * (xNumerator * yNumerator ^ 2) - doubledX) - 8 * (yNumerator ^ 2) ^ 2)
    (isDoubledZ : (doubledZ : F) =
      (yNumerator + zDenominator) ^ 2 - yNumerator ^ 2 - zDenominator ^ 2) :
    IsJacobianForm doubledX doubledY doubledZ (pointSum point point) := by
  match point with
  | .infinity =>
    rw [isJacobianForm_infinity_iff (F := F)] at isPoint
    change IsJacobianForm _ _ _ .infinity
    rw [isJacobianForm_infinity_iff (F := F), isDoubledZ, isPoint]
    ring
  | .finite x y =>
    rw [isJacobianForm_finite_iff (F := F)] at isPoint
    obtain ⟨isNotInfinity, isX, isY⟩ := isPoint
    simp only [pointSum, ite_true]
    split
    case isTrue isOpposite =>
      rw [← cast_eq_zero (F := F), Nat.cast_add, ← two_mul] at isOpposite
      have isZero := (mul_eq_zero.mp isOpposite).resolve_left two_ne_zero_field
      rw [isJacobianForm_infinity_iff (F := F), isDoubledZ, isY, isZero]
      ring
    case isFalse isNotOpposite =>
      rw [← cast_eq_zero (F := F), Nat.cast_add, ← two_mul] at isNotOpposite
      have yIsNotZero := right_ne_zero_of_mul isNotOpposite
      have isDoubledZProduct : (doubledZ : F) = 2 * y * zDenominator ^ 4 := by
        rw [isDoubledZ, isY]
        ring
      have isTangent : ((quotientModulo (differenceModulo (3 * x ^ 2) 3) (2 * y) : Nat) : F) =
          3 * (x ^ 2 - 1) / (2 * y) := by
        rw [cast_quotientModulo, cast_differenceModulo]
        push_cast
        ring
      refine isJacobianForm_sumOnLine isTangent ?_ ?_ ?_
      · rw [isDoubledZProduct]
        exact mul_ne_zero isNotOpposite (pow_ne_zero _ isNotInfinity)
      · rw [isDoubledZProduct, isDoubledX, isSlope, isX, isY]
        have := two_ne_zero_field (F := F)
        field_simp
        ring
      · rw [isDoubledZProduct, isDoubledY, isDoubledX, isSlope, isX, isY]
        have := two_ne_zero_field (F := F)
        field_simp
        ring

/-! ## The sum of two points of different x -/

/-- The last steps of `add-2007-bl` and of `madd-2007-bl`. The coordinates of both points are brought to the
same denominator, `scale`; the result is right when x is not the same, and has Z = 0 when it is. -/
theorem sum_isJacobianForm {firstX firstY secondX secondY : Nat} {scale : F}
    {commonX commonY xGap twiceYGap fourGapSquared : F} {sumX sumY sumZ : Nat}
    (firstIsOnCurve : IsOnCurve (.finite firstX firstY)) (secondIsOnCurve : IsOnCurve (.finite secondX secondY))
    (scaleIsNotZero : scale ≠ 0) (isCommonX : commonX = firstX * scale ^ 2)
    (isCommonY : commonY = firstY * scale ^ 3) (isXGap : xGap = (secondX - firstX) * scale ^ 2)
    (isTwiceYGap : twiceYGap = 2 * ((secondY - firstY) * scale ^ 3)) (isFour : fourGapSquared = 4 * xGap ^ 2)
    (isSumX : (sumX : F) = twiceYGap ^ 2 - xGap * fourGapSquared - 2 * (commonX * fourGapSquared))
    (isSumY : (sumY : F) =
      twiceYGap * (commonX * fourGapSquared - sumX) - 2 * (commonY * (xGap * fourGapSquared)))
    (isSumZ : (sumZ : F) = 2 * scale * xGap) :
    (firstX ≠ secondX →
        IsJacobianForm sumX sumY sumZ (pointSum (.finite firstX firstY) (.finite secondX secondY))) ∧
      (firstX = secondX → IsJacobianForm sumX sumY sumZ .infinity) := by
  constructor
  · intro isOtherX
    have gapIsNotZero : (secondX : F) - firstX ≠ 0 := by
      rw [sub_ne_zero, ne_eq, cast_injective secondIsOnCurve.1 firstIsOnCurve.1]
      exact isOtherX.symm
    simp only [pointSum, ite_eq_right isOtherX]
    have isChord : ((quotientModulo (differenceModulo secondY firstY) (differenceModulo secondX firstX) : Nat) :
        F) = (secondY - firstY) / (secondX - firstX) := by
      rw [cast_quotientModulo, cast_differenceModulo, cast_differenceModulo]
    have two := two_ne_zero_field (F := F)
    refine isJacobianForm_sumOnLine isChord ?_ ?_ ?_
    · rw [isSumZ, isXGap]
      exact mul_ne_zero (mul_ne_zero two scaleIsNotZero) (mul_ne_zero gapIsNotZero (pow_ne_zero _ scaleIsNotZero))
    · rw [isSumX, isSumZ, isFour, isTwiceYGap, isXGap, isCommonX]
      field_simp
      ring
    · rw [isSumY, isSumX, isSumZ, isFour, isTwiceYGap, isXGap, isCommonX, isCommonY]
      field_simp
      ring
  · intro isSameX
    rw [isJacobianForm_infinity_iff (F := F), isSumZ, isXGap, isSameX]
    ring

/-- Two points of the curve with the same x are equal or opposite. -/
theorem pointSum_of_sameX {x firstY secondY : Nat} (firstIsOnCurve : IsOnCurve (.finite x firstY))
    (secondIsOnCurve : IsOnCurve (.finite x secondY)) (areDifferent : firstY ≠ secondY) :
    pointSum (.finite x firstY) (.finite x secondY) = .infinity := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have firstEquation := (cast_eq_iff (F := F) _ _).mpr firstIsOnCurve.2.2
  have secondEquation := (cast_eq_iff (F := F) _ _).mpr secondIsOnCurve.2.2
  push_cast at firstEquation secondEquation
  have areFactors : ((firstY : F) - secondY) * (firstY + secondY) = 0 := by
    linear_combination firstEquation - secondEquation
  have isNotSame : (firstY : F) - secondY ≠ 0 := by
    rw [sub_ne_zero, ne_eq, cast_injective firstIsOnCurve.2.1 secondIsOnCurve.2.1]
    exact areDifferent
  have isOpposite := (mul_eq_zero.mp areFactors).resolve_left isNotSame
  rw [← Nat.cast_add, cast_eq_zero] at isOpposite
  simp only [pointSum, ite_true, isOpposite]

end P521Schnorr
