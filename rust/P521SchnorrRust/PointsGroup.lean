/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsMathlib

/-!
# The addition of the points is a group law

`specification/P521Schnorr/Curve.lean` adds two points with whole numbers. Here its points are the points of
the curve of Mathlib with the same equation, one for one, and its addition is the one of Mathlib, proved there
to be a commutative group. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-! ## One point for one point -/

theorem groupPoint_injective {left right : CurvePoint} (leftIsOnCurve : IsOnCurve left)
    (rightIsOnCurve : IsOnCurve right) (areSame : groupPoint left leftIsOnCurve = groupPoint right rightIsOnCurve) :
    left = right := by
  match left, right with
  | .infinity, .infinity => rfl
  | .infinity, .finite x y => exact absurd areSame.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  | .finite x y, .infinity => exact absurd areSame (WeierstrassCurve.Affine.Point.some_ne_zero _)
  | .finite firstX firstY, .finite secondX secondY =>
    rw [groupPoint_finite, groupPoint_finite, WeierstrassCurve.Affine.Point.some.injEq,
      cast_injective leftIsOnCurve.1 rightIsOnCurve.1, cast_injective leftIsOnCurve.2.1 rightIsOnCurve.2.1] at areSame
    rw [areSame.1, areSame.2]

theorem groupPoint_surjective (point : secp521r1.toAffine.Point) :
    ∃ (curvePoint : CurvePoint) (isOnCurve : IsOnCurve curvePoint), groupPoint curvePoint isOnCurve = point := by
  match point with
  | .zero => exact ⟨.infinity, trivial, rfl⟩
  | .some x y isNonsingular =>
    have isOnCurve : IsOnCurve (.finite x.val y.val) := by
      rw [isOnCurve_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact ⟨ZMod.val_lt x, ZMod.val_lt y, isNonsingular.1⟩
    refine ⟨.finite x.val y.val, isOnCurve, ?_⟩
    rw [groupPoint_finite, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨ZMod.natCast_zmod_val x, ZMod.natCast_zmod_val y⟩

/-! ## The opposite -/

theorem negY_eq (x y : ZMod fieldPrime) : secp521r1.toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, secp521r1]

theorem oppositePoint_isOnCurve {point : CurvePoint} (isOnCurve : IsOnCurve point) :
    IsOnCurve (oppositePoint point) := by
  match point with
  | .infinity => trivial
  | .finite x y =>
    rw [isOnCurve_iff] at isOnCurve
    rw [oppositePoint, isOnCurve_iff, cast_differenceModulo, Nat.cast_zero, zero_sub, ← negY_eq (x : ZMod fieldPrime)]
    exact ⟨isOnCurve.1, differenceModulo_lt _ _, (WeierstrassCurve.Affine.equation_neg _ _).mpr isOnCurve.2.2⟩

theorem groupPoint_oppositePoint {point : CurvePoint} (isOnCurve : IsOnCurve point) :
    groupPoint (oppositePoint point) (oppositePoint_isOnCurve isOnCurve) = -groupPoint point isOnCurve := by
  match point with
  | .infinity => rfl
  | .finite x y =>
    simp only [oppositePoint, groupPoint_finite]
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨rfl, ?_⟩
    rw [cast_differenceModulo, negY_eq, Nat.cast_zero, zero_sub]

/-! ## The sum -/

/-- The sum of two points that are not opposite, on the line of their slope. -/
theorem groupPoint_sumOnLine {firstX firstY secondX secondY slope : Nat}
    (firstIsOnCurve : IsOnCurve (.finite firstX firstY)) (secondIsOnCurve : IsOnCurve (.finite secondX secondY))
    (areNotOpposite : ¬((firstX : ZMod fieldPrime) = secondX ∧
      (firstY : ZMod fieldPrime) = secp521r1.toAffine.negY secondX secondY))
    (isSlope : (slope : ZMod fieldPrime) = secp521r1.toAffine.slope firstX secondX firstY secondY) :
    ∃ isOnCurve : IsOnCurve (sumOnLine slope firstX firstY secondX),
      groupPoint (sumOnLine slope firstX firstY secondX) isOnCurve =
        groupPoint _ firstIsOnCurve + groupPoint _ secondIsOnCurve := by
  have firstEquation := ((isOnCurve_iff _ _).mp firstIsOnCurve).2.2
  have secondEquation := ((isOnCurve_iff _ _).mp secondIsOnCurve).2.2
  have isSumX : (differenceModulo (slope ^ 2) (firstX + secondX) : ZMod fieldPrime) =
      secp521r1.toAffine.addX firstX secondX slope := by
    rw [cast_differenceModulo]
    simp only [WeierstrassCurve.Affine.addX, secp521r1]
    push_cast
    ring
  have isSumY : (differenceModulo (slope * differenceModulo firstX (differenceModulo (slope ^ 2) (firstX + secondX)))
      firstY : ZMod fieldPrime) = secp521r1.toAffine.addY firstX secondX firstY slope := by
    rw [cast_differenceModulo, Nat.cast_mul, cast_differenceModulo, isSumX, WeierstrassCurve.Affine.addY, negY_eq,
      WeierstrassCurve.Affine.negAddY]
    ring
  have isOnCurve : IsOnCurve (sumOnLine slope firstX firstY secondX) := by
    rw [sumOnLine, isOnCurve_iff, isSumX, isSumY, isSlope]
    exact ⟨differenceModulo_lt _ _, differenceModulo_lt _ _,
      WeierstrassCurve.Affine.equation_add firstEquation secondEquation areNotOpposite⟩
  refine ⟨isOnCurve, ?_⟩
  simp only [sumOnLine, groupPoint_finite]
  rw [WeierstrassCurve.Affine.Point.add_some areNotOpposite, WeierstrassCurve.Affine.Point.some.injEq, ← isSlope]
  exact ⟨isSumX, isSumY⟩

theorem pointSum_isGroupSum {left right : CurvePoint} (leftIsOnCurve : IsOnCurve left)
    (rightIsOnCurve : IsOnCurve right) :
    ∃ isOnCurve : IsOnCurve (pointSum left right),
      groupPoint (pointSum left right) isOnCurve = groupPoint left leftIsOnCurve + groupPoint right rightIsOnCurve := by
  match left, right with
  | .infinity, right => exact ⟨rightIsOnCurve, (zero_add _).symm⟩
  | .finite x y, .infinity => exact ⟨leftIsOnCurve, (add_zero _).symm⟩
  | .finite firstX firstY, .finite secondX secondY =>
    have sameX := cast_injective (F := ZMod fieldPrime) leftIsOnCurve.1 rightIsOnCurve.1
    have areOpposite : (firstY : ZMod fieldPrime) = secp521r1.toAffine.negY secondX secondY ↔
        (firstY + secondY) % fieldPrime = 0 := by
      rw [negY_eq, ← cast_eq_zero (F := ZMod fieldPrime), Nat.cast_add, eq_neg_iff_add_eq_zero]
    simp only [pointSum]
    split
    case isTrue isSameX =>
      split
      case isTrue areOppositeY =>
        refine ⟨trivial, ?_⟩
        exact (WeierstrassCurve.Affine.Point.add_of_Y_eq (sameX.mpr isSameX) (areOpposite.mpr areOppositeY)).symm
      case isFalse areNotOppositeY =>
        have isNotOpposite := mt areOpposite.mp areNotOppositeY
        refine groupPoint_sumOnLine leftIsOnCurve rightIsOnCurve (fun areBoth => isNotOpposite areBoth.2) ?_
        have isSameY := WeierstrassCurve.Affine.Y_eq_of_Y_ne ((isOnCurve_iff _ _).mp leftIsOnCurve).2.2
          ((isOnCurve_iff _ _).mp rightIsOnCurve).2.2 (sameX.mpr isSameX) isNotOpposite
        rw [WeierstrassCurve.Affine.slope_of_Y_ne (sameX.mpr isSameX) isNotOpposite, cast_quotientModulo,
          cast_differenceModulo, negY_eq]
        simp only [secp521r1]
        push_cast
        ring_nf
    case isFalse isOtherX =>
      have isNotSameX := mt sameX.mp isOtherX
      refine groupPoint_sumOnLine leftIsOnCurve rightIsOnCurve (fun areBoth => isNotSameX areBoth.1) ?_
      rw [WeierstrassCurve.Affine.slope_of_X_ne isNotSameX, cast_quotientModulo, cast_differenceModulo,
        cast_differenceModulo, ← neg_div_neg_eq, neg_sub, neg_sub]

theorem pointSum_isOnCurve {left right : CurvePoint} (leftIsOnCurve : IsOnCurve left)
    (rightIsOnCurve : IsOnCurve right) : IsOnCurve (pointSum left right) :=
  (pointSum_isGroupSum leftIsOnCurve rightIsOnCurve).1

/-- The sum of the specification is the sum of the group. -/
theorem groupPoint_pointSum {left right : CurvePoint} (leftIsOnCurve : IsOnCurve left)
    (rightIsOnCurve : IsOnCurve right) :
    groupPoint (pointSum left right) (pointSum_isOnCurve leftIsOnCurve rightIsOnCurve) =
      groupPoint left leftIsOnCurve + groupPoint right rightIsOnCurve :=
  (pointSum_isGroupSum leftIsOnCurve rightIsOnCurve).2

/-! ## The multiples -/

theorem pointMultiple_isOnCurve (count : Nat) {point : CurvePoint} (isOnCurve : IsOnCurve point) :
    IsOnCurve (pointMultiple count point) := by
  induction count with
  | zero => trivial
  | succ count isInduction => exact pointSum_isOnCurve isInduction isOnCurve

/-- The multiple of the specification is the multiple of the group. -/
theorem groupPoint_pointMultiple (count : Nat) {point : CurvePoint} (isOnCurve : IsOnCurve point) :
    groupPoint (pointMultiple count point) (pointMultiple_isOnCurve count isOnCurve) =
      count • groupPoint point isOnCurve := by
  induction count with
  | zero => exact (zero_nsmul _).symm
  | succ count isInduction =>
    rw [succ_nsmul, ← isInduction]
    exact groupPoint_pointSum _ _

end P521Schnorr
