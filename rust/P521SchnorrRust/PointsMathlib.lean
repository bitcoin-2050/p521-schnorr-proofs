/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import P521SchnorrRust.PointsField

/-!
# The points of the specification, as points of Mathlib

The curve of Mathlib with the equation of secp521r1, and the point of this curve that has the coordinates of a
point of the specification. The theorems of `PointsGroup.lean` speak of these two definitions: this file is
recorded by its SHA-256, like the specification. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-! ## The curve of Mathlib -/

/-- The curve `y^2 = x^3 - 3x + b` over the field of p elements. -/
def secp521r1 : WeierstrassCurve (ZMod fieldPrime) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -3
  a₆ := curveCoefficient

/-- The curve has no singular point: its discriminant is not zero. -/
theorem discriminant_ne_zero : secp521r1.Δ ≠ 0 := by
  have isValue : secp521r1.Δ = ((1728 : Nat) : ZMod fieldPrime) - ((432 * curveCoefficient ^ 2 : Nat)) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, secp521r1]
    push_cast
    ring
  rw [isValue, sub_ne_zero, ne_eq, ZMod.natCast_eq_natCast_iff']
  decide

instance secp521r1_isElliptic : secp521r1.IsElliptic := ⟨isUnit_iff_ne_zero.mpr discriminant_ne_zero⟩

theorem equation_iff (x y : ZMod fieldPrime) :
    secp521r1.toAffine.Equation x y ↔ y ^ 2 + 3 * x = x ^ 3 + curveCoefficient := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [secp521r1]
  constructor <;> intro isEquation <;> linear_combination isEquation

theorem isOnCurve_iff (x y : Nat) : IsOnCurve (.finite x y) ↔
    x < fieldPrime ∧ y < fieldPrime ∧ secp521r1.toAffine.Equation (x : ZMod fieldPrime) y := by
  rw [IsOnCurve, equation_iff, isCongruent_iff]
  push_cast
  rfl

/-! ## The points of the specification are the points of Mathlib -/

theorem nonsingular_of_isOnCurve {x y : Nat} (isOnCurve : IsOnCurve (.finite x y)) :
    secp521r1.toAffine.Nonsingular (x : ZMod fieldPrime) y :=
  WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((isOnCurve_iff x y).mp isOnCurve).2.2

/-- The point of Mathlib with the same coordinates. -/
def groupPoint : (point : CurvePoint) → IsOnCurve point → secp521r1.toAffine.Point
  | .infinity, _ => 0
  | .finite x y, isOnCurve => .some (x : ZMod fieldPrime) y (nonsingular_of_isOnCurve isOnCurve)

theorem groupPoint_finite {x y : Nat} (isOnCurve : IsOnCurve (.finite x y)) :
    groupPoint (.finite x y) isOnCurve = .some (x : ZMod fieldPrime) y (nonsingular_of_isOnCurve isOnCurve) :=
  rfl

end P521Schnorr
