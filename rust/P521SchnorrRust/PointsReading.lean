/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsConversions
public import P521SchnorrRust.PointsParity

/-!
# The point that has an x and a parity, in Rust

`from_x_and_parity` of src/point.rs, as Aeneas translated it: the two square roots, and the one that has the
parity asked for.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

namespace Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- `from_x_and_parity` never panics on a tight x. It gives the point that has this x and this parity, and nothing
exactly when there is none. -/
theorem fromXAndParity_spec (x : field.FieldElement) (yIsOdd : Bool) (xIsTight : IsTight (limbsOf x)) :
    point.AffinePoint.from_x_and_parity x yIsOdd ⦃ result => match result with
      | some affine => affine.x_coordinate = x ∧ ∃ y, y % 2 = yIsOdd.toNat ∧
          IsPoint affine (.finite (limbsValue (limbsOf x) % fieldPrime) y)
      | none => ∀ y, y % 2 = yIsOdd.toNat →
          ¬IsOnCurve (.finite (limbsValue (limbsOf x) % fieldPrime) y) ⦄ := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  unfold point.AffinePoint.from_x_and_parity
  step with curveRightSide_holds (holds_self (F := F) xIsTight) as ⟨rightSide, isRightSide⟩
  step with sqrt_spec rightSide isRightSide.1 as ⟨root, isRoot⟩
  match root with
  | none =>
    rw [WP.spec_ok]
    intro y _ isOnCurve
    refine isRoot y ?_
    rw [← cast_eq_iff (F := F), isRightSide.2, Nat.cast_pow, ← isOnCurve_modulo_iff,
      Nat.mod_eq_of_lt isOnCurve.2.1]
    exact isOnCurve
  | some root =>
    obtain ⟨rootIsTight, isSquareRoot⟩ := isRoot
    have rootIsOnCurve : IsOnCurve (.finite (limbsValue (limbsOf x) % fieldPrime)
        (limbsValue (limbsOf root) % fieldPrime)) := by
      rw [isOnCurve_modulo_iff (F := F), ← isRightSide.2, ← Nat.cast_pow]
      exact (cast_eq_iff (F := F) _ _).mpr isSquareRoot
    have rootIsPoint : IsPoint ⟨x, root⟩ (.finite (limbsValue (limbsOf x) % fieldPrime)
        (limbsValue (limbsOf root) % fieldPrime)) :=
      (isPoint_iff _ _).mpr ⟨xIsTight, rootIsTight, rootIsOnCurve, rfl⟩
    step with isOdd_spec root rootIsTight as ⟨rootIsOdd, rootParity⟩
    generalize limbsValue (limbsOf root) % fieldPrime = rootY at *
    generalize limbsValue (limbsOf x) % fieldPrime = xValue at *
    have oddIsTwo : fieldPrime % 2 = 1 := by decide
    -- The y that is kept is the root or its opposite: when its parity is not the one asked for, no y has it.
    apply WP.spec_bind (Pₘ := fun chosen => ∃ y, IsPoint ⟨x, chosen⟩ (.finite xValue y) ∧
      (y % 2 ≠ yIsOdd.toNat → ∀ other, IsOnCurve (.finite xValue other) → other % 2 ≠ yIsOdd.toNat))
    · split
      case isTrue isAsked =>
        rw [WP.spec_ok]
        refine ⟨rootY, rootIsPoint, fun isNotAsked => absurd ?_ isNotAsked⟩
        rw [← isAsked]
        cases rootIsOdd <;> simp_all
      case isFalse isNotAsked =>
        apply WP.spec_mono (oppositeY_isPoint rootIsPoint)
        intro opposite isOpposite
        refine ⟨_, isOpposite, fun isStillNotAsked other isOnCurve => ?_⟩
        have rootIsNotAsked : rootY % 2 ≠ yIsOdd.toNat := by
          cases rootIsOdd <;> cases yIsOdd <;> simp_all
        rcases sameX_iff rootIsOnCurve isOnCurve with isRootY | isOppositeY
        · rwa [← isRootY]
        · have otherIsBelow : other < fieldPrime := isOnCurve.2.1
          have rootIsBelow : rootY < fieldPrime := rootIsOnCurve.2.1
          have isOther : differenceModulo 0 rootY = other := by
            unfold differenceModulo
            rw [Nat.zero_add, Nat.mod_eq_of_lt rootIsBelow, ← isOppositeY, Nat.add_sub_cancel_left, isOppositeY,
              Nat.mod_eq_of_lt otherIsBelow]
          rwa [← isOther]
    · rintro chosen ⟨y, isPoint, noOther⟩
      have isValue : y = limbsValue (limbsOf chosen) % fieldPrime := by
        have isFinite := ((isPoint_iff _ _).mp isPoint).2.2.2
        exact (CurvePoint.finite.inj isFinite).2
      step with isOdd_spec chosen isPoint.2.1 as ⟨chosenIsOdd, chosenParity⟩
      rw [← isValue] at chosenParity
      split
      case isTrue isNotAsked =>
        rw [WP.spec_ok]
        intro other isAsked isOnCurve
        refine noOther ?_ other isOnCurve isAsked
        cases chosenIsOdd <;> cases yIsOdd <;> simp_all
      case isFalse isAsked =>
        rw [WP.spec_ok]
        refine ⟨rfl, y, ?_, isPoint⟩
        cases chosenIsOdd <;> cases yIsOdd <;> simp_all

end Rust

end P521Schnorr
