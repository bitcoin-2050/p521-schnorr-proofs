/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsFormulas

/-!
# An x has two points at most, of opposite parities

p is odd: two y that are not zero and whose sum is p have different parities. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-- Two points of the curve with the same x have the same y, or two y whose sum is p. -/
theorem sameX_iff {x firstY secondY : Nat} (firstIsOnCurve : IsOnCurve (.finite x firstY))
    (secondIsOnCurve : IsOnCurve (.finite x secondY)) :
    firstY = secondY ∨ firstY + secondY = fieldPrime := by
  by_cases areSame : firstY = secondY
  · exact Or.inl areSame
  · have isInfinity := pointSum_of_sameX firstIsOnCurve secondIsOnCurve areSame
    simp only [pointSum, ite_true] at isInfinity
    split at isInfinity
    case isTrue isOpposite =>
      have firstIsBelow := firstIsOnCurve.2.1
      have secondIsBelow := secondIsOnCurve.2.1
      right
      generalize fieldPrime = prime at *
      rcases Nat.lt_or_ge (firstY + secondY) prime with isShort | isLong
      · rw [Nat.mod_eq_of_lt isShort] at isOpposite
        omega
      · rw [Nat.mod_eq_sub_mod isLong, Nat.mod_eq_of_lt (by omega)] at isOpposite
        omega
    case isFalse => exact nomatch isInfinity

/-- An x and a parity are those of one point at most. -/
theorem sameParity_eq {x firstY secondY : Nat} (firstIsOnCurve : IsOnCurve (.finite x firstY))
    (secondIsOnCurve : IsOnCurve (.finite x secondY)) (isSameParity : firstY % 2 = secondY % 2) :
    firstY = secondY := by
  have isOdd : fieldPrime % 2 = 1 := by decide
  rcases sameX_iff firstIsOnCurve secondIsOnCurve with areSame | areOpposite
  · exact areSame
  · generalize fieldPrime = prime at *
    omega

end P521Schnorr
