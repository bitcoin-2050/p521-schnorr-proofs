/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Curve
public import P521SchnorrRust.Prime

/-!
# The numbers of the specification, in a field

The specification adds and divides whole numbers modulo p. Here the same operations are those of a field of
characteristic p, whichever it is: a formula can then be checked by the rules of a field, and nothing looks at
the digits of p. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

instance fieldPrime_fact : Fact fieldPrime.Prime := ⟨fieldPrime_isPrime⟩

/-- There is a field of characteristic p. -/
theorem exists_fieldOfPrime : ∃ (F : Type) (_ : Field F), CharP F fieldPrime :=
  ⟨ZMod fieldPrime, inferInstance, inferInstance⟩

theorem differenceModulo_lt (left right : Nat) : differenceModulo left right < fieldPrime :=
  Nat.mod_lt _ fieldPrime_isPrime.pos

variable {F : Type} [Field F] [CharP F fieldPrime]

/-- Two numbers are the same element of the field when they are the same modulo p. -/
theorem cast_eq_iff (left right : Nat) : (left : F) = right ↔ IsCongruent fieldPrime left right :=
  CharP.natCast_eq_natCast F fieldPrime

theorem cast_eq_zero (number : Nat) : (number : F) = 0 ↔ number % fieldPrime = 0 := by
  rw [← Nat.cast_zero, cast_eq_iff, IsCongruent, Nat.zero_mod]

/-- Two numbers below p are the same element of the field when they are equal. -/
theorem cast_injective {left right : Nat} (leftIsBelow : left < fieldPrime) (rightIsBelow : right < fieldPrime) :
    (left : F) = right ↔ left = right := by
  rw [cast_eq_iff, IsCongruent, Nat.mod_eq_of_lt leftIsBelow, Nat.mod_eq_of_lt rightIsBelow]

theorem cast_modulo (number : Nat) : ((number % fieldPrime : Nat) : F) = number := by
  rw [cast_eq_iff, IsCongruent, Nat.mod_mod]

theorem cast_differenceModulo (left right : Nat) : (differenceModulo left right : F) = left - right := by
  have isBelow : right % fieldPrime ≤ fieldPrime := (Nat.mod_lt _ fieldPrime_isPrime.pos).le
  rw [differenceModulo, cast_modulo, Nat.cast_add, Nat.cast_sub isBelow, CharP.cast_eq_zero F fieldPrime, cast_modulo]
  ring

/-- The power p - 2 of a number is its inverse, and zero for zero. -/
theorem cast_power_eq_inverse (number : Nat) : (number : F) ^ inverseExponent = (number : F)⁻¹ := by
  by_cases isZero : (number : F) = 0
  · rw [isZero, inv_zero, zero_pow (by decide)]
  · refine eq_inv_of_mul_eq_one_left ?_
    have isNotZero : ¬IsCongruent fieldPrime number 0 := by rwa [← cast_eq_iff (F := F), Nat.cast_zero]
    have isInverse := (cast_eq_iff (F := F) _ _).mpr (power_isInverse isNotZero)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at isInverse

theorem cast_quotientModulo (numerator denominator : Nat) :
    (quotientModulo numerator denominator : F) = numerator / denominator := by
  rw [quotientModulo, cast_modulo, Nat.cast_mul, Nat.cast_pow, cast_power_eq_inverse, div_eq_mul_inv]

theorem two_ne_zero_field : (2 : F) ≠ 0 := by
  have isNotZero : ((2 : Nat) : F) ≠ 0 := by
    rw [ne_eq, cast_eq_zero]
    decide
  exact_mod_cast isNotZero

end P521Schnorr
