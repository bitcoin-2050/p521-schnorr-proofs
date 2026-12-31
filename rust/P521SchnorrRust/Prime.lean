/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.FieldTheory.Finite.Basic
public import P521Schnorr.Arithmetic

/-!
# p is prime, and what follows for the powers

2^521 - 1 is a number of Mersenne: the test of Lucas and Lehmer decides, and the kernel computes it. Then
the power p - 2 is the inverse, and the power (p + 1) / 4 is a square root when there is one.
-/

@[expose] public section

namespace P521Schnorr

theorem mersenne_isPrime : (mersenne 521).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

theorem fieldPrime_eq_mersenne : fieldPrime = mersenne 521 := by decide +kernel

theorem fieldPrime_isPrime : fieldPrime.Prime := fieldPrime_eq_mersenne ▸ mersenne_isPrime

/-! ## The powers, for any prime -/

theorem isCongruent_iff (modulus left right : Nat) :
    IsCongruent modulus left right ↔ (left : ZMod modulus) = (right : ZMod modulus) :=
  (ZMod.natCast_eq_natCast_iff left right modulus).symm

/-- Fermat's little theorem: a power that is the inverse. -/
theorem power_isInverse_of_prime {prime exponent number : Nat} (isPrime : prime.Prime)
    (isWhole : exponent + 1 = prime - 1) (isNotZero : ¬IsCongruent prime number 0) :
    IsCongruent prime (number ^ exponent * number) 1 := by
  have : Fact prime.Prime := ⟨isPrime⟩
  rw [isCongruent_iff] at isNotZero ⊢
  push_cast at isNotZero ⊢
  rw [← pow_succ, isWhole]
  exact ZMod.pow_card_sub_one_eq_one isNotZero

/-- A power that is a square root of every square. -/
theorem power_isSquareRoot_of_prime {prime exponent number root : Nat} (isPrime : prime.Prime)
    (isWhole : 2 * (exponent * 2) = prime + 1) (isRoot : IsCongruent prime (root ^ 2) number) :
    IsCongruent prime ((number ^ exponent) ^ 2) number := by
  have : Fact prime.Prime := ⟨isPrime⟩
  rw [isCongruent_iff] at isRoot ⊢
  push_cast at isRoot ⊢
  rw [← isRoot, ← pow_mul, ← pow_mul, isWhole, pow_succ, ZMod.pow_card, pow_two]

/-! ## The two powers of the field -/

/-- The power p - 2 of a number that is not zero modulo p is its inverse. -/
theorem power_isInverse {number : Nat} (isNotZero : ¬IsCongruent fieldPrime number 0) :
    IsCongruent fieldPrime (number ^ inverseExponent * number) 1 :=
  power_isInverse_of_prime fieldPrime_isPrime (by decide) isNotZero

/-- When a number has a square root modulo p, its power (p + 1) / 4 is one. -/
theorem power_isSquareRoot {number root : Nat} (isRoot : IsCongruent fieldPrime (root ^ 2) number) :
    IsCongruent fieldPrime ((number ^ squareRootExponent) ^ 2) number :=
  power_isSquareRoot_of_prime fieldPrime_isPrime (by decide) isRoot

end P521Schnorr
