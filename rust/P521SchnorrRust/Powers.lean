/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Aeneas
public import P521Schnorr.Arithmetic

/-!
# Powers modulo p

How the exponents add and multiply along a chain of squares and products. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

/-- A tight element is its own first power. -/
theorem isFieldPower_one {element : List Nat} (isTight : IsTight element) :
    IsFieldPower 1 element element := by
  rw [IsFieldPower, Nat.pow_one]
  exact ⟨isTight, rfl⟩

/-- The product of two powers of an element adds their exponents. -/
theorem IsFieldProduct.isFieldPower {firstExponent secondExponent : Nat}
    {element first second result : List Nat}
    (isProduct : IsFieldProduct first second result) (isFirst : IsFieldPower firstExponent element first)
    (isSecond : IsFieldPower secondExponent element second) :
    IsFieldPower (firstExponent + secondExponent) element result := by
  refine ⟨isProduct.1, isProduct.2.trans ?_⟩
  rw [Nat.pow_add]
  exact Nat.ModEq.mul isFirst.2 isSecond.2

/-- The power of a power multiplies their exponents. -/
theorem IsFieldPower.power {firstExponent secondExponent : Nat} {element first result : List Nat}
    (isSecond : IsFieldPower secondExponent first result) (isFirst : IsFieldPower firstExponent element first) :
    IsFieldPower (firstExponent * secondExponent) element result := by
  refine ⟨isSecond.1, isSecond.2.trans ?_⟩
  rw [Nat.pow_mul]
  exact Nat.ModEq.pow secondExponent isFirst.2

/-- A run of ones, moved up by its length and joined to itself, is twice as long. -/
theorem run_of_ones_doubles (length : Nat) :
    (2 ^ length - 1) * 2 ^ length + (2 ^ length - 1) = 2 ^ (length * 2) - 1 := by
  obtain ⟨before, isNext⟩ : ∃ before, 2 ^ length = before + 1 :=
    Nat.exists_eq_add_one.mpr (Nat.two_pow_pos length)
  rw [Nat.pow_mul, isNext, Nat.add_sub_cancel]
  have isSquare : (before + 1) ^ 2 = before * (before + 1) + before + 1 := by ring
  rw [isSquare, Nat.add_sub_cancel]

end P521Schnorr
