/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import P521Schnorr.Arithmetic

/-!
# The carry pass of the field

Nine sums, each below 2^64, become nine tight limbs of the same number modulo p: every limb keeps its low
bits and gives the rest to the next one, and the top limb gives its rest to the lowest, since 2^521 is 1
modulo p. This file speaks of whole numbers only; the code comes in `FieldAdd.lean`.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-- Bits that the top limb keeps: 521 - 8 * 58. -/
def topLimbBits : Nat := 57

/-- The limb that the carry pass writes at each place. -/
def carriedLimb (sums : List Nat) (place : Nat) : Nat :=
  if place = 0 then sums[0]! % 2 ^ limbBits + sums[8]! / 2 ^ topLimbBits
  else if place = 8 then sums[8]! % 2 ^ topLimbBits + sums[7]! / 2 ^ limbBits
  else sums[place]! % 2 ^ limbBits + sums[place - 1]! / 2 ^ limbBits

/-- The nine limbs that the carry pass writes. -/
def carriedLimbs (sums : List Nat) : List Nat := (List.range limbCount).map (carriedLimb sums)

/-- A list of nine numbers, number by number. -/
theorem exists_nine_of_length {numbers : List Nat} (hasNine : numbers.length = limbCount) :
    ∃ n0 n1 n2 n3 n4 n5 n6 n7 n8, numbers = [n0, n1, n2, n3, n4, n5, n6, n7, n8] := by
  rcases numbers with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ |
    ⟨n8, _ | ⟨n9, others⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [limbCount] at hasNine
  exact ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, rfl⟩

/-- Each sum is `quotient * 2^58 + rest` (2^57 for the top one). Moving every quotient to the next limb,
and the top one to the lowest limb, takes away the top quotient times p. -/
theorem moved_quotients_value (r0 r1 r2 r3 r4 r5 r6 r7 r8 q0 q1 q2 q3 q4 q5 q6 q7 q8 : Nat) :
    limbsValue [r0 + q8, r1 + q0, r2 + q1, r3 + q2, r4 + q3, r5 + q4, r6 + q5, r7 + q6, r8 + q7]
        + q8 * fieldPrime
      = limbsValue [2 ^ limbBits * q0 + r0, 2 ^ limbBits * q1 + r1, 2 ^ limbBits * q2 + r2,
          2 ^ limbBits * q3 + r3, 2 ^ limbBits * q4 + r4, 2 ^ limbBits * q5 + r5,
          2 ^ limbBits * q6 + r6, 2 ^ limbBits * q7 + r7, 2 ^ topLimbBits * q8 + r8] := by
  have foldedPower : 2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits *
      (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * 2 ^ topLimbBits))))))) = fieldPrime + 1 := by
    decide
  simp only [limbsValue]
  linear_combination q8 * foldedPower.symm

/-- The carry pass takes away a multiple of p, and nothing else. -/
theorem limbsValue_carriedLimbs {sums : List Nat} (hasNine : sums.length = limbCount) :
    limbsValue (carriedLimbs sums) + sums[8]! / 2 ^ topLimbBits * fieldPrime = limbsValue sums := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, rfl⟩ := exists_nine_of_length hasNine
  have moved := moved_quotients_value (s0 % 2 ^ limbBits) (s1 % 2 ^ limbBits) (s2 % 2 ^ limbBits)
    (s3 % 2 ^ limbBits) (s4 % 2 ^ limbBits) (s5 % 2 ^ limbBits) (s6 % 2 ^ limbBits)
    (s7 % 2 ^ limbBits) (s8 % 2 ^ topLimbBits) (s0 / 2 ^ limbBits) (s1 / 2 ^ limbBits)
    (s2 / 2 ^ limbBits) (s3 / 2 ^ limbBits) (s4 / 2 ^ limbBits) (s5 / 2 ^ limbBits)
    (s6 / 2 ^ limbBits) (s7 / 2 ^ limbBits) (s8 / 2 ^ topLimbBits)
  simp only [Nat.div_add_mod] at moved
  exact moved

/-- The number is the same modulo p. -/
theorem carriedLimbs_congruent {sums : List Nat} (hasNine : sums.length = limbCount) :
    IsCongruent fieldPrime (limbsValue (carriedLimbs sums)) (limbsValue sums) := by
  rw [IsCongruent, ← limbsValue_carriedLimbs hasNine, Nat.add_mul_mod_self_right]

/-- The limbs are tight, whatever the 64-bit sums. -/
theorem carriedLimbs_tight {sums : List Nat} (hasNine : sums.length = limbCount)
    (sumsFit : ∀ sum ∈ sums, sum < 2 ^ 64) : IsTight (carriedLimbs sums) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, rfl⟩ := exists_nine_of_length hasNine
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at sumsFit
  refine ⟨by simp [carriedLimbs], fun place isPlace => ?_⟩
  simp only [carriedLimbs, List.length_map, List.length_range, limbCount] at isPlace
  simp only [carriedLimbs, List.getElem_map, List.getElem_range]
  match place, isPlace with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
    simp [carriedLimb, tightBound, limbCount, limbBits, topLimbBits]
    omega

end P521Schnorr
