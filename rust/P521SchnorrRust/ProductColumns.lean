/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import P521Schnorr.Arithmetic

/-!
# The nine columns of a product

The product of two elements is 81 products of limbs. The product of the limbs i and j weighs
2^(58 (i + j)). From i + j = 9 on, it goes back to the column i + j - 9 with a factor 2, since 2^522 is 2
modulo p. This file speaks of whole numbers only; the code comes in `FieldMul.lean`.
-/

@[expose] public section

namespace P521Schnorr

set_option exponentiation.threshold 600

/-- The weight of a tenth limb: 2 modulo p. -/
theorem weight_of_tenth_limb :
    2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits *
      (2 ^ limbBits * (2 ^ limbBits * 2 ^ limbBits))))))) = 2 * fieldPrime + 2 := by
  decide

/-- The nine columns of the product of two numbers of nine limbs. The limbs of the right operand that
fold are taken twice. -/
def productColumns (left right : List Nat) : List Nat :=
  match left, right with
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8], [r0, r1, r2, r3, r4, r5, r6, r7, r8] =>
    [ l0 * r0 + l1 * (2 * r8) + l2 * (2 * r7) + l3 * (2 * r6) + l4 * (2 * r5) + l5 * (2 * r4)
        + l6 * (2 * r3) + l7 * (2 * r2) + l8 * (2 * r1),
      l0 * r1 + l1 * r0 + l2 * (2 * r8) + l3 * (2 * r7) + l4 * (2 * r6) + l5 * (2 * r5)
        + l6 * (2 * r4) + l7 * (2 * r3) + l8 * (2 * r2),
      l0 * r2 + l1 * r1 + l2 * r0 + l3 * (2 * r8) + l4 * (2 * r7) + l5 * (2 * r6)
        + l6 * (2 * r5) + l7 * (2 * r4) + l8 * (2 * r3),
      l0 * r3 + l1 * r2 + l2 * r1 + l3 * r0 + l4 * (2 * r8) + l5 * (2 * r7)
        + l6 * (2 * r6) + l7 * (2 * r5) + l8 * (2 * r4),
      l0 * r4 + l1 * r3 + l2 * r2 + l3 * r1 + l4 * r0 + l5 * (2 * r8)
        + l6 * (2 * r7) + l7 * (2 * r6) + l8 * (2 * r5),
      l0 * r5 + l1 * r4 + l2 * r3 + l3 * r2 + l4 * r1 + l5 * r0
        + l6 * (2 * r8) + l7 * (2 * r7) + l8 * (2 * r6),
      l0 * r6 + l1 * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * r1
        + l6 * r0 + l7 * (2 * r8) + l8 * (2 * r7),
      l0 * r7 + l1 * r6 + l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2
        + l6 * r1 + l7 * r0 + l8 * (2 * r8),
      l0 * r8 + l1 * r7 + l2 * r6 + l3 * r5 + l4 * r4 + l5 * r3
        + l6 * r2 + l7 * r1 + l8 * r0 ]
  | _, _ => []

/-- What the fold takes away from the product, counted in 2p: the part of the product that weighs
2^522 and more. -/
def foldedPart (left right : List Nat) : Nat :=
  match left, right with
  | [_, l1, l2, l3, l4, l5, l6, l7, l8], [_, r1, r2, r3, r4, r5, r6, r7, r8] =>
    limbsValue
      [ l1 * r8 + l2 * r7 + l3 * r6 + l4 * r5 + l5 * r4 + l6 * r3 + l7 * r2 + l8 * r1,
        l2 * r8 + l3 * r7 + l4 * r6 + l5 * r5 + l6 * r4 + l7 * r3 + l8 * r2,
        l3 * r8 + l4 * r7 + l5 * r6 + l6 * r5 + l7 * r4 + l8 * r3,
        l4 * r8 + l5 * r7 + l6 * r6 + l7 * r5 + l8 * r4,
        l5 * r8 + l6 * r7 + l7 * r6 + l8 * r5,
        l6 * r8 + l7 * r7 + l8 * r6,
        l7 * r8 + l8 * r7,
        l8 * r8 ]
  | _, _ => 0

/-- The columns and the product differ by a multiple of p. -/
theorem limbsValue_productColumns (l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat) :
    let left := [l0, l1, l2, l3, l4, l5, l6, l7, l8]
    let right := [r0, r1, r2, r3, r4, r5, r6, r7, r8]
    limbsValue (productColumns left right) + 2 * foldedPart left right * fieldPrime
      = limbsValue left * limbsValue right := by
  have tenthLimb := weight_of_tenth_limb
  simp only [productColumns, foldedPart, limbsValue]
  generalize 2 ^ limbBits = radix at tenthLimb ⊢
  generalize fieldPrime = prime at tenthLimb ⊢
  linear_combination (l1 * r8 + l2 * r7 + l3 * r6 + l4 * r5 + l5 * r4 + l6 * r3 + l7 * r2 + l8 * r1
    + radix * (l2 * r8 + l3 * r7 + l4 * r6 + l5 * r5 + l6 * r4 + l7 * r3 + l8 * r2
    + radix * (l3 * r8 + l4 * r7 + l5 * r6 + l6 * r5 + l7 * r4 + l8 * r3
    + radix * (l4 * r8 + l5 * r7 + l6 * r6 + l7 * r5 + l8 * r4
    + radix * (l5 * r8 + l6 * r7 + l7 * r6 + l8 * r5
    + radix * (l6 * r8 + l7 * r7 + l8 * r6
    + radix * (l7 * r8 + l8 * r7
    + radix * (l8 * r8)))))))) * tenthLimb.symm

end P521Schnorr
