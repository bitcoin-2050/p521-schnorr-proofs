/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module

/-!
# The arithmetic of the curve P-521

What the field and the scalars of the two libraries must compute. This file speaks of whole numbers and
of their rests only: it knows neither C nor Rust, and says nothing of how a result is found.

It imports nothing, so that another prover can read these statements without a library.

Source of the two moduli: SEC 2 v2.0 (Certicom Research, 2010), section 2.6.1.
-/

@[expose] public section

namespace P521Schnorr

/-- The prime p of the field of secp521r1. -/
def fieldPrime : Nat := 2 ^ 521 - 1

/-- The order n of its base point. -/
def groupOrder : Nat :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

/-- `left` and `right` are the same number modulo `modulus`. -/
def IsCongruent (modulus left right : Nat) : Prop := left % modulus = right % modulus

/-! ## Limbs -/

/-- Limbs of a number of 521 bits. -/
def limbCount : Nat := 9

/-- Bits of a limb. -/
def limbBits : Nat := 58

/-- The number that limbs stand for, the lowest limb first: the sum of `limb i * 2 ^ (58 * i)`. -/
def limbsValue : List Nat → Nat
  | [] => 0
  | limb :: higherLimbs => limb + 2 ^ limbBits * limbsValue higherLimbs

/-- The bound of the limbs of an element of the field at each place: 2^59, and 2^58 for the top one. -/
def tightBound (place : Nat) : Nat := if place = limbCount - 1 then 2 ^ 58 else 2 ^ 59

/-- Nine limbs within these bounds. Every function of the field takes such limbs and gives such limbs;
the number they stand for can be p or more. -/
def IsTight (limbs : List Nat) : Prop :=
  limbs.length = limbCount ∧ ∀ place, (h : place < limbs.length) → limbs[place] < tightBound place

/-- Nine limbs of at most 58 bits whose number is below a modulus: the only form of a value. -/
def IsReduced (modulus : Nat) (limbs : List Nat) : Prop :=
  limbs.length = limbCount ∧ (∀ limb ∈ limbs, limb < 2 ^ limbBits) ∧ limbsValue limbs < modulus

/-! ## The field: numbers modulo p

Each statement joins the value of the result and its form, the one the next function takes. -/

/-- `result = left + right`. -/
def IsFieldSum (left right result : List Nat) : Prop :=
  IsTight result ∧ IsCongruent fieldPrime (limbsValue result) (limbsValue left + limbsValue right)

/-- `result = left - right`, said without a negative number. -/
def IsFieldDifference (left right result : List Nat) : Prop :=
  IsTight result ∧ IsCongruent fieldPrime (limbsValue result + limbsValue right) (limbsValue left)

/-- `result = factor * element`. -/
def IsFieldMultiple (factor : Nat) (element result : List Nat) : Prop :=
  IsTight result ∧ IsCongruent fieldPrime (limbsValue result) (factor * limbsValue element)

/-- `result = left * right`. -/
def IsFieldProduct (left right result : List Nat) : Prop :=
  IsTight result ∧ IsCongruent fieldPrime (limbsValue result) (limbsValue left * limbsValue right)

/-- `result = element ^ exponent`: squares, the inverse and the square root are powers. -/
def IsFieldPower (exponent : Nat) (element result : List Nat) : Prop :=
  IsTight result ∧ IsCongruent fieldPrime (limbsValue result) (limbsValue element ^ exponent)

/-- The exponent of the inverse, by Fermat's little theorem. -/
def inverseExponent : Nat := fieldPrime - 2

/-- The exponent of the square root: p is 3 modulo 4. -/
def squareRootExponent : Nat := (fieldPrime + 1) / 4

/-- `result` is the only reduced form of `element`. -/
def IsCanonicalForm (element result : List Nat) : Prop :=
  IsReduced fieldPrime result ∧ IsCongruent fieldPrime (limbsValue result) (limbsValue element)

/-! ## The scalars: numbers modulo n, always reduced -/

/-- `result = left + right`. -/
def IsScalarSum (left right result : List Nat) : Prop :=
  IsReduced groupOrder result ∧
    IsCongruent groupOrder (limbsValue result) (limbsValue left + limbsValue right)

/-- `result = left * right`. -/
def IsScalarProduct (left right result : List Nat) : Prop :=
  IsReduced groupOrder result ∧
    IsCongruent groupOrder (limbsValue result) (limbsValue left * limbsValue right)

/-- `result = -scalar`, said without a negative number. -/
def IsScalarOpposite (scalar result : List Nat) : Prop :=
  IsReduced groupOrder result ∧ IsCongruent groupOrder (limbsValue result + limbsValue scalar) 0

/-- The number of a byte string, the first byte weighing the most. -/
def bigEndianValue (bytes : List Nat) : Nat :=
  bytes.foldl (fun value byte => 256 * value + byte) 0

/-- `limbs` is the number of a byte string modulo n. -/
def IsReductionOfBytes (bytes limbs : List Nat) : Prop :=
  IsReduced groupOrder limbs ∧ IsCongruent groupOrder (limbsValue limbs) (bigEndianValue bytes)

/-! ## Checks of this file

Facts about the definitions themselves, computed by the kernel, so that a typing mistake does not go
unseen. -/

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-- The factor of the fold of the scalars, 2^521 - n, has 259 bits, as the two libraries say. -/
theorem orderComplement_bits :
    2 ^ 258 ≤ 2 ^ 521 - groupOrder ∧ 2 ^ 521 - groupOrder < 2 ^ 259 := by
  decide

/-- p is 3 modulo 4, and the exponent of the square root is 2^519: 519 squarings. -/
theorem squareRootExponent_eq : fieldPrime % 4 = 3 ∧ squareRootExponent = 2 ^ 519 := by
  decide

/-- 2^521 is 1 modulo p: the bits of a number above bit 520 fold at no cost. -/
theorem two_pow_521 : IsCongruent fieldPrime (2 ^ 521) 1 := by
  unfold IsCongruent
  decide

/-- The limbs are read from the lowest. -/
theorem limbsValue_example : limbsValue [1, 2, 3] = 1 + 2 * 2 ^ 58 + 3 * 2 ^ 116 := by
  decide

/-- The bytes are read from the highest. -/
theorem bigEndianValue_example : bigEndianValue [1, 2, 3] = 0x010203 := by
  decide

/-- A tight number is below 2^523: at most a few times p. -/
theorem limbsValue_largest :
    limbsValue (List.replicate 8 (2 ^ 59 - 1) ++ [2 ^ 58 - 1]) < 2 ^ 523 := by
  decide

end P521Schnorr
