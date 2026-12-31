/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.FieldSquare
public import P521SchnorrRust.Powers
public import P521SchnorrRust.Prime

/-!
# The powers of the field in Rust

`FieldElement::square_repeatedly` and `invert` of src/field.rs, as Aeneas translated them. The code of
`invert` computes the power p - 2 of the element, which is its inverse because p is prime.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- `square_repeatedly` never panics on a tight element, and gives its power 2^count modulo p, tight. -/
@[step]
theorem squareRepeatedly_spec (element : field.FieldElement) (count : U32)
    (isTight : IsTight (limbsOf element)) :
    field.FieldElement.square_repeatedly element count
      ⦃ result => IsFieldPower (2 ^ count.val) (limbsOf element) (limbsOf result) ⦄ := by
  unfold field.FieldElement.square_repeatedly field.FieldElement.square_repeatedly_loop
  apply loop.spec_decr_nat
    (measure := fun (_, done) => count.val - done.val)
    (inv := fun ((running, done) : field.FieldElement × U32) =>
      done.val ≤ count.val ∧ IsFieldPower (2 ^ done.val) (limbsOf element) (limbsOf running))
  · intro (running, done) invariant
    obtain ⟨isAtMostCount, isPower⟩ := invariant
    unfold field.FieldElement.square_repeatedly_loop.body
    simp only at *
    have runningIsTight := isPower.1
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [i1_post, Nat.pow_succ]
    exact running1_post.power isPower
  · exact ⟨Nat.zero_le _, isFieldPower_one isTight⟩

/-! ## The inverse -/

set_option exponentiation.threshold 600 in
/-- The loop of the inverse doubles the run of ones, from 4 to 512. -/
@[step]
theorem invertLoop_spec (element fourOnes : field.FieldElement)
    (isFourOnes : IsFieldPower (2 ^ 4 - 1) (limbsOf element) (limbsOf fourOnes)) :
    field.FieldElement.invert_loop fourOnes 4#u32
      ⦃ longRun => IsFieldPower (2 ^ 512 - 1) (limbsOf element) (limbsOf longRun) ⦄ := by
  unfold field.FieldElement.invert_loop
  apply loop.spec_decr_nat
    (measure := fun (_, length) => 512 - length.val)
    (inv := fun ((longRun, length) : field.FieldElement × U32) =>
      (∃ doublings ≤ 7, length.val = 4 * 2 ^ doublings) ∧
        IsFieldPower (2 ^ length.val - 1) (limbsOf element) (limbsOf longRun))
  · intro (longRun, length) invariant
    unfold field.FieldElement.invert_loop.body
    simp only at *
    obtain ⟨⟨doublings, isAtMostSeven, isLength⟩, isRun⟩ := invariant
    have runIsTight := isRun.1
    split
    case isTrue isShort =>
      have isBelowEight : doublings < 7 := by
        by_contra isNotBelow
        have isSeven : doublings = 7 := by omega
        rw [isSeven] at isLength
        scalar_tac
      step as ⟨moved, isMoved⟩
      have movedIsTight := isMoved.1
      step as ⟨joined, isJoined⟩
      have isTwiceAsLong := isJoined.isFieldPower (isMoved.power isRun) isRun
      rw [run_of_ones_doubles] at isTwiceAsLong
      step as ⟨twiceLength, isTwice⟩
      have isNotZero : 0 < 2 ^ doublings := Nat.two_pow_pos doublings
      refine ⟨⟨doublings + 1, isBelowEight, ?_⟩, by rwa [isTwice], by scalar_tac⟩
      rw [isTwice, isLength, Nat.pow_succ, Nat.mul_assoc]
    case isFalse isLong =>
      have isWhole : length.val = 512 := by
        have isAtMostWhole : 2 ^ doublings ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) isAtMostSeven
        scalar_tac
      rw [WP.spec_ok]
      rwa [isWhole] at isRun
  · exact ⟨⟨0, by decide, rfl⟩, isFourOnes⟩

set_option exponentiation.threshold 600 in
/-- The exponent that the chain of `invert` reaches: 519 ones, a zero and a one. -/
theorem inverseExponent_eq : ((2 ^ 512 - 1) * 2 ^ 7 + 127) * 2 ^ 2 + 1 = inverseExponent := by decide

set_option exponentiation.threshold 600 in
/-- `invert` never panics on a tight element, and gives its power p - 2 modulo p, tight: the inverse of an
element that is not zero, and zero for zero. -/
@[step]
theorem invert_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.invert element
      ⦃ result => IsFieldPower inverseExponent (limbsOf element) (limbsOf result) ∧
        (¬IsCongruent fieldPrime (limbsValue (limbsOf element)) 0 →
          IsCongruent fieldPrime (limbsValue (limbsOf result) * limbsValue (limbsOf element)) 1) ⦄ := by
  have isOne := isFieldPower_one isTight
  unfold field.FieldElement.invert
  step as ⟨square, isSquare⟩
  have squareIsTight := isSquare.1
  step as ⟨twoOnes, isTwoOnes⟩
  have areTwo : IsFieldPower 3 (limbsOf element) (limbsOf twoOnes) := isTwoOnes.isFieldPower isSquare isOne
  have twoIsTight := areTwo.1
  step as ⟨twoMoved, isTwoMoved⟩
  have twoMovedIsTight := isTwoMoved.1
  step as ⟨threeOnes, isThreeOnes⟩
  have areThree : IsFieldPower 7 (limbsOf element) (limbsOf threeOnes) :=
    isThreeOnes.isFieldPower (isTwoMoved.power areTwo) isOne
  have threeIsTight := areThree.1
  step as ⟨twoMovedTwice, isTwoMovedTwice⟩
  have twoMovedTwiceIsTight := isTwoMovedTwice.1
  step as ⟨fourOnes, isFourOnes⟩
  have areFour : IsFieldPower (2 ^ 4 - 1) (limbsOf element) (limbsOf fourOnes) :=
    isFourOnes.isFieldPower (isTwoMovedTwice.power areTwo) areTwo
  have fourIsTight := areFour.1
  step as ⟨fourMoved, isFourMoved⟩
  have fourMovedIsTight := isFourMoved.1
  step as ⟨sevenOnes, isSevenOnes⟩
  have areSeven : IsFieldPower 127 (limbsOf element) (limbsOf sevenOnes) :=
    isSevenOnes.isFieldPower (isFourMoved.power areFour) areThree
  have sevenIsTight := areSeven.1
  step with invertLoop_spec element fourOnes areFour as ⟨longRun, isLongRun⟩
  have longIsTight := isLongRun.1
  step as ⟨longMoved, isLongMoved⟩
  have longMovedIsTight := isLongMoved.1
  step as ⟨allOnes, isAllOnes⟩
  have areAll := isAllOnes.isFieldPower (isLongMoved.power isLongRun) areSeven
  have allIsTight := areAll.1
  step as ⟨allMoved, isAllMoved⟩
  have allMovedIsTight := isAllMoved.1
  step as ⟨result, isResult⟩
  have isPower : IsFieldPower inverseExponent (limbsOf element) (limbsOf result) :=
    inverseExponent_eq ▸ isResult.isFieldPower (isAllMoved.power areAll) isOne
  exact ⟨isPower, fun isNotZero =>
    (Nat.ModEq.mul_right _ isPower.2).trans (power_isInverse isNotZero)⟩

end P521Schnorr.Rust
