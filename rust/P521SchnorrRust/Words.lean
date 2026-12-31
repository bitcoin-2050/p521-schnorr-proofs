/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.CarryPass
public import P521SchnorrRust.Translation.Funs

/-!
# Words as whole numbers

What the proofs about the field share: the arrays of nine words read as lists of numbers, the masks and
the shifts read as rests and quotients, and the constants of the crate.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The words of an array, as whole numbers. -/
def numbersOf {kind : UScalarTy} {length : Usize} (words : Array (UScalar kind) length) : List Nat :=
  words.val.map (·.val)

/-- The limbs of an element, as whole numbers. -/
def limbsOf (element : field.FieldElement) : List Nat := numbersOf element.limbs

/-- The number at a place of an array. -/
theorem numbersOf_getElem! {kind : UScalarTy} (words : Array (UScalar kind) 9#usize) (place : Nat)
    (isPlace : place < 9) :
    (numbersOf words)[place]! = (words.val[place]!).val := by
  have hasNine : words.val.length = 9 := by scalar_tac
  simp [numbersOf, isPlace, hasNine]

/-- A word read with its bound is the word read without it. -/
theorem getElem_eq_getElem! {kind : UScalarTy} (words : Array (UScalar kind) 9#usize) (place : Nat)
    (isPlace : place < words.val.length) : words.val[place] = words.val[place]! :=
  (getElem!_pos words.val place isPlace).symm

/-- The word at a place of an array of any length, once another one is written. -/
theorem setWord_getElem! {kind : UScalarTy} {length : Usize} (words : Array (UScalar kind) length)
    (written : Usize) (word : UScalar kind) (place : Nat) (isWritten : written.val < length.val) :
    (words.set written word).val[place]! = if place = written.val then word else words.val[place]! := by
  have hasLength : words.val.length = length.val := words.property
  split
  · simp_all
  · simp_all

/-- The word at a place, once another one is written. -/
theorem set_getElem! {kind : UScalarTy} (words : Array (UScalar kind) 9#usize) (written : Usize)
    (word : UScalar kind) (place : Nat)
    (isWritten : written.val < 9) :
    (words.set written word).val[place]! = if place = written.val then word else words.val[place]! :=
  setWord_getElem! words written word place isWritten

/-- Nine words known place by place. -/
theorem numbersOf_eq_map {kind : UScalarTy} {words : Array (UScalar kind) 9#usize} {numberAt : Nat → Nat}
    (isKnown : ∀ place : Nat, place < 9 → (words.val[place]!).val = numberAt place) :
    numbersOf words = (List.range 9).map numberAt := by
  have hasNine : words.val.length = 9 := by scalar_tac
  apply List.ext_getElem
  · simp [numbersOf, hasNine]
  · intro place isPlace _
    have isBelowNine : place < 9 := by simpa [numbersOf, hasNine] using isPlace
    rw [← getElem!_pos, numbersOf_getElem! words place isBelowNine, isKnown place isBelowNine]
    simp

/-! ## Masks and shifts as rests and quotients -/

theorem and_mask_val {word mask : U64} {bits : Nat} (isMask : mask.val = 2 ^ bits - 1) :
    (word &&& mask).val = word.val % 2 ^ bits := by
  rw [UScalar.val_and, isMask, Nat.and_two_pow_sub_one_eq_mod]

/-- What a limb keeps and what it receives fit in a word, whatever the sums. -/
theorem rest_and_carry_fit (kept given : U64) (keptBits givenBits : Nat)
    (keptIsLimb : keptBits ≤ 58) (givenIsLimb : 57 ≤ givenBits) :
    kept.val % 2 ^ keptBits + given.val / 2 ^ givenBits ≤ U64.max := by
  have keptFits : kept.val % 2 ^ keptBits < 2 ^ 58 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) keptIsLimb)
  have givenFits : given.val / 2 ^ givenBits ≤ given.val := Nat.div_le_self _ _
  have carryFits : given.val / 2 ^ givenBits ≤ given.val / 2 ^ 57 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) givenIsLimb) (by decide)
  scalar_tac

/-! ## The constants -/

@[step]
theorem limbMask_spec : limb_layout.LIMB_MASK ⦃ mask => mask.val = 2 ^ 58 - 1 ⦄ := by
  unfold limb_layout.LIMB_MASK limb_layout.LIMB_BITS
  step*

@[step]
theorem topLimbMask_spec : limb_layout.TOP_LIMB_MASK ⦃ mask => mask.val = 2 ^ 57 - 1 ⦄ := by
  unfold limb_layout.TOP_LIMB_MASK limb_layout.TOP_LIMB_BITS
  step*

@[step]
theorem topLimb_spec : limb_layout.TOP_LIMB ⦃ place => place.val = 8 ⦄ := by
  unfold limb_layout.TOP_LIMB limb_layout.LIMB_COUNT
  step*

end P521Schnorr.Rust
