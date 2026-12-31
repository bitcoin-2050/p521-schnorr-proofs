/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Words

/-!
# Choosing without a branch

The masks of src/constant_time.rs, as Aeneas translated them: a word of ones or a word of zeroes, and the
choice between two arrays that it makes. That the choice takes the same time either way is not said here.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The mask of an answer: ones for yes, zeroes for no. -/
def IsMaskOf (isYes : Prop) (mask : constant_time.Mask) : Prop :=
  (isYes → UScalar.bv (ty := .U64) mask = BitVec.allOnes 64) ∧
    (¬isYes → UScalar.bv (ty := .U64) mask = 0#64)

/-- The mask of a bit. -/
@[step]
theorem fromBit_spec (bit : U64) (isBit : bit.val ≤ 1) :
    constant_time.Mask.from_bit bit ⦃ mask => IsMaskOf (bit.val = 1) mask ⦄ := by
  unfold constant_time.Mask.from_bit core.hint.black_box core.num.U64.wrapping_neg
  simp only [bind_ok, WP.spec_ok, IsMaskOf]
  constructor
  · intro isOne
    have isOneWord : bit.bv = 1#64 := BitVec.eq_of_toNat_eq isOne
    rw [isOneWord]
    decide
  · intro isNotOne
    have isZeroWord : bit.bv = 0#64 := BitVec.eq_of_toNat_eq (by
      change bit.val = 0
      omega)
    rw [isZeroWord]
    decide

/-- The choice between two words. -/
@[step]
theorem selectWord_spec {isYes : Prop} [Decidable isYes] (mask : constant_time.Mask) (ifYes ifNo : U64)
    (isMask : IsMaskOf isYes mask) :
    constant_time.Mask.select mask ifYes ifNo ⦃ chosen => chosen = if isYes then ifYes else ifNo ⦄ := by
  unfold constant_time.Mask.select
  simp only [lift, bind_ok, WP.spec_ok]
  rw [U64.eq_equiv_bv_eq, UScalar.bv_xor, UScalar.bv_and, UScalar.bv_xor]
  split
  case isTrue holds =>
    rw [isMask.1 holds, BitVec.allOnes_and, BitVec.xor_comm ifYes.bv, ← BitVec.xor_assoc, BitVec.xor_self,
      BitVec.zero_xor]
  case isFalse fails =>
    rw [isMask.2 fails, BitVec.zero_and]
    exact BitVec.xor_zero

/-- Two arrays of nine words that agree at every place are one array. -/
theorem array_eq {left right : Array U64 9#usize}
    (agree : ∀ place : Nat, place < 9 → left.val[place]! = right.val[place]!) : left = right := by
  have leftHasNine : left.val.length = 9 := by scalar_tac
  have rightHasNine : right.val.length = 9 := by scalar_tac
  apply Std.Array.ext
  apply List.ext_getElem (by rw [leftHasNine, rightHasNine])
  intro place isInLeft isInRight
  rw [← getElem!_pos, ← getElem!_pos, agree place (by omega)]

/-- The choice between two arrays of nine words. -/
@[step]
theorem selectWords_spec {isYes : Prop} [Decidable isYes] (mask : constant_time.Mask)
    (ifYes ifNo : Array U64 9#usize) (isMask : IsMaskOf isYes mask) :
    constant_time.Mask.select_words mask ifYes ifNo
      ⦃ chosen => chosen = if isYes then ifYes else ifNo ⦄ := by
  unfold constant_time.Mask.select_words constant_time.Mask.select_words_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 9 - place.val)
    (inv := fun ((selected, place) : Array U64 9#usize × Usize) =>
      place.val ≤ 9 ∧ ∀ below : Nat, below < place.val →
        selected.val[below]! = (if isYes then ifYes else ifNo).val[below]!)
  · intro (selected, place) invariant
    unfold constant_time.Mask.select_words_loop.body
    simp only at *
    split
    case isTrue isInside =>
      have isPlace : place.val < 9 := by scalar_tac
      step as ⟨yes, isYesWord⟩
      step as ⟨no, isNoWord⟩
      step with selectWord_spec (isYes := isYes) mask yes no isMask as ⟨chosen, isChosen⟩
      step as ⟨written, isWritten⟩
      step as ⟨next, isNext⟩
      refine ⟨by scalar_tac, fun below isBelow => ?_, by scalar_tac⟩
      rw [isWritten, set_getElem! _ _ _ _ isPlace]
      split
      case isTrue isHere =>
        rw [isChosen, isYesWord, isNoWord, getElem_eq_getElem!, getElem_eq_getElem!, isHere]
        split <;> rfl
      case isFalse isNotHere => exact invariant.2 below (by omega)
    case isFalse isOutside =>
      rw [WP.spec_ok]
      exact array_eq fun below isBelow => invariant.2 below (by scalar_tac)
  · simp

end P521Schnorr.Rust
