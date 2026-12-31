/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Words

/-!
# The addition of the field in Rust

`FieldElement::add` of src/field.rs, as Aeneas translated it, against the statement `IsFieldSum`. A result
`ok` also says that the function does not panic: no overflow, no index out of bounds.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The loop of the sums -/

@[step]
theorem addLoop_spec (left right : field.FieldElement)
    (sumsFit : ∀ place : Nat, place < 9 →
      (left.limbs.val[place]!).val + (right.limbs.val[place]!).val < 2 ^ 64) :
    field.FieldElement.add_loop left right (Array.repeat 9#usize 0#u64) 0#usize
      ⦃ (sums : Array U64 9#usize) => ∀ place : Nat, place < 9 →
        (sums.val[place]!).val = (left.limbs.val[place]!).val + (right.limbs.val[place]!).val ⦄ := by
  unfold field.FieldElement.add_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 9 - place.val)
    (inv := fun ((sums, place) : Array U64 9#usize × Usize) =>
      place.val ≤ 9 ∧ ∀ below : Nat, below < place.val →
      (sums.val[below]!).val = (left.limbs.val[below]!).val + (right.limbs.val[below]!).val)
  · intro (sums, place) invariant
    unfold field.FieldElement.add_loop.body limb_layout.LIMB_COUNT
    simp only at *
    step*
    · have placeFits := sumsFit place.val (by scalar_tac)
      rw [getElem_eq_getElem!] at i1_post i2_post
      rw [i1_post, i2_post]
      scalar_tac
    · rw [getElem_eq_getElem!] at i1_post i2_post
      refine ⟨by scalar_tac, fun below isBelow => ?_, by scalar_tac⟩
      rw [a_post, set_getElem! _ _ _ _ (by scalar_tac)]
      split
      · simp_all
      · exact invariant.2 below (by scalar_tac)
  · simp

/-! ## The carry pass -/

@[step]
theorem fromSumsLoop_spec (mask : U64) (top : Usize) (sums limbs : Array U64 9#usize)
    (isMask : mask.val = 2 ^ 58 - 1) (isTop : top.val = 8) :
    field.FieldElement.from_sums_loop mask top sums limbs 1#usize
      ⦃ (carried : Array U64 9#usize) =>
        (carried.val[0]!).val = (limbs.val[0]!).val ∧
        ∀ place : Nat, 1 ≤ place → place < 8 →
          (carried.val[place]!).val = carriedLimb (numbersOf sums) place ⦄ := by
  unfold field.FieldElement.from_sums_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 8 - place.val)
    (inv := fun ((carried, place) : Array U64 9#usize × Usize) =>
      1 ≤ place.val ∧ place.val ≤ 8 ∧ (carried.val[0]!).val = (limbs.val[0]!).val ∧
      ∀ below : Nat, 1 ≤ below → below < place.val →
        (carried.val[below]!).val = carriedLimb (numbersOf sums) below)
  · intro (carried, place) invariant
    obtain ⟨isAboveLowest, isAtMostTop, lowestIsKept, areCarried⟩ := invariant
    unfold field.FieldElement.from_sums_loop.body limb_layout.LIMB_BITS
    simp only at *
    step*
    · rw [i4_post, i7_post, and_mask_val isMask, Nat.shiftRight_eq_div_pow]
      exact rest_and_carry_fit _ _ _ _ (by decide) (by decide)
    · have isPlace : place.val < 8 := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, fun below isAbove isBelow => ?_, by scalar_tac⟩
      · rw [a_post, set_getElem! _ _ _ _ (by scalar_tac), ite_eq_right (by scalar_tac), lowestIsKept]
      · rw [a_post, set_getElem! _ _ _ _ (by scalar_tac)]
        split
        case isTrue isWritten =>
          rw [i8_post, i4_post, i7_post, and_mask_val isMask, Nat.shiftRight_eq_div_pow, i3_post,
            i6_post, getElem_eq_getElem!, getElem_eq_getElem!, isWritten, carriedLimb,
            ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), numbersOf_getElem! _ _ (by scalar_tac),
            numbersOf_getElem! _ _ (by scalar_tac), i5_post, limbBits]
        case isFalse isNotWritten => exact areCarried below isAbove (by scalar_tac)
  · simp
    omega

/-- `from_sums` is the carry pass, for every nine words. -/
@[step]
theorem fromSums_spec (sums : Array U64 9#usize) :
    field.FieldElement.from_sums sums ⦃ element => limbsOf element = carriedLimbs (numbersOf sums) ⦄ := by
  unfold field.FieldElement.from_sums limb_layout.TOP_LIMB_BITS limb_layout.LIMB_BITS
  step*
  · rw [i2_post, i5_post, and_mask_val i1_post, Nat.shiftRight_eq_div_pow]
    exact rest_and_carry_fit _ _ _ _ (by decide) (by decide)
  · rw [i9_post, i12_post, and_mask_val i8_post, Nat.shiftRight_eq_div_pow]
    exact rest_and_carry_fit _ _ _ _ (by decide) (by decide)
  · refine numbersOf_eq_map fun place isPlace => ?_
    simp only
    rw [limbs2_post, set_getElem! _ _ _ _ (by scalar_tac), i3_post]
    split
    case isTrue isTop =>
      rw [i13_post, i9_post, i12_post, and_mask_val i8_post, Nat.shiftRight_eq_div_pow, i7_post,
        i11_post, getElem_eq_getElem!, getElem_eq_getElem!, isTop, i10_post, i3_post, carriedLimb,
        ite_eq_right (by decide), ite_eq_left rfl, numbersOf_getElem! _ _ (by decide),
        numbersOf_getElem! _ _ (by decide), topLimbBits, limbBits]
    case isFalse isNotTop =>
      rcases Nat.eq_zero_or_pos place with isLowest | isAbove
      · rw [isLowest, limbs1_post, a_post, set_getElem! _ _ _ _ (by decide), ite_eq_left (by simp), i6_post,
          i2_post, i5_post, and_mask_val i1_post, Nat.shiftRight_eq_div_pow, i_post, i4_post,
          getElem_eq_getElem!, getElem_eq_getElem!, i3_post, carriedLimb, ite_eq_left rfl,
          numbersOf_getElem! _ _ (by decide), numbersOf_getElem! _ _ (by decide), topLimbBits, limbBits]
      · exact limbs1_post1 place isAbove (by omega)

/-! ## The addition -/

/-- What the bounds of a tight element say of its words. -/
theorem tightWord_fits {element : field.FieldElement} (isTight : IsTight (limbsOf element)) (place : Nat)
    (isPlace : place < 9) : (element.limbs.val[place]!).val < 2 ^ 59 := by
  obtain ⟨hasNine, limbsFit⟩ := isTight
  have isInList : place < (limbsOf element).length := hasNine ▸ isPlace
  have limbFits := limbsFit place isInList
  rw [← getElem!_pos, limbsOf, numbersOf_getElem! _ _ isPlace] at limbFits
  have boundFits : tightBound place ≤ 2 ^ 59 := by unfold tightBound; split <;> decide
  exact Nat.lt_of_lt_of_le limbFits boundFits

/-- The sums stand for the sum. -/
theorem limbsValue_sums {left right : List Nat} (leftHasNine : left.length = limbCount)
    (rightHasNine : right.length = limbCount) :
    limbsValue ((List.range 9).map fun place => left[place]! + right[place]!)
      = limbsValue left + limbsValue right := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, rfl⟩ := exists_nine_of_length leftHasNine
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, rfl⟩ := exists_nine_of_length rightHasNine
  change limbsValue [l0 + r0, l1 + r1, l2 + r2, l3 + r3, l4 + r4, l5 + r5, l6 + r6, l7 + r7, l8 + r8] = _
  simp only [limbsValue]
  ring

/-- `add` never panics on tight elements, and gives their sum modulo p, tight. -/
@[step]
theorem add_spec (left right : field.FieldElement) (leftIsTight : IsTight (limbsOf left))
    (rightIsTight : IsTight (limbsOf right)) :
    field.FieldElement.add left right
      ⦃ result => IsFieldSum (limbsOf left) (limbsOf right) (limbsOf result) ⦄ := by
  unfold field.FieldElement.add
  have sumsFit (place : Nat) (isPlace : place < 9) :
      (left.limbs.val[place]!).val + (right.limbs.val[place]!).val < 2 ^ 64 := by
    have leftFits := tightWord_fits leftIsTight place isPlace
    have rightFits := tightWord_fits rightIsTight place isPlace
    omega
  step*
  have sumsAreKnown : numbersOf sums1
      = (List.range 9).map fun place => (limbsOf left)[place]! + (limbsOf right)[place]! := by
    refine numbersOf_eq_map fun place isPlace => ?_
    rw [sums1_post place isPlace, limbsOf, limbsOf, numbersOf_getElem! _ _ isPlace,
      numbersOf_getElem! _ _ isPlace]
  have hasNine : (numbersOf sums1).length = limbCount := by simp [sumsAreKnown, limbCount]
  have wordsFit : ∀ sum ∈ numbersOf sums1, sum < 2 ^ 64 := by
    intro sum isSum
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isSum
    scalar_tac
  have valueIsSum := limbsValue_sums leftIsTight.1 rightIsTight.1
  rw [← sumsAreKnown] at valueIsSum
  rw [IsFieldSum, result_post, ← valueIsSum]
  exact ⟨carriedLimbs_tight hasNine wordsFit, carriedLimbs_congruent hasNine⟩

end P521Schnorr.Rust
