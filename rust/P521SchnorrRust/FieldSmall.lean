/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.FieldAdd

/-!
# The subtraction, the double and the small multiples of the field in Rust

`FieldElement::sub`, `negate`, `double` and `mul_small` of src/field.rs, as Aeneas translated them. They
end with the same carry pass as the addition.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The carry pass, from the sums place by place -/

/-- An array of nine words has nine numbers. -/
theorem numbersOf_length (words : Array U64 9#usize) : (numbersOf words).length = 9 := by
  have hasNine : words.val.length = 9 := by scalar_tac
  simp [numbersOf, hasNine]

/-- An element made by the carry pass is tight, and congruent to the number that the sums stand for. -/
theorem carried_isTight_and_congruent {sums : Array U64 9#usize} {element : field.FieldElement}
    (isCarried : limbsOf element = carriedLimbs (numbersOf sums)) :
    IsTight (limbsOf element) ∧
      IsCongruent fieldPrime (limbsValue (limbsOf element)) (limbsValue (numbersOf sums)) := by
  have hasNine : (numbersOf sums).length = limbCount := by rw [numbersOf_length, limbCount]
  have wordsFit : ∀ sum ∈ numbersOf sums, sum < 2 ^ 64 := by
    intro sum isSum
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isSum
    scalar_tac
  rw [isCarried]
  exact ⟨carriedLimbs_tight hasNine wordsFit, carriedLimbs_congruent hasNine⟩

/-- The nine numbers of an element whose words are read place by place. -/
theorem limbsOf_getElem! (element : field.FieldElement) (place : Nat) (isPlace : place < 9) :
    (limbsOf element)[place]! = (element.limbs.val[place]!).val :=
  numbersOf_getElem! _ _ isPlace

/-- The top limb of a tight element. -/
theorem tightTopWord_fits {element : field.FieldElement} (isTight : IsTight (limbsOf element)) :
    (element.limbs.val[8]!).val < 2 ^ 58 := by
  obtain ⟨hasNine, limbsFit⟩ := isTight
  have isInList : 8 < (limbsOf element).length := hasNine ▸ (by decide)
  have limbFits := limbsFit 8 isInList
  rwa [← getElem!_pos, limbsOf_getElem! _ _ (by decide)] at limbFits

/-! ## The double -/

/-- `double` never panics on a tight element, and gives twice this element modulo p, tight. -/
@[step]
theorem double_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.double element
      ⦃ result => IsFieldMultiple 2 (limbsOf element) (limbsOf result) ⦄ := by
  unfold field.FieldElement.double
  step as ⟨result, isSum⟩
  rw [IsFieldMultiple, Nat.two_mul]
  exact isSum

/-! ## The multiples by a small number -/

@[step]
theorem mulSmallLoop_spec (element : field.FieldElement) (factor : U64)
    (productsFit : ∀ place : Nat, place < 9 → (element.limbs.val[place]!).val * factor.val < 2 ^ 64) :
    field.FieldElement.mul_small_loop element factor (Array.repeat 9#usize 0#u64) 0#usize
      ⦃ (sums : Array U64 9#usize) => ∀ place : Nat, place < 9 →
        (sums.val[place]!).val = (element.limbs.val[place]!).val * factor.val ⦄ := by
  unfold field.FieldElement.mul_small_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 9 - place.val)
    (inv := fun ((sums, place) : Array U64 9#usize × Usize) =>
      place.val ≤ 9 ∧ ∀ below : Nat, below < place.val →
      (sums.val[below]!).val = (element.limbs.val[below]!).val * factor.val)
  · intro (sums, place) invariant
    unfold field.FieldElement.mul_small_loop.body limb_layout.LIMB_COUNT
    simp only at *
    step*
    · have productFits := productsFit place.val (by scalar_tac)
      rw [getElem_eq_getElem!] at i1_post
      rw [i1_post]
      scalar_tac
    · rw [getElem_eq_getElem!] at i1_post
      refine ⟨by scalar_tac, fun below isBelow => ?_, by scalar_tac⟩
      rw [a_post, set_getElem! _ _ _ _ (by scalar_tac)]
      split
      · simp_all
      · exact invariant.2 below (by scalar_tac)
  · simp

/-- Nine limbs multiplied one by one stand for the multiple. -/
theorem limbsValue_multiples {limbs : List Nat} (hasNine : limbs.length = limbCount) (factor : Nat) :
    limbsValue ((List.range 9).map fun place => limbs[place]! * factor) = factor * limbsValue limbs := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, rfl⟩ := exists_nine_of_length hasNine
  change limbsValue [l0 * factor, l1 * factor, l2 * factor, l3 * factor, l4 * factor, l5 * factor,
    l6 * factor, l7 * factor, l8 * factor] = _
  simp only [limbsValue]
  ring

/-- `mul_small` never panics on a tight element and a factor of at most 16, the bound of its page, and
gives this multiple modulo p, tight. -/
@[step]
theorem mulSmall_spec (element : field.FieldElement) (factor : U64) (isTight : IsTight (limbsOf element))
    (isSmall : factor.val ≤ 16) :
    field.FieldElement.mul_small element factor
      ⦃ result => IsFieldMultiple factor.val (limbsOf element) (limbsOf result) ⦄ := by
  unfold field.FieldElement.mul_small
  have productsFit (place : Nat) (isPlace : place < 9) :
      (element.limbs.val[place]!).val * factor.val < 2 ^ 64 := by
    have limbFits := tightWord_fits isTight place isPlace
    calc (element.limbs.val[place]!).val * factor.val
        ≤ (element.limbs.val[place]!).val * 16 := Nat.mul_le_mul_left _ isSmall
      _ < 2 ^ 64 := by omega
  step as ⟨sums, areProducts⟩
  step as ⟨result, isCarried⟩
  have sumsAreKnown : numbersOf sums = (List.range 9).map fun place => (limbsOf element)[place]! * factor.val :=
    numbersOf_eq_map fun place isPlace => by rw [areProducts place isPlace, limbsOf_getElem! _ _ isPlace]
  obtain ⟨resultIsTight, isCongruent⟩ := carried_isTight_and_congruent isCarried
  rw [sumsAreKnown, limbsValue_multiples isTight.1] at isCongruent
  exact ⟨resultIsTight, isCongruent⟩

/-! ## The subtraction -/

@[step]
theorem fourPrimeLimb_spec : field.FOUR_P_LIMB ⦃ limb => limb.val = 2 ^ 60 - 4 ⦄ := by
  unfold field.FOUR_P_LIMB
  step*

@[step]
theorem fourPrimeTopLimb_spec : field.FOUR_P_TOP_LIMB ⦃ limb => limb.val = 2 ^ 59 - 4 ⦄ := by
  unfold field.FOUR_P_TOP_LIMB
  step*

@[step]
theorem subLoop_spec (left right : field.FieldElement)
    (leftFits : ∀ place : Nat, place < 9 → (left.limbs.val[place]!).val < 2 ^ 59)
    (rightFits : ∀ place : Nat, place < 9 → (right.limbs.val[place]!).val < 2 ^ 59) :
    field.FieldElement.sub_loop left right (Array.repeat 9#usize 0#u64) 0#usize
      ⦃ (keptLeft : field.FieldElement) (keptRight : field.FieldElement) (sums : Array U64 9#usize) =>
        keptLeft = left ∧ keptRight = right ∧ ∀ place : Nat, place < 8 →
          (sums.val[place]!).val + (right.limbs.val[place]!).val
            = (left.limbs.val[place]!).val + (2 ^ 60 - 4) ⦄ := by
  unfold field.FieldElement.sub_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 8 - place.val)
    (inv := fun ((sums, place) : Array U64 9#usize × Usize) =>
      place.val ≤ 8 ∧ ∀ below : Nat, below < place.val →
      (sums.val[below]!).val + (right.limbs.val[below]!).val
        = (left.limbs.val[below]!).val + (2 ^ 60 - 4))
  · intro (sums, place) invariant
    unfold field.FieldElement.sub_loop.body
    simp only at *
    have leftFitsHere := leftFits place.val
    have rightFitsHere := rightFits place.val
    step*
    · rw [getElem_eq_getElem!] at i2_post
      have limbFits := leftFitsHere (by scalar_tac)
      rw [i2_post, i3_post]
      scalar_tac
    · rw [getElem_eq_getElem!] at i5_post
      have limbFits := rightFitsHere (by scalar_tac)
      rw [i5_post, i4_post, i3_post]
      omega
    · have isHere : place.val < 8 := by scalar_tac
      have isRight : i5.val = (right.limbs.val[place.val]!).val := by rw [i5_post, getElem_eq_getElem!]
      have isLeft : i2.val = (left.limbs.val[place.val]!).val := by rw [i2_post, getElem_eq_getElem!]
      refine ⟨by scalar_tac, fun below isBelow => ?_, by scalar_tac⟩
      rw [a_post, set_getElem! _ _ _ _ (by omega)]
      split
      case isTrue isWritten =>
        rw [isWritten, ← isRight, ← isLeft, ← i3_post, ← i4_post, i6_post]
        exact Nat.sub_add_cancel i6_post1
      case isFalse isNotWritten => exact invariant.2 below (by omega)
  · simp

/-- Four times the prime, in nine limbs that no limb of a tight element exceeds. -/
def fourPrimeLimbs : List Nat := List.replicate 8 (2 ^ 60 - 4) ++ [2 ^ 59 - 4]

set_option exponentiation.threshold 600 in
theorem limbsValue_fourPrimeLimbs : limbsValue fourPrimeLimbs = 4 * fieldPrime := by decide

theorem fourPrimeLimbs_lower : ∀ place < 8, fourPrimeLimbs[place]! = 2 ^ 60 - 4 := by decide

theorem fourPrimeLimbs_top : fourPrimeLimbs[8]! = 2 ^ 59 - 4 := rfl

/-- Sums that give the left element back, once the right one is added, stand for the difference. -/
theorem limbsValue_differences {left right sums : List Nat} (leftHasNine : left.length = limbCount)
    (rightHasNine : right.length = limbCount) (sumsHaveNine : sums.length = limbCount)
    (areDifferences : ∀ place ∈ List.range 9,
      sums[place]! + right[place]! = left[place]! + fourPrimeLimbs[place]!) :
    limbsValue sums + limbsValue right = limbsValue left + 4 * fieldPrime := by
  rw [← limbsValue_sums sumsHaveNine rightHasNine, List.map_congr_left areDifferences,
    limbsValue_sums leftHasNine rfl, limbsValue_fourPrimeLimbs]

/-- `sub` never panics on tight elements, and gives their difference modulo p, tight. -/
@[step]
theorem sub_spec (left right : field.FieldElement) (leftIsTight : IsTight (limbsOf left))
    (rightIsTight : IsTight (limbsOf right)) :
    field.FieldElement.sub left right
      ⦃ result => IsFieldDifference (limbsOf left) (limbsOf right) (limbsOf result) ⦄ := by
  have leftTopFits := tightTopWord_fits leftIsTight
  have rightTopFits := tightTopWord_fits rightIsTight
  unfold field.FieldElement.sub
  step with subLoop_spec _ _ (tightWord_fits leftIsTight) (tightWord_fits rightIsTight)
    as ⟨keptLeft, keptRight, sums, isLeft, isRight, areDifferences⟩
  subst isLeft isRight
  step as ⟨top, isTop⟩
  step as ⟨leftTop, isLeftTop⟩
  step as ⟨fourPrimeTop, isFourPrimeTop⟩
  rw [getElem_eq_getElem!, isTop] at isLeftTop
  step as ⟨topSum, isTopSum⟩
  step as ⟨rightTop, isRightTop⟩
  rw [getElem_eq_getElem!, isTop] at isRightTop
  step as ⟨topDifference, isTopDifference⟩
  step as ⟨written, isWritten⟩
  step as ⟨result, isCarried⟩
  have writtenDifferences : ∀ place ∈ List.range 9, (numbersOf written)[place]! + (limbsOf keptRight)[place]!
      = (limbsOf keptLeft)[place]! + fourPrimeLimbs[place]! := by
    intro place isInRange
    have isPlace : place < 9 := List.mem_range.mp isInRange
    rw [numbersOf_getElem! _ _ isPlace, limbsOf_getElem! _ _ isPlace, limbsOf_getElem! _ _ isPlace,
      isWritten, set_getElem! _ _ _ _ (by omega), isTop]
    split
    case isTrue isTopPlace =>
      subst isTopPlace
      rw [fourPrimeLimbs_top, ← isRightTop, ← isLeftTop, isTopDifference, isTopSum, isFourPrimeTop]
      omega
    case isFalse isLowerPlace =>
      have isBelowTop : place < 8 := by omega
      rw [fourPrimeLimbs_lower place isBelowTop]
      exact areDifferences place isBelowTop
  have hasNine : (numbersOf written).length = limbCount := by rw [numbersOf_length, limbCount]
  have isDifference := limbsValue_differences leftIsTight.1 rightIsTight.1 hasNine writtenDifferences
  obtain ⟨resultIsTight, isCongruent⟩ := carried_isTight_and_congruent isCarried
  refine ⟨resultIsTight, (Nat.ModEq.add_right _ isCongruent).trans ?_⟩
  rw [isDifference]
  exact Nat.add_mul_mod_self_right _ _ _

/-! ## The opposite -/

/-- The constant `ZERO`. -/
theorem limbsOf_zero : limbsOf field.FieldElement.ZERO = List.replicate 9 0 := by
  unfold field.FieldElement.ZERO
  rfl

/-- `negate` never panics on a tight element, and gives its opposite modulo p, tight. -/
@[step]
theorem negate_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.negate element
      ⦃ result => IsFieldDifference (List.replicate 9 0) (limbsOf element) (limbsOf result) ⦄ := by
  unfold field.FieldElement.negate
  have zeroIsTight : IsTight (limbsOf field.FieldElement.ZERO) := by
    rw [limbsOf_zero, IsTight]
    decide
  step as ⟨result, isDifference⟩
  rwa [limbsOf_zero] at isDifference

end P521Schnorr.Rust
