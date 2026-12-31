/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.FieldSmall

/-!
# Small elements, and limbs given as they are, in Rust

`from_small`, `ONE`, `from_tight_limbs` and `limbs` of src/field.rs, as Aeneas translated them.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

theorem tightBound_pos (place : Nat) : 0 < tightBound place := by
  unfold tightBound
  split <;> decide

/-- `from_small` never panics, and gives the tight element of a number of 32 bits. -/
@[step]
theorem fromSmall_spec (value : U32) :
    field.FieldElement.from_small value
      ⦃ element => IsTight (limbsOf element) ∧ limbsValue (limbsOf element) = value.val ⦄ := by
  unfold field.FieldElement.from_small
  step as ⟨wide, isWide⟩
  step as ⟨limbs, isLimbs⟩
  have wideValue : wide.val = value.val := by rw [isWide, U32.cast_U64_val_eq]
  have areKnown : numbersOf limbs = [wide.val, 0, 0, 0, 0, 0, 0, 0, 0] := by
    refine (numbersOf_eq_map (numberAt := fun place => if place = 0 then wide.val else 0)
      fun place isPlace => ?_).trans rfl
    rw [isLimbs, set_getElem! _ _ _ _ (by decide)]
    split
    case isTrue isLowest =>
      have isZero : place = 0 := isLowest
      rw [ite_eq_left isZero]
    case isFalse isHigher =>
      have isNotZero : place ≠ 0 := isHigher
      rw [ite_eq_right isNotZero]
      match place with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  have valueFits : value.val < 2 ^ 32 := by scalar_tac
  change IsTight (numbersOf limbs) ∧ limbsValue (numbersOf limbs) = value.val
  rw [areKnown, wideValue]
  refine ⟨⟨rfl, fun place isPlace => ?_⟩, by simp [limbsValue]⟩
  match place with
  | 0 => exact Nat.lt_trans valueFits (by decide)
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact tightBound_pos _

/-- The constant `ONE`. -/
@[step]
theorem one_spec : field.FieldElement.ONE
    ⦃ element => IsTight (limbsOf element) ∧ limbsValue (limbsOf element) = 1 ⦄ := by
  unfold field.FieldElement.ONE
  step as ⟨element, isTight, isOne⟩
  exact ⟨isTight, isOne⟩

@[step]
theorem fromTightLimbsLoop_spec (top : Usize) (limbs : Array U64 9#usize) (topIsTight : Bool)
    (isTop : top.val = 8) :
    field.FieldElement.from_tight_limbs_loop top limbs topIsTight 0#usize
      ⦃ answer => answer = true ↔
        topIsTight = true ∧ ∀ place : Nat, place < 8 → (limbs.val[place]!).val < 2 ^ 59 ⦄ := by
  unfold field.FieldElement.from_tight_limbs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 8 - place.val)
    (inv := fun ((isTight, place) : Bool × Usize) => place.val ≤ 8 ∧
      (isTight = true ↔
        topIsTight = true ∧ ∀ below : Nat, below < place.val → (limbs.val[below]!).val < 2 ^ 59))
  · intro (isTight, place) invariant
    unfold field.FieldElement.from_tight_limbs_loop.body field.TIGHT_LIMB_BOUND
    simp only at *
    obtain ⟨isAtMostTop, isAnswer⟩ := invariant
    split
    case isTrue isInside =>
      apply WP.spec_bind (Pₘ := fun answer : Bool =>
        answer = true ↔ isTight = true ∧ (limbs.val[place.val]!).val < 2 ^ 59)
      · split
        case isTrue holds =>
          step as ⟨limb, isLimb⟩
          step as ⟨bound, isBound⟩
          have boundValue : bound.val = 2 ^ 59 := by rw [isBound]; simp [U64.size, U64.numBits]
          have limbValue : limb.val = (limbs.val[place.val]!).val := by
            rw [isLimb, getElem_eq_getElem!]
          rw [decide_eq_true_iff, UScalar.lt_equiv, boundValue, limbValue]
          exact (and_iff_right holds).symm
        case isFalse fails =>
          rw [WP.spec_ok]
          simp [fails]
      · intro answer isNewAnswer
        step as ⟨next, isNext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [isNewAnswer, isAnswer, isNext, and_assoc]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨areTight, isHereTight⟩ below isBelow
          rcases Nat.lt_succ_iff_lt_or_eq.mp isBelow with isEarlier | isHere
          · exact areTight below isEarlier
          · exact isHere ▸ isHereTight
        · intro areTight
          exact ⟨fun below isBelow => areTight below (by omega), areTight place.val (by omega)⟩
    case isFalse isOutside =>
      have isEnd : place.val = 8 := by scalar_tac
      rw [isEnd] at isAnswer
      rw [WP.spec_ok]
      exact isAnswer
  · simp

/-- The bounds of a tight element, word by word. -/
theorem isTight_iff (limbs : Array U64 9#usize) : IsTight (numbersOf limbs) ↔
    (limbs.val[8]!).val < 2 ^ 58 ∧ ∀ place : Nat, place < 8 → (limbs.val[place]!).val < 2 ^ 59 := by
  constructor
  · intro isTight
    have elementIsTight : IsTight (limbsOf { limbs := limbs }) := isTight
    exact ⟨tightTopWord_fits elementIsTight, fun place isPlace =>
      tightWord_fits elementIsTight place (by omega)⟩
  · rintro ⟨topFits, lowerFit⟩
    refine ⟨numbersOf_length limbs, fun place isInside => ?_⟩
    have isPlace : place < 9 := numbersOf_length limbs ▸ isInside
    rw [← getElem!_pos, numbersOf_getElem! _ _ isPlace, tightBound]
    split
    case isTrue isTop =>
      have isTopPlace : place = 8 := isTop
      rwa [isTopPlace]
    case isFalse isNotTop =>
      have isBelowTop : place ≠ 8 := isNotTop
      exact lowerFit place (by omega)

/-- `from_tight_limbs` never panics, and accepts nine limbs exactly when they are within the bounds. -/
theorem fromTightLimbs_spec (limbs : Array U64 9#usize) :
    field.FieldElement.from_tight_limbs limbs
      ⦃ element => match element with
        | some element => IsTight (numbersOf limbs) ∧ limbsOf element = numbersOf limbs
        | none => ¬IsTight (numbersOf limbs) ⦄ := by
  unfold field.FieldElement.from_tight_limbs field.TIGHT_TOP_LIMB_BOUND
  step as ⟨top, isTop⟩
  step as ⟨topLimb, isTopLimb⟩
  step as ⟨bound, isBound⟩
  step as ⟨answer, isAnswer⟩
  have boundValue : bound.val = 2 ^ 58 := by rw [isBound]; simp [U64.size, U64.numBits]
  have topValue : topLimb.val = (limbs.val[8]!).val := by rw [isTopLimb, getElem_eq_getElem!, isTop]
  rw [decide_eq_true_iff, UScalar.lt_equiv, boundValue, topValue, ← isTight_iff] at isAnswer
  split
  case isTrue holds =>
    rw [WP.spec_ok]
    exact ⟨isAnswer.mp holds, rfl⟩
  case isFalse fails =>
    rw [WP.spec_ok]
    exact fun isTight => fails (isAnswer.mpr isTight)

/-- `limbs` gives the limbs as they are. -/
theorem limbs_spec (element : field.FieldElement) :
    field.FieldElement.impl.limbs element ⦃ limbs => numbersOf limbs = limbsOf element ⦄ := by
  unfold field.FieldElement.impl.limbs
  rw [WP.spec_ok]
  rfl

end P521Schnorr.Rust
