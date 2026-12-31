/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Canonical
public import P521SchnorrRust.FieldPower

/-!
# The questions asked to an element of the field in Rust

`is_zero`, `is_odd`, `equals`, `select`, `negate_if` and `sqrt` of src/field.rs, as Aeneas translated them.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The mask of a word that is zero -/

/-- A nonzero word, or its opposite, has its top bit. -/
theorem topBit_of_or_opposite {word : Nat} (isWord : word < 2 ^ 64) :
    (word ||| (2 ^ 64 - word) % 2 ^ 64) / 2 ^ 63 = if word = 0 then 0 else 1 := by
  have opposite : (2 ^ 64 - word) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have joinedFits := Nat.or_lt_two_pow isWord opposite
  have hasWord : word ≤ word ||| (2 ^ 64 - word) % 2 ^ 64 := Nat.left_le_or
  have hasOpposite : (2 ^ 64 - word) % 2 ^ 64 ≤ word ||| (2 ^ 64 - word) % 2 ^ 64 := Nat.right_le_or
  split
  case isTrue isZero =>
    subst isZero
    decide
  case isFalse isNotZero =>
    have isOpposite : (2 ^ 64 - word) % 2 ^ 64 = 2 ^ 64 - word := Nat.mod_eq_of_lt (by omega)
    omega

@[step]
theorem ifZero_spec (word : U64) :
    constant_time.Mask.if_zero word ⦃ mask => IsMaskOf (word.val = 0) mask ⦄ := by
  unfold constant_time.Mask.if_zero core.num.U64.wrapping_neg constant_time.WORD_TOP_BIT
  simp only [bind_ok]
  step as ⟨joined, isJoined⟩
  step as ⟨isNonzero, isTopBit⟩
  step as ⟨isZero, isFlipped⟩
  have joinedValue : joined.val = word.val ||| (2 ^ 64 - word.val) % 2 ^ 64 := by
    rw [isJoined, UScalar.val_or]
    rfl
  have isAnswer : isNonzero.val = if word.val = 0 then 0 else 1 := by
    rw [isTopBit, Nat.shiftRight_eq_div_pow, joinedValue]
    exact topBit_of_or_opposite (by scalar_tac)
  have flippedValue : isZero.val = if word.val = 0 then 1 else 0 := by
    rw [isFlipped, UScalar.val_xor, isAnswer]
    split <;> rfl
  have isBit : isZero.val ≤ 1 := by rw [flippedValue]; split <;> decide
  step as ⟨mask, isMask⟩
  have sameQuestion : isZero.val = 1 ↔ word.val = 0 := by
    rw [flippedValue]
    split <;> simp_all
  rwa [IsMaskOf, sameQuestion] at isMask

/-- Whether a mask says yes. -/
@[step]
theorem isYes_spec {isYes : Prop} (mask : constant_time.Mask) (isMask : IsMaskOf isYes mask) :
    constant_time.Mask.is_yes mask ⦃ answer => answer = true ↔ isYes ⦄ := by
  unfold constant_time.Mask.is_yes
  rw [WP.spec_ok]
  change (mask != 0#u64) = true ↔ isYes
  rw [bne_iff_ne, ne_eq, U64.eq_equiv_bv_eq]
  by_cases holds : isYes
  · rw [isMask.1 holds]
    exact iff_of_true (by decide) holds
  · rw [isMask.2 holds]
    exact iff_of_false (by decide) holds

/-! ## Zero -/

@[step]
theorem isZeroLoop_spec (words : Array U64 9#usize) :
    field.FieldElement.is_zero_loop words 0#u64 0#usize
      ⦃ anyBit => anyBit.val = 0 ↔ ∀ place : Nat, place < 9 → (words.val[place]!).val = 0 ⦄ := by
  unfold field.FieldElement.is_zero_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 9 - place.val)
    (inv := fun ((anyBit, place) : U64 × Usize) =>
      place.val ≤ 9 ∧
      (anyBit.val = 0 ↔ ∀ below : Nat, below < place.val → (words.val[below]!).val = 0))
  · intro (anyBit, place) invariant
    unfold field.FieldElement.is_zero_loop.body limb_layout.LIMB_COUNT
    simp only at *
    step*
    rw [getElem_eq_getElem!] at i1_post
    have joinedIsZero : any_bit1.val = 0 ↔ anyBit.val = 0 ∧ (words.val[place.val]!).val = 0 := by
      rw [any_bit1_post, UScalar.val_or, i1_post, Nat.or_eq_zero_iff]
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [joinedIsZero, invariant.2, i2_post]
    constructor
    · intro areZero below isBelow
      rcases Nat.lt_succ_iff_lt_or_eq.mp isBelow with isEarlier | isHere
      · exact areZero.1 below isEarlier
      · exact isHere ▸ areZero.2
    · intro areZero
      exact ⟨fun below isBelow => areZero below (by omega), areZero place.val (by omega)⟩
  · simp

/-- The digits of a number are all zero when it is. -/
theorem digits_are_zero_iff {number : Nat} (isShort : number < 2 ^ 521) :
    (∀ place : Nat, place < 9 → digitOf number place = 0) ↔ number = 0 := by
  constructor
  · intro areZero
    have isValue := limbsValue_digitsOf isShort
    have noDigit : digitsOf number = List.replicate 9 0 :=
      List.map_congr_left (g := fun _ => 0) fun place isInRange =>
        areZero place (List.mem_range.mp isInRange)
    rw [← isValue, noDigit]
    decide
  · intro isZero place _
    rw [isZero, digitOf, Nat.zero_div, Nat.zero_mod]

/-- `is_zero` never panics on a tight element, and says whether it is zero modulo p. -/
@[step]
theorem isZero_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.is_zero element
      ⦃ answer => answer = true ↔ IsCongruent fieldPrime (limbsValue (limbsOf element)) 0 ⦄ := by
  unfold field.FieldElement.is_zero
  step as ⟨canonical, areDigits⟩
  step as ⟨anyBit, isAnyBit⟩
  step as ⟨mask, isMask⟩
  step as ⟨answer, isAnswer⟩
  have restIsShort : limbsValue (limbsOf element) % fieldPrime < 2 ^ 521 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : fieldPrime < 2 ^ 521)
  rw [isAnswer, isAnyBit, IsCongruent, Nat.zero_mod, ← digits_are_zero_iff restIsShort]
  refine forall_congr' fun place => forall_congr' fun isPlace => ?_
  rw [← numbersOf_getElem! _ _ isPlace, areDigits, digitsOf_getElem! _ isPlace]

/-- `is_odd` never panics on a tight element, and says whether its reduced form is odd. -/
@[step]
theorem isOdd_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.is_odd element
      ⦃ answer => answer = true ↔ limbsValue (limbsOf element) % fieldPrime % 2 = 1 ⦄ := by
  unfold field.FieldElement.is_odd
  step as ⟨canonical, areDigits⟩
  step as ⟨lowest, isLowest⟩
  step as ⟨bit, isBit⟩
  have lowestValue : lowest.val = limbsValue (limbsOf element) % fieldPrime % 2 ^ limbBits := by
    rw [isLowest, getElem_eq_getElem!, ← numbersOf_getElem! _ 0 (by decide), areDigits,
      digitsOf_getElem! (place := 0) _ (by decide), digitOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have bitValue : bit.val = limbsValue (limbsOf element) % fieldPrime % 2 := by
    rw [isBit, and_mask_val (bits := 1) rfl, lowestValue]
    exact Nat.mod_mod_of_dvd _ (by decide)
  rw [decide_eq_true_iff, ← bitValue]
  constructor
  · intro isOne
    rw [isOne]
    rfl
  · intro isOne
    scalar_tac

/-- `equals` never panics on tight elements, and says whether they are the same modulo p. -/
@[step]
theorem equals_spec (left right : field.FieldElement) (leftIsTight : IsTight (limbsOf left))
    (rightIsTight : IsTight (limbsOf right)) :
    field.FieldElement.equals left right
      ⦃ answer => answer = true ↔
        IsCongruent fieldPrime (limbsValue (limbsOf left)) (limbsValue (limbsOf right)) ⦄ := by
  unfold field.FieldElement.equals
  step as ⟨difference, isDifference⟩
  have differenceIsTight := isDifference.1
  step as ⟨answer, isAnswer⟩
  rw [isAnswer]
  have isSum : IsCongruent fieldPrime (limbsValue (limbsOf difference) + limbsValue (limbsOf right))
      (limbsValue (limbsOf left)) := isDifference.2
  constructor
  · intro isZero
    have isRight := Nat.ModEq.add_right (limbsValue (limbsOf right)) isZero
    rw [Nat.zero_add] at isRight
    exact isSum.symm.trans isRight
  · intro areSame
    have isRight : IsCongruent fieldPrime (limbsValue (limbsOf difference) + limbsValue (limbsOf right))
        (0 + limbsValue (limbsOf right)) := by
      rw [Nat.zero_add]
      exact isSum.trans areSame
    exact Nat.ModEq.add_right_cancel' _ isRight

/-! ## The choice, and the opposite when it is asked for -/

/-- `select` gives one element or the other, by the mask. -/
@[step]
theorem select_spec {isYes : Prop} [Decidable isYes] (mask : constant_time.Mask)
    (ifYes ifNo : field.FieldElement) (isMask : IsMaskOf isYes mask) :
    field.FieldElement.select mask ifYes ifNo ⦃ chosen => chosen = if isYes then ifYes else ifNo ⦄ := by
  unfold field.FieldElement.select
  step with selectWords_spec (isYes := isYes) mask ifYes.limbs ifNo.limbs isMask as ⟨chosen, isChosen⟩
  rw [isChosen]
  split <;> rfl

/-- `negate_if` never panics on a tight element, and gives the element or its opposite, by the mask. -/
@[step]
theorem negateIf_spec {isYes : Prop} [Decidable isYes] (element : field.FieldElement)
    (mask : constant_time.Mask) (isTight : IsTight (limbsOf element)) (isMask : IsMaskOf isYes mask) :
    field.FieldElement.negate_if element mask
      ⦃ result => if isYes then IsFieldDifference (List.replicate 9 0) (limbsOf element) (limbsOf result)
        else result = element ⦄ := by
  unfold field.FieldElement.negate_if
  step as ⟨opposite, isOpposite⟩
  step with select_spec (isYes := isYes) mask opposite element isMask as ⟨result, isResult⟩
  rw [isResult]
  split
  · exact isOpposite
  · rfl

/-! ## The square root -/

/-- `sqrt` never panics on a tight element. What it gives, squared, is the element modulo p. When it gives
nothing, no number has the element as its square. -/
theorem sqrt_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.sqrt element
      ⦃ root => match root with
        | some root => IsTight (limbsOf root) ∧
            IsCongruent fieldPrime (limbsValue (limbsOf root) ^ 2) (limbsValue (limbsOf element))
        | none => ∀ root : Nat, ¬IsCongruent fieldPrime (root ^ 2) (limbsValue (limbsOf element)) ⦄ := by
  unfold field.FieldElement.sqrt field.SQUARE_ROOT_SQUARINGS
  step as ⟨candidate, isRepeatedSquare⟩
  have isPower : IsFieldPower squareRootExponent (limbsOf element) (limbsOf candidate) := by
    rw [squareRootExponent_eq.2]
    exact isRepeatedSquare
  have candidateIsTight := isPower.1
  step as ⟨square, isSquare⟩
  have squareIsTight := isSquare.1
  step as ⟨areSame, isAnswer⟩
  split
  case isTrue holds =>
    rw [WP.spec_ok]
    exact ⟨candidateIsTight, isSquare.2.symm.trans (isAnswer.mp holds)⟩
  case isFalse fails =>
    rw [WP.spec_ok]
    intro root isRoot
    have isCandidateRoot := power_isSquareRoot isRoot
    exact fails (isAnswer.mpr (isSquare.2.trans ((Nat.ModEq.pow 2 isPower.2).trans isCandidateRoot)))

end P521Schnorr.Rust
