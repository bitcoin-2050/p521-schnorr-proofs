/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Digits
public import P521SchnorrRust.FieldSmall
public import P521SchnorrRust.Mask

/-!
# The only reduced form of an element of the field, in Rust

`canonical_limbs` of src/field.rs, as Aeneas translated it: two carries that go through all the limbs,
then the prime itself turned into zero.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## A carry that goes through all the limbs -/

/-- The loop writes the digits of the number that the limbs and the first carry stand for. -/
@[step]
theorem rippleCarryLoop_spec (limbs : Array U64 9#usize) (firstCarry : U64)
    (limbsFit : ∀ place : Nat, place < 9 → (limbs.val[place]!).val < 2 ^ 59)
    (carryFits : firstCarry.val ≤ 1) :
    field.ripple_carry_loop limbs (Array.repeat 9#usize 0#u64) firstCarry 0#usize
      ⦃ (carried : Array U64 9#usize) (carry : U64) =>
        carry.val = (firstCarry.val + valueBelow (numbersOf limbs) 8) / 2 ^ (limbBits * 8) ∧
        carry.val ≤ 2 ∧
        ∀ place : Nat, place < 8 →
          (carried.val[place]!).val = digitOf (firstCarry.val + valueBelow (numbersOf limbs) 8) place ⦄ := by
  unfold field.ripple_carry_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, place) => 8 - place.val)
    (inv := fun ((carried, carry, place) : Array U64 9#usize × U64 × Usize) =>
      place.val ≤ 8 ∧
      carry.val = (firstCarry.val + valueBelow (numbersOf limbs) place.val) / 2 ^ (limbBits * place.val) ∧
      carry.val ≤ 2 ∧
      ∀ below : Nat, below < place.val →
        (carried.val[below]!).val = digitOf (firstCarry.val + valueBelow (numbersOf limbs) place.val) below)
  · intro (carried, carry, place) invariant
    obtain ⟨isAtMostTop, isCarry, carryIsSmall, areDigits⟩ := invariant
    unfold field.ripple_carry_loop.body limb_layout.LIMB_BITS
    simp only at *
    have limbFits := limbsFit place.val
    step*
    · rw [i2_post, getElem_eq_getElem!]
      scalar_tac
    · have isBelowTop : place.val < 8 := by scalar_tac
      have isInList : place.val < (numbersOf limbs).length := by rw [numbersOf_length]; omega
      have limbValue : i2.val = (numbersOf limbs)[place.val]! := by
        rw [i2_post, getElem_eq_getElem!, numbersOf_getElem! _ _ (by omega)]
      have isNextTotal : firstCarry.val + valueBelow (numbersOf limbs) i5.val
          = firstCarry.val + valueBelow (numbersOf limbs) place.val
            + (numbersOf limbs)[place.val]! * 2 ^ (limbBits * place.val) := by
        rw [i5_post, valueBelow_succ _ _ isInList, Nat.add_assoc]
      have limbIsShort := limbFits (by omega)
      rw [← getElem_eq_getElem! _ _ (by scalar_tac), ← i2_post] at limbIsShort
      refine ⟨by scalar_tac, ?_, ?_, fun below isBelow => ?_, by scalar_tac⟩
      · rw [carry1_post, Nat.shiftRight_eq_div_pow, limb_with_carry_post, limbValue, isCarry, isNextTotal,
          i5_post]
        exact carry_succ _ _ _
      · rw [carry1_post, Nat.shiftRight_eq_div_pow, limb_with_carry_post]
        omega
      · rw [a_post, set_getElem! _ _ _ _ (by scalar_tac), isNextTotal]
        split
        case isTrue isWritten =>
          rw [i4_post, and_mask_val i3_post, limb_with_carry_post, limbValue, isCarry, isWritten]
          exact kept_eq_digit _ _ _
        case isFalse isNotWritten =>
          have isAlreadyDone : below < place.val := by omega
          rw [areDigits below isAlreadyDone, digitOf_add_above _ _ isAlreadyDone]
  · simp [valueBelow, limbsValue]
    omega

/-- What goes back to the lowest limb. -/
def excessLimbs (excess : Nat) : List Nat := excess :: List.replicate 8 0

theorem limbsValue_excessLimbs (excess : Nat) : limbsValue (excessLimbs excess) = excess := by
  simp [excessLimbs, limbsValue, List.replicate]

theorem excessLimbs_lowest (excess : Nat) : (excessLimbs excess)[0]! = excess := rfl

theorem excessLimbs_higher (excess : Nat) {place : Nat} (isAboveLowest : 0 < place) (isPlace : place < 9) :
    (excessLimbs excess)[place]! = 0 := by
  match place with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

theorem digitsOf_getElem! (number : Nat) {place : Nat} (isPlace : place < 9) :
    (digitsOf number)[place]! = digitOf number place := by
  have isInList : place < (digitsOf number).length := by simpa [digitsOf] using isPlace
  rw [getElem!_pos (digitsOf number) place isInList]
  simp [digitsOf]

/-- The digits of the low 521 bits of a number, and what is above them on the lowest limb. -/
def foldedLimbs (number : Nat) : List Nat :=
  (List.range 9).map fun place =>
    (digitsOf (number % 2 ^ 521))[place]! + (excessLimbs (number / 2 ^ 521))[place]!

/-- The number that they stand for. -/
def foldedNumber (number : Nat) : Nat := number % 2 ^ 521 + number / 2 ^ 521

theorem limbsValue_foldedLimbs (number : Nat) : limbsValue (foldedLimbs number) = foldedNumber number := by
  have hasNine : (digitsOf (number % 2 ^ 521)).length = limbCount := by simp [digitsOf, limbCount]
  rw [foldedLimbs, limbsValue_sums hasNine rfl, limbsValue_digitsOf (Nat.mod_lt _ (Nat.two_pow_pos _)),
    limbsValue_excessLimbs, foldedNumber]

/-- Each of these limbs has at most a few units more than 58 bits. -/
theorem foldedLimbs_fit {number place : Nat} (isPlace : place < 9) (excessFits : number / 2 ^ 521 ≤ 4) :
    (foldedLimbs number)[place]! < 2 ^ 59 := by
  have isInList : place < (foldedLimbs number).length := by simpa [foldedLimbs] using isPlace
  have digitFits : (digitsOf (number % 2 ^ 521))[place]! < 2 ^ 58 := by
    rw [digitsOf_getElem! _ isPlace]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have isExcess : (excessLimbs (number / 2 ^ 521))[place]! ≤ 4 := by
    rcases Nat.eq_zero_or_pos place with isLowest | isAbove
    · rwa [isLowest, excessLimbs_lowest]
    · rw [excessLimbs_higher _ isAbove isPlace]
      exact Nat.zero_le 4
  rw [getElem!_pos (foldedLimbs number) place isInList]
  simp only [foldedLimbs, List.getElem_map, List.getElem_range]
  omega

/-- The fold keeps the number modulo p: 2^521 is 1. -/
theorem foldedNumber_mod (number : Nat) : foldedNumber number % fieldPrime = number % fieldPrime := by
  have isSplit : number = foldedNumber number + fieldPrime * (number / 2 ^ 521) := by
    have weight : 2 ^ 521 = fieldPrime + 1 := by decide
    conv => lhs; rw [← Nat.mod_add_div number (2 ^ 521)]
    rw [foldedNumber]
    generalize number % 2 ^ 521 = rest
    generalize number / 2 ^ 521 = excess
    rw [weight]
    ring
  conv => rhs; rw [isSplit, Nat.add_mul_mod_self_left]

/-- A second fold leaves nothing above bit 520, and its limbs are digits. -/
theorem foldedLimbs_small {number : Nat} (isSmall : number < 2 ^ 521 + 5) :
    foldedLimbs number = digitsOf (foldedNumber number) ∧ foldedNumber number < 2 ^ 521 := by
  have restIsBelow : number % 2 ^ 521 < 2 ^ 521 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have restIsDigits : foldedLimbs (number % 2 ^ 521) = digitsOf (number % 2 ^ 521) := by
    refine List.map_congr_left fun place isInRange => ?_
    have isPlace : place < 9 := List.mem_range.mp isInRange
    have noExcess : (excessLimbs 0)[place]! = 0 := by
      match place with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    rw [Nat.mod_mod, Nat.div_eq_of_lt restIsBelow, noExcess, Nat.add_zero, digitsOf_getElem! _ isPlace]
  by_cases isShort : number < 2 ^ 521
  · have isItself : number % 2 ^ 521 = number := Nat.mod_eq_of_lt isShort
    rw [isItself] at restIsDigits
    rw [foldedNumber, isItself, Nat.div_eq_of_lt isShort, Nat.add_zero]
    exact ⟨restIsDigits, isShort⟩
  · obtain ⟨rest, isSum⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt isShort)
    have restIsSmall : rest < 5 := by omega
    subst isSum
    match rest with
    | 0 | 1 | 2 | 3 | 4 => decide +kernel

/-- `ripple_carry` writes the digits of the low 521 bits, and adds what is above to the lowest one. -/
@[step]
theorem rippleCarry_spec (limbs : Array U64 9#usize)
    (limbsFit : ∀ place : Nat, place < 9 → (limbs.val[place]!).val < 2 ^ 59) :
    field.ripple_carry limbs
      ⦃ carried => numbersOf carried = foldedLimbs (limbsValue (numbersOf limbs)) ∧
        limbsValue (numbersOf limbs) / 2 ^ 521 ≤ 4 ⦄ := by
  unfold field.ripple_carry limb_layout.TOP_LIMB_BITS
  have hasNine : (numbersOf limbs).length = limbCount := by rw [numbersOf_length, limbCount]
  have topParts := top_split hasNine 0
  simp only [Nat.zero_add] at topParts
  have topFits := limbsFit 8 (by decide)
  step as ⟨carried1, carry, isCarry, carryIsSmall, areDigits⟩
  have areLowDigits (place : Nat) (isBelowTop : place < 8) : (carried1.val[place]!).val
      = digitOf (limbsValue (numbersOf limbs) % 2 ^ 521) place := by
    have isLowDigit := digitOf_valueBelow hasNine 0 isBelowTop
    rw [Nat.zero_add (limbsValue _)] at isLowDigit
    rw [areDigits place isBelowTop, ← isLowDigit]
  simp only [Nat.zero_add] at isCarry
  step as ⟨top, isTop⟩
  step as ⟨topLimb, isTopLimb⟩
  have topLimbValue : topLimb.val = (numbersOf limbs)[8]! := by
    rw [isTopLimb, getElem_eq_getElem!, isTop, numbersOf_getElem! _ _ (by decide)]
  rw [numbersOf_getElem! _ _ (by decide)] at topLimbValue
  step as ⟨topSum, isTopSum⟩
  have topSumValue : topSum.val
      = (numbersOf limbs)[8]! + valueBelow (numbersOf limbs) 8 / 2 ^ (limbBits * 8) := by
    rw [isTopSum, topLimbValue, isCarry, numbersOf_getElem! _ _ (by decide)]
  rw [← topSumValue] at topParts
  step as ⟨topMask, isTopMask⟩
  step as ⟨topRest, isTopRest⟩
  rw [and_mask_val isTopMask, topParts.1] at isTopRest
  step as ⟨carried2, isCarried2⟩
  step as ⟨excess, isExcess⟩
  have excessFits : excess.val ≤ 4 := by
    rw [isExcess, Nat.shiftRight_eq_div_pow, isTopSum, topLimbValue]
    omega
  rw [Nat.shiftRight_eq_div_pow, topParts.2] at isExcess
  step as ⟨lowest, isLowest⟩
  have lowestValue : lowest.val = digitOf (limbsValue (numbersOf limbs) % 2 ^ 521) 0 := by
    rw [isLowest, getElem_eq_getElem!, isCarried2, set_getElem! _ _ _ _ (by omega), ite_eq_right (by omega),
      areLowDigits 0 (by decide)]
  have lowestFits : lowest.val < 2 ^ 58 := lowestValue ▸ Nat.mod_lt _ (by decide)
  step as ⟨newLowest, isNewLowest⟩
  step as ⟨carried, isCarried⟩
  refine ⟨numbersOf_eq_map fun place isPlace => ?_, by omega⟩
  rw [digitsOf_getElem! _ isPlace, isCarried, set_getElem! _ _ _ _ (by decide)]
  split
  case isTrue isLowestPlace =>
    have isZero : place = 0 := isLowestPlace
    rw [isNewLowest, lowestValue, isExcess, isZero, excessLimbs_lowest]
  case isFalse isHigherPlace =>
    have isAboveLowest : 0 < place := Nat.pos_of_ne_zero isHigherPlace
    rw [excessLimbs_higher _ isAboveLowest isPlace, Nat.add_zero, isCarried2, set_getElem! _ _ _ _ (by omega)]
    split
    case isTrue isTopPlace => rw [isTopRest, isTopPlace, isTop]
    case isFalse isNotTop => exact areLowDigits place (by omega)

/-! ## The prime itself -/

/-- The two loops are the same text. -/
theorem turnPrimeIntoZeroLoop_eq : field.turn_prime_into_zero_loop = field.ripple_carry_loop := rfl

/-- `turn_prime_into_zero` gives the rest modulo p of a number of 521 bits. -/
@[step]
theorem turnPrimeIntoZero_spec (limbs : Array U64 9#usize) (number : Nat) (isBelow : number < 2 ^ 521)
    (areDigits : numbersOf limbs = digitsOf number) :
    field.turn_prime_into_zero limbs ⦃ result => numbersOf result = digitsOf (number % fieldPrime) ⦄ := by
  unfold field.turn_prime_into_zero limb_layout.TOP_LIMB_BITS
  rw [turnPrimeIntoZeroLoop_eq]
  have hasNine : (numbersOf limbs).length = limbCount := by rw [numbersOf_length, limbCount]
  have isNumber : limbsValue (numbersOf limbs) = number := by rw [areDigits, limbsValue_digitsOf isBelow]
  have limbsFit (place : Nat) (isPlace : place < 9) : (limbs.val[place]!).val < 2 ^ 59 := by
    rw [← numbersOf_getElem! _ _ isPlace, areDigits, digitsOf_getElem! _ isPlace]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ limbBits < 2 ^ 59)
  have topParts := top_split hasNine 1
  rw [isNumber] at topParts
  have topFits := limbsFit 8 (by decide)
  step with rippleCarryLoop_spec limbs 1#u64 limbsFit (by decide)
    as ⟨carried1, carry, isCarry, carryIsSmall, areLow⟩
  step as ⟨top, isTop⟩
  step as ⟨topLimb, isTopLimb⟩
  have topLimbValue : topLimb.val = (limbs.val[8]!).val := by
    rw [isTopLimb, getElem_eq_getElem!, isTop]
  step as ⟨topSum, isTopSum⟩
  have topSumValue : topSum.val
      = (numbersOf limbs)[8]! + (1 + valueBelow (numbersOf limbs) 8) / 2 ^ (limbBits * 8) := by
    rw [isTopSum, topLimbValue, isCarry, numbersOf_getElem! _ _ (by decide)]
  rw [← topSumValue] at topParts
  step as ⟨topMask, isTopMask⟩
  step as ⟨topRest, isTopRest⟩
  rw [and_mask_val isTopMask, topParts.1] at isTopRest
  step as ⟨plusOne, isPlusOne⟩
  step as ⟨bit, isBit⟩
  rw [Nat.shiftRight_eq_div_pow, topParts.2] at isBit
  have isPrimeOrBelow : bit.val ≤ 1 := by
    rw [isBit]
    exact Nat.div_le_of_le_mul (by omega)
  step as ⟨mask, isMask⟩
  step with selectWords_spec (isYes := bit.val = 1) mask plusOne limbs isMask as ⟨result, isResult⟩
  have weight : 2 ^ 521 = fieldPrime + 1 := by decide
  rw [isResult]
  split
  case isTrue isPrimeBit =>
    -- Adding one goes past bit 520: the number is p, and nothing is left.
    have isPrime : number = fieldPrime := by
      rw [isBit, Nat.div_eq_iff (Nat.two_pow_pos _)] at isPrimeBit
      omega
    have nothingLeft : (1 + number) % 2 ^ 521 = 0 := by
      rw [isPrime, weight, Nat.add_comm, Nat.mod_self]
    rw [isPrime, Nat.mod_self, ← nothingLeft]
    refine numbersOf_eq_map fun place isPlace => ?_
    rw [isPlusOne, set_getElem! _ _ _ _ (by omega)]
    split
    case isTrue isTopPlace => rw [isTopRest, isTopPlace, isTop]
    case isFalse isNotTop =>
      have isBelowTop : place < 8 := by omega
      have isLowDigit := digitOf_valueBelow hasNine 1 isBelowTop
      rw [isNumber] at isLowDigit
      exact (areLow place isBelowTop).trans isLowDigit
  case isFalse isNotPrimeBit =>
    have isBelowPrime : number < fieldPrime := by
      have isZeroBit : (1 + number) / 2 ^ 521 = 0 := by omega
      rcases Nat.div_eq_zero_iff.mp isZeroBit with isZero | isShort
      · exact absurd isZero (Nat.two_pow_pos _).ne'
      · omega
    rw [areDigits, Nat.mod_eq_of_lt isBelowPrime]

/-! ## The only reduced form -/

/-- `canonical_limbs` never panics on a tight element, and gives the digits of its rest modulo p. -/
@[step]
theorem canonicalLimbs_digits (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.canonical_limbs element
      ⦃ result => numbersOf result = digitsOf (limbsValue (limbsOf element) % fieldPrime) ⦄ := by
  unfold field.FieldElement.canonical_limbs
  step with rippleCarry_spec _ (tightWord_fits isTight) as ⟨once, isOnce, excessFits⟩
  rw [show numbersOf element.limbs = limbsOf element from rfl] at isOnce excessFits
  generalize limbsValue (limbsOf element) = number at isOnce excessFits ⊢
  have onceValue : limbsValue (numbersOf once) = foldedNumber number := by rw [isOnce, limbsValue_foldedLimbs]
  have onceIsSmall : foldedNumber number < 2 ^ 521 + 5 := by
    have restIsBelow : number % 2 ^ 521 < 2 ^ 521 := Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold foldedNumber
    omega
  have onceFits (place : Nat) (isPlace : place < 9) : (once.val[place]!).val < 2 ^ 59 := by
    rw [← numbersOf_getElem! _ _ isPlace, isOnce]
    exact foldedLimbs_fit isPlace excessFits
  step with rippleCarry_spec _ onceFits as ⟨twice, isTwice, _⟩
  obtain ⟨areDigits, isBelow⟩ := foldedLimbs_small onceIsSmall
  rw [onceValue, areDigits] at isTwice
  step with turnPrimeIntoZero_spec _ _ isBelow isTwice as ⟨result, isResult⟩
  rw [isResult, foldedNumber_mod, foldedNumber_mod]

/-- The digits of a number below p are the reduced form. -/
theorem digitsOf_isReduced {number : Nat} (isBelow : number < fieldPrime) :
    IsReduced fieldPrime (digitsOf number) := by
  have isShort : number < 2 ^ 521 := Nat.lt_trans isBelow (by decide)
  refine ⟨by simp [digitsOf, limbCount], fun limb isLimb => ?_, by rwa [limbsValue_digitsOf isShort]⟩
  obtain ⟨place, _, rfl⟩ := List.mem_map.mp isLimb
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `canonical_limbs` never panics on a tight element, and gives its only reduced form. -/
theorem canonicalLimbs_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.canonical_limbs element
      ⦃ result => IsCanonicalForm (limbsOf element) (numbersOf result) ⦄ := by
  step with canonicalLimbs_digits element isTight as ⟨result, areDigits⟩
  have restIsBelow : limbsValue (limbsOf element) % fieldPrime < fieldPrime := Nat.mod_lt _ (by decide)
  rw [areDigits]
  refine ⟨digitsOf_isReduced restIsBelow, ?_⟩
  rw [limbsValue_digitsOf (Nat.lt_trans restIsBelow (by decide))]
  exact Nat.mod_mod _ _

end P521Schnorr.Rust
