/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PublicNumbers

/-!
# The signed digits of a public number in Rust

`wnaf_digits` of src/wnaf.rs, as Aeneas translated it: each digit is zero, or odd and below half of the window, and
together they stand for the number.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The number has 576 bits: its powers of two are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The number that `count` digits stand for, from the place `start` up: the digit `start` weighs 1. -/
def digitsValue (digitAt : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | start, count + 1 => digitAt start + 2 * digitsValue digitAt (start + 1) count

/-- A digit is zero, or odd and below `2^(window - 1)` in absolute value. -/
def IsDigit (window : Nat) (digit : Int) : Prop :=
  digit = 0 ∨ (digit % 2 = 1 ∧ -2 ^ (window - 1) < digit ∧ digit < 2 ^ (window - 1))

theorem digitsValue_congr {first second : Nat → Int} (start count : Nat)
    (areSame : ∀ place, start ≤ place → place < start + count → first place = second place) :
    digitsValue first start count = digitsValue second start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count isInduction =>
    rw [digitsValue, digitsValue, areSame start (Nat.le_refl _) (by omega),
      isInduction (start + 1) fun place isAbove isBelow => areSame place (by omega) (by omega)]

/-- One digit written where there was a zero adds its weight. -/
theorem digitsValue_write {before after : Nat → Int} (start count : Nat) (written : Nat) (digit : Int)
    (wasZero : before written = 0) (isWritten : after written = digit)
    (areKept : ∀ place, place ≠ written → after place = before place)
    (isInside : start ≤ written ∧ written < start + count) :
    digitsValue after start count = digitsValue before start count + digit * 2 ^ (written - start) := by
  induction count generalizing start with
  | zero => omega
  | succ count isInduction =>
    rw [digitsValue, digitsValue]
    by_cases isFirst : written = start
    · subst isFirst
      rw [isWritten, wasZero, digitsValue_congr (written + 1) count fun place isAbove _ => areKept place (by omega),
        Nat.sub_self, pow_zero]
      ring
    · have isNext : written - start = written - (start + 1) + 1 := by omega
      rw [areKept start (Ne.symm isFirst), isInduction (start + 1) (by omega), isNext, pow_succ]
      ring

theorem digitsValue_zero {digitAt : Nat → Int} (start count : Nat)
    (areZero : ∀ place, start ≤ place → place < start + count → digitAt place = 0) :
    digitsValue digitAt start count = 0 := by
  induction count generalizing start with
  | zero => rfl
  | succ count isInduction =>
    rw [digitsValue, areZero start (Nat.le_refl _) (by omega),
      isInduction (start + 1) fun place isAbove isBelow => areZero place (by omega) (by omega)]
    rfl

/-! ## One step of the algorithm -/

/-- The place moves by one when its bit is the carry. -/
theorem step_without_digit (number place carry : Nat) (isCarry : number / 2 ^ place % 2 = carry) :
    number / 2 ^ place + carry = 2 * (number / 2 ^ (place + 1) + carry) := by
  have isNext : number / 2 ^ (place + 1) = number / 2 ^ place / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [isNext]
  omega

/-- The bits of a window are what is lost when the place moves past them. -/
theorem step_with_digit (number place window : Nat) :
    number / 2 ^ place = number / 2 ^ place % 2 ^ window + 2 ^ window * (number / 2 ^ (place + window)) := by
  have isNext : number / 2 ^ (place + window) = number / 2 ^ place / 2 ^ window := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_add]
  rw [isNext]
  exact (Nat.mod_add_div _ _).symm

/-! ## The digits in an array -/

/-- The digit at a place of an array. -/
def digitAt {length : Usize} (digits : Array I16 length) (place : Nat) : Int := (digits.val[place]!).val

theorem setDigit_getElem! {length : Usize} (digits : Array I16 length) (written : Usize) (digit : I16) (place : Nat)
    (isWritten : written.val < length.val) :
    digitAt (digits.set written digit) place = if place = written.val then digit.val else digitAt digits place := by
  have hasLength : digits.val.length = length.val := digits.property
  unfold digitAt
  split
  · simp_all
  · simp_all

/-- What `wnaf_digits` gives: digits that stand for the number, and the place after the highest that is not zero. -/
def AreDigitsOf {length : Usize} (digits : Array I16 length) (digitCount : Usize) (window number : Nat) : Prop :=
  digitsValue (digitAt digits) 0 length.val = number ∧
    (∀ place < length.val, IsDigit window (digitAt digits place)) ∧
    digitCount.val ≤ length.val ∧ ∀ place < length.val, digitCount.val ≤ place → digitAt digits place = 0

/-- A window whose lowest bit is not the carry gives an odd digit below its size. -/
theorem digit_of_window {number place window carry : Nat} (isWindow : 2 ≤ window) (isBit : carry ≤ 1)
    (isNotCarry : number / 2 ^ place % 2 ≠ carry) :
    (number / 2 ^ place % 2 ^ window + carry) % 2 = 1 ∧ number / 2 ^ place % 2 ^ window + carry < 2 ^ window := by
  obtain ⟨below, rfl⟩ : ∃ below, window = below + 1 := ⟨window - 1, by omega⟩
  have sameBit : number / 2 ^ place % 2 ^ (below + 1) % 2 = number / 2 ^ place % 2 :=
    Nat.mod_mod_of_dvd _ ⟨2 ^ below, Nat.pow_succ'⟩
  have isBelow : number / 2 ^ place % 2 ^ (below + 1) < 2 ^ (below + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have isEven : 2 ^ (below + 1) % 2 = 0 := by rw [Nat.pow_succ]; exact Nat.mul_mod_left _ _
  omega

/-- A power of two up to `2^15`, shifted in the signed type. -/
theorem shiftedOne_val {shift : Nat} (isSmall : shift ≤ 15) : ((1 : Int) <<< shift).bmod I32.size = 2 ^ shift := by
  have wordSize : I32.size = 2 ^ 32 := by simp [I32.size, I32.numBits]
  rw [wordSize]
  interval_cases shift <;> decide

/-- `wnaf_digits` never panics for a window of 2 to 15 bits, and gives the digits of a number that has at least one bit
less than there are places. -/
@[step]
theorem wnafDigits_spec (words : wnaf.PublicNumber) (number : Nat) (holds : HoldsNumber words number)
    (length window : Usize) (isWindow : 2 ≤ window.val ∧ window.val ≤ 15)
    (isLength : 1 ≤ length.val ∧ length.val ≤ 2 ^ 16) (isShort : number < 2 ^ (length.val - 1)) :
    wnaf.PublicNumber.wnaf_digits length words window
      ⦃ (digits : Array I16 length) (digitCount : Usize) => AreDigitsOf digits digitCount window.val number ⦄ := by
  have rangeFits : 2 ^ window.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) isWindow.2
  have isTwice : 2 ^ window.val = 2 * 2 ^ (window.val - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have halfIsEven : 2 ^ (window.val - 1) % 2 = 0 := by
    obtain ⟨below, isBelow⟩ : ∃ below, window.val - 1 = below + 1 := ⟨window.val - 2, by omega⟩
    rw [isBelow, Nat.pow_succ]
    exact Nat.mul_mod_left _ _
  unfold wnaf.PublicNumber.wnaf_digits
  step as ⟨windowBelow, isWindowBelow⟩
  step as ⟨halfRange, isHalfRange⟩
  step as ⟨fullRange, isFullRange⟩
  have halfValue : halfRange.val = 2 ^ (window.val - 1) := by
    rw [isHalfRange, isWindowBelow]
    exact shiftedOne_val (by omega)
  have fullValue : fullRange.val = 2 ^ window.val := by
    rw [isFullRange]
    exact shiftedOne_val isWindow.2
  unfold wnaf.PublicNumber.wnaf_digits_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, place) => length.val - place.val)
    (inv := fun ((digits, carry, digitCount, place) : Array I16 length × I32 × Usize × Usize) =>
      ∃ carryBit : Nat, carry.val = carryBit ∧ carryBit ≤ 1 ∧ (carryBit = 1 → place.val < length.val) ∧
        place.val ≤ length.val + window.val ∧ digitCount.val ≤ place.val ∧ digitCount.val ≤ length.val ∧
        (∀ below < length.val, IsDigit window.val (digitAt digits below)) ∧
        (∀ above < length.val, digitCount.val ≤ above → digitAt digits above = 0) ∧
        (number : Int) = digitsValue (digitAt digits) 0 length.val +
          2 ^ place.val * ((number / 2 ^ place.val + carryBit : Nat) : Int))
  · intro (digits, carry, digitCount, place) invariant
    unfold wnaf.PublicNumber.wnaf_digits_loop.body
    simp only at *
    obtain ⟨carryBit, isCarryBit, isBit, whenCarry, hasRoom, isAfterCount, isCount, areDigits, areZero, isNumber⟩ :=
      invariant
    split
    case isTrue isInside =>
      have isPlace : place.val < length.val := by scalar_tac
      step with bits_spec words number holds place 1#usize (by decide) (by omega) as ⟨bit, isBitValue⟩
      rw [pow_one] at isBitValue
      split
      case isTrue isSame =>
        have isCarry : number / 2 ^ place.val % 2 = carryBit := by
          have sameValue : bit.val = carry.val := by rw [isSame]
          omega
        step as ⟨next, isNext⟩
        refine ⟨⟨carryBit, isCarryBit, isBit, fun isOne => ?_, by omega, by omega, isCount, areDigits, areZero, ?_⟩,
          by omega⟩
        · by_contra isPast
          have isLast : next.val = length.val := by omega
          have isBelow : number < 2 ^ place.val :=
            Nat.lt_of_lt_of_le isShort (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.div_eq_of_lt isBelow] at isCarry
          omega
        · rw [isNext, pow_succ]
          have isStep := step_without_digit number place.val carryBit isCarry
          rw [isStep] at isNumber
          push_cast at isNumber ⊢
          linarith
      case isFalse isOther =>
        have isNotCarry : number / 2 ^ place.val % 2 ≠ carryBit := by
          intro isSame
          apply isOther
          rw [IScalar.eq_equiv, isBitValue, isCarryBit, isSame]
        obtain ⟨isOdd, isBelowRange⟩ := digit_of_window isWindow.1 isBit isNotCarry
        have isSplit := step_with_digit number place.val window.val
        step with bits_spec words number holds place window (by omega) (by omega) as ⟨bits, areBits⟩
        step as ⟨digit, isDigit⟩
        generalize number / 2 ^ place.val % 2 ^ window.val = taken at *
        have digitValue : digit.val = ((taken + carryBit : Nat) : Int) := by
          rw [isDigit, areBits, isCarryBit, Nat.cast_add]
        have rangeCast : ((2 ^ window.val : Nat) : Int) = 2 ^ window.val := by push_cast; rfl
        have halfCast : ((2 ^ (window.val - 1) : Nat) : Int) = 2 ^ (window.val - 1) := by push_cast; rfl
        -- Above half of the window, the digit is taken below zero and the carry is one.
        apply WP.spec_bind (Pₘ := fun ((newCarry, chosen) : I32 × I32) => ∃ newBit : Nat, newCarry.val = newBit ∧
          newBit ≤ 1 ∧ (newBit = 1 → 2 ^ (window.val - 1) ≤ taken) ∧ IsDigit window.val chosen.val ∧
          chosen.val + 2 ^ window.val * newBit = ((taken + carryBit : Nat) : Int))
        · split
          case isTrue isLarge =>
            have isAtLeastHalf : 2 ^ (window.val - 1) ≤ taken + carryBit := by
              have isLargeValue : halfRange.val ≤ digit.val := isLarge
              rw [halfValue, digitValue, ← halfCast] at isLargeValue
              exact_mod_cast isLargeValue
            step as ⟨lowered, isLowered⟩
            refine ⟨1, rfl, by decide, fun _ => by omega, Or.inr ?_, ?_⟩
            · rw [isLowered, digitValue, fullValue, ← rangeCast, ← halfCast]
              omega
            · rw [isLowered, digitValue, fullValue]
              push_cast
              ring
          case isFalse isSmall =>
            have isBelowHalf : taken + carryBit < 2 ^ (window.val - 1) := by
              have isSmallValue : digit.val < halfRange.val := not_le.mp isSmall
              rw [halfValue, digitValue, ← halfCast] at isSmallValue
              exact_mod_cast isSmallValue
            rw [WP.spec_ok]
            refine ⟨0, rfl, by decide, nofun, Or.inr ?_, ?_⟩
            · rw [digitValue, ← halfCast]
              omega
            · rw [digitValue]
              push_cast
              ring
        · rintro ⟨newCarry, chosen⟩ ⟨newBit, isNewCarry, isNewBit, whenNewCarry, chosenIsDigit, isBalance⟩
          have halfFits : (2 : Int) ^ (window.val - 1) ≤ 16384 := by
            have isBelow : 2 ^ (window.val - 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast isBelow
          have chosenFits : -16384 ≤ chosen.val ∧ chosen.val ≤ 16384 := by
            rcases chosenIsDigit with isZero | ⟨_, isAbove, isBelow⟩
            · omega
            · constructor <;> linarith
          step with IScalar.cast_inBounds_spec IScalarTy.I16 chosen (by constructor <;> scalar_tac) as ⟨stored, isStored⟩
          step as ⟨written, isWritten⟩
          step as ⟨newCount, isNewCount⟩
          step as ⟨next, isNext⟩
          have isWrittenAt (other : Nat) : digitAt written other =
              if other = place.val then chosen.val else digitAt digits other := by
            rw [isWritten, setDigit_getElem! _ _ _ _ isPlace, isStored]
          refine ⟨⟨newBit, isNewCarry, isNewBit, fun isOne => ?_, by omega, by omega, by omega, fun below isBelow => ?_,
            fun above isAbove isPast => ?_, ?_⟩, by omega⟩
          · have isLarge := whenNewCarry isOne
            by_contra isPast
            have isTooFar : length.val - 1 ≤ place.val + (window.val - 1) := by omega
            have isBelow : number < 2 ^ (place.val + (window.val - 1)) :=
              Nat.lt_of_lt_of_le isShort (Nat.pow_le_pow_right (by decide) isTooFar)
            rw [Nat.pow_add] at isBelow
            have isQuotient := Nat.div_lt_of_lt_mul isBelow
            omega
          · rw [isWrittenAt]
            split
            · exact chosenIsDigit
            · exact areDigits below isBelow
          · rw [isWrittenAt, ite_eq_right (by omega)]
            exact areZero above isAbove (by omega)
          · have isNewValue := digitsValue_write (before := digitAt digits) (after := digitAt written) 0 length.val
              place.val chosen.val (areZero place.val isPlace isAfterCount) (by rw [isWrittenAt, ite_eq_left rfl])
              (fun other isOtherPlace => by rw [isWrittenAt, ite_eq_right isOtherPlace]) (by omega)
            rw [isNewValue, isNext, pow_add, Nat.sub_zero]
            rw [isSplit] at isNumber
            push_cast at isNumber isBalance ⊢
            linear_combination isNumber - 2 ^ place.val * isBalance
    case isFalse isOutside =>
      have isEnd : length.val ≤ place.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨?_, areDigits, isCount, areZero⟩
      have isBelow : number < 2 ^ place.val :=
        Nat.lt_of_lt_of_le isShort (Nat.pow_le_pow_right (by decide) (by omega))
      have noCarry : carryBit = 0 := by
        by_contra hasCarry
        have := whenCarry (by omega)
        omega
      rw [Nat.div_eq_of_lt isBelow, noCarry] at isNumber
      rw [isNumber]
      push_cast
      ring
  · have areZero : ∀ place < length.val, digitAt (Array.repeat length 0#i16) place = 0 := by
      intro place isPlace
      simp [digitAt, Array.repeat, isPlace]
    refine ⟨0, rfl, by decide, by omega, by scalar_tac, by scalar_tac, by scalar_tac,
      fun below isBelow => Or.inl (areZero below isBelow), fun above isAbove _ => areZero above isAbove, ?_⟩
    rw [digitsValue_zero 0 length.val fun place _ isPlace => areZero place (by omega)]
    simp

end P521Schnorr.Rust
