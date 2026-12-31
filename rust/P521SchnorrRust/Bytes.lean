/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.ByteValues
public import P521SchnorrRust.Canonical

/-!
# The 66 bytes of an element of the field in Rust

`to_bytes` and `from_bytes` of src/field.rs, with the two conversions of src/limb_layout.rs that they
call, as Aeneas translated them.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The byte at a place, once another one is written. -/
theorem setByte_getElem! (bytes : Array U8 66#usize) (written : Usize) (byte : U8) (place : Nat)
    (isWritten : written.val < 66) :
    (bytes.set written byte).val[place]! = if place = written.val then byte else bytes.val[place]! := by
  have hasLength : bytes.val.length = 66 := by scalar_tac
  split
  · simp_all
  · simp_all

/-- The 58 bits of a limb, counted in the type of the places. -/
theorem usizeOfLimbBits : (UScalar.cast .Usize 58#u32 : Usize).val = 58 := by
  rw [UScalar.cast_val_eq]
  cases System.Platform.numBits_eq <;> simp [*]

/-! ## Writing -/

/-- The byte that two limbs hold together. -/
theorem byteOf_two_limbs {number : Nat} (isShort : number < 2 ^ 521) (position : Nat) {limb offset : Nat}
    (isPlace : 8 * position = 58 * limb + offset) (offsetFits : offset < 58) :
    byteOf number position = (digitOf number limb >>> offset
      ||| if 50 < offset ∧ limb + 1 < 9 then digitOf number (limb + 1) <<< (58 - offset) else 0) % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [testBit_byteOf, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight, testBit_digitOf]
  by_cases isInByte : bit < 8
  · simp only [isInByte, decide_true, Bool.true_and]
    have isSameBit : 58 * limb + (offset + bit) = 8 * position + bit := by omega
    by_cases isInLimb : offset + bit < 58
    · have isNotNext : (if 50 < offset ∧ limb + 1 < 9 then digitOf number (limb + 1) <<< (58 - offset)
          else 0).testBit bit = false := by
        split
        · rw [Nat.testBit_shiftLeft]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left
          omega
        · exact Nat.zero_testBit bit
      rw [isNotNext, isSameBit]
      simp [isInLimb]
    · have isNextBit : 58 * (limb + 1) + (bit - (58 - offset)) = 8 * position + bit := by omega
      simp only [isInLimb, decide_false, Bool.false_and, Bool.false_or]
      split
      case isTrue hasNext =>
        rw [Nat.testBit_shiftLeft, testBit_digitOf, isNextBit]
        have isAbove : bit ≥ 58 - offset := by omega
        have isLow : bit - (58 - offset) < 58 := by omega
        simp [isAbove, isLow]
      case isFalse hasNoNext =>
        rw [Nat.zero_testBit]
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le isShort (Nat.pow_le_pow_right (by decide) (by omega))
  · simp [isInByte]

@[step]
theorem bytesFromLimbsLoop_spec (limbs : Array U64 9#usize) (number : Nat) (isShort : number < 2 ^ 521)
    (areDigits : numbersOf limbs = digitsOf number) :
    limb_layout.bytes_from_limbs_loop limbs (Array.repeat 66#usize 0#u8) 0#usize
      ⦃ (bytes : Array U8 66#usize) => ∀ position : Nat, position < 66 →
        (bytes.val[65 - position]!).val = byteOf number position ⦄ := by
  have areTwoLimbs := @byteOf_two_limbs number isShort
  -- The arithmetic tactics would compute the bound.
  clear isShort
  unfold limb_layout.bytes_from_limbs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, position) => 66 - position.val)
    (inv := fun ((bytes, position) : Array U8 66#usize × Usize) =>
      position.val ≤ 66 ∧ ∀ below : Nat, below < position.val →
        (bytes.val[65 - below]!).val = byteOf number below)
  · intro (bytes, position) invariant
    unfold limb_layout.bytes_from_limbs_loop.body limb_layout.low_byte limb_layout.NUMBER_BYTES
      limb_layout.BITS_PER_BYTE limb_layout.LIMB_BITS limb_layout.LIMB_COUNT
    simp only at *
    split
    case isTrue isInside =>
      step as ⟨bitPosition, isBitPosition⟩
      step as ⟨width, isWidth⟩
      have widthValue : width.val = 58 := by rw [isWidth]; exact usizeOfLimbBits
      step as ⟨limbIndex, isLimbIndex⟩
      rw [widthValue, isBitPosition] at isLimbIndex
      step as ⟨width1, isWidth1⟩
      have width1Value : width1.val = 58 := by rw [isWidth1]; exact usizeOfLimbBits
      step as ⟨offset, isOffset⟩
      rw [width1Value, isBitPosition] at isOffset
      have limbIsInside : limbIndex.val < 9 := by scalar_tac
      have offsetFits : offset.val < 58 := by omega
      have isJoinedByte := areTwoLimbs position.val (limb := limbIndex.val) (offset := offset.val) (by omega)
        offsetFits
      step as ⟨limb, isLimb⟩
      have limbValue : limb.val = digitOf number limbIndex.val := by
        rw [isLimb, getElem_eq_getElem!, ← numbersOf_getElem! _ _ limbIsInside, areDigits,
          digitsOf_getElem! _ limbIsInside]
      step as ⟨shifted, isShifted⟩
      step as ⟨byteEnd, isByteEnd⟩
      step as ⟨width2, isWidth2⟩
      have width2Value : width2.val = 58 := by rw [isWidth2]; exact usizeOfLimbBits
      apply WP.spec_bind (Pₘ := fun joined : U64 => joined.val % 2 ^ 8 = byteOf number position.val)
      · split
        case isTrue spans =>
          have spansOver : 50 < offset.val := by scalar_tac
          step as ⟨nextIndex, isNextIndex⟩
          split
          case isTrue nextIsInside =>
            have nextFits : limbIndex.val + 1 < 9 := by scalar_tac
            step as ⟨nextLimb, isNextLimb⟩
            have nextValue : nextLimb.val = digitOf number (limbIndex.val + 1) := by
              rw [isNextLimb, getElem_eq_getElem!, ← numbersOf_getElem! _ _ (by omega), areDigits,
                digitsOf_getElem! _ (by omega), isNextIndex]
            step as ⟨width3, isWidth3⟩
            have width3Value : width3.val = 58 := by rw [isWidth3]; exact usizeOfLimbBits
            step as ⟨distance, isDistance⟩
            step as ⟨moved, isMoved⟩
            rw [isJoinedByte, UScalar.val_or, Nat.or_mod_two_pow, isMoved, isShifted, limbValue, nextValue,
              isDistance, width3Value, ite_eq_left ⟨spansOver, nextFits⟩, Nat.or_mod_two_pow (n := 8)]
            congr 1
            exact Nat.mod_mod_of_dvd _ (by simp [U64.size, U64.numBits])
          case isFalse nextIsOutside =>
            have isTop : ¬(50 < offset.val ∧ limbIndex.val + 1 < 9) := by scalar_tac
            rw [WP.spec_ok, isJoinedByte, isShifted, limbValue, ite_eq_right isTop, Nat.or_zero]
        case isFalse fits =>
          have isWithin : ¬(50 < offset.val ∧ limbIndex.val + 1 < 9) := by scalar_tac
          rw [WP.spec_ok, isJoinedByte, isShifted, limbValue, ite_eq_right isWithin, Nat.or_zero]
      · intro joined isJoined
        step as ⟨lowByte, isLowByte⟩
        step as ⟨lastPlace, isLastPlace⟩
        step as ⟨place, isWrittenPlace⟩
        step as ⟨written, isWritten⟩
        step as ⟨next, isNext⟩
        refine ⟨by scalar_tac, fun below isBelow => ?_, by scalar_tac⟩
        rw [isWritten, setByte_getElem! _ _ _ _ (by scalar_tac)]
        split
        case isTrue isHere =>
          have isThisOne : below = position.val := by scalar_tac
          rw [isThisOne, ← isJoined, UScalar.cast_val_eq, isLowByte, and_mask_val (bits := 8) rfl]
          exact Nat.mod_mod _ _
        case isFalse isNotHere =>
          exact invariant.2 below (by scalar_tac)
    case isFalse isOutside =>
      rw [WP.spec_ok]
      exact fun below isBelow => invariant.2 below (by scalar_tac)
  · simp

/-- The numbers of 66 bytes, read from the last one. -/
theorem numbersOf_byte (bytes : Array U8 66#usize) (position : Nat) (isPosition : position < 66) :
    (numbersOf bytes)[(numbersOf bytes).length - 1 - position]! = (bytes.val[65 - position]!).val := by
  have hasLength : bytes.val.length = 66 := by scalar_tac
  have samePlace : (numbersOf bytes).length - 1 - position = 65 - position := by
    rw [numbersOf, List.length_map, hasLength]
  have isInside : 65 - position < bytes.val.length := by omega
  have isInNumbers : 65 - position < (numbersOf bytes).length := by rwa [numbersOf, List.length_map]
  rw [samePlace, getElem!_pos (numbersOf bytes) _ isInNumbers, getElem!_pos bytes.val _ isInside]
  simp [numbersOf]

/-- `to_bytes` never panics on a tight element, and gives the 66 bytes of its rest modulo p, the first one
weighing the most. -/
@[step]
theorem toBytes_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.to_bytes element
      ⦃ bytes => bigEndianValue (numbersOf bytes) = limbsValue (limbsOf element) % fieldPrime ⦄ := by
  have isShort : limbsValue (limbsOf element) % fieldPrime < 2 ^ 521 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : fieldPrime < 2 ^ 521)
  unfold field.FieldElement.to_bytes limb_layout.bytes_from_limbs
  step with canonicalLimbs_digits element isTight as ⟨canonical, areDigits⟩
  step with bytesFromLimbsLoop_spec canonical _ isShort areDigits as ⟨bytes, areBytes⟩
  have hasLength : (numbersOf bytes).length = 66 := by
    have hasLength : bytes.val.length = 66 := by scalar_tac
    rw [numbersOf, List.length_map, hasLength]
  rw [bigEndianValue_of_bytes _ fun position isPosition =>
    (numbersOf_byte bytes position (hasLength ▸ isPosition)).trans
      (areBytes position (hasLength ▸ isPosition)), hasLength]
  exact Nat.mod_eq_of_lt (Nat.lt_trans isShort (by decide))

/-! ## Reading -/

@[step]
theorem limbsFromBytesLoop_spec (bytes : Slice U8) (number : Nat) (hasLength : bytes.val.length = 66)
    (areBytes : ∀ position : Nat, position < 66 → (bytes.val[65 - position]!).val = byteOf number position) :
    limb_layout.limbs_from_bytes_loop bytes (Array.repeat 9#usize 0#u64) 0#usize
      ⦃ (limbs : Array U64 9#usize) => ∀ place : Nat, place < 9 →
        (limbs.val[place]!).val = digitOf (number % 2 ^ (8 * 66)) place ⦄ := by
  unfold limb_layout.limbs_from_bytes_loop
  apply loop.spec_decr_nat
    (measure := fun (_, position) => 66 - position.val)
    (inv := fun ((limbs, position) : Array U64 9#usize × Usize) =>
      position.val ≤ 66 ∧ ∀ place : Nat, place < 9 →
        (limbs.val[place]!).val = digitOf (number % 2 ^ (8 * position.val)) place)
  · intro (limbs, position) invariant
    unfold limb_layout.limbs_from_bytes_loop.body limb_layout.BITS_PER_BYTE limb_layout.LIMB_BITS
    simp only at *
    split
    case isTrue isInside =>
      have positionFits : position.val < 66 := by scalar_tac
      step as ⟨lastPlace, isLastPlace⟩
      step as ⟨place, isPlace⟩
      step as ⟨byte, isByte⟩
      step as ⟨wide, isWide⟩
      have wideValue : wide.val = byteOf number position.val := by
        have samePlace : place.val = 65 - position.val := by scalar_tac
        rw [isWide, U8.cast_U64_val_eq, isByte, ← areBytes position.val positionFits, ← samePlace,
          getElem!_pos bytes.val place.val (by omega)]
      step as ⟨bitPosition, isBitPosition⟩
      step as ⟨width, isWidth⟩
      have widthValue : width.val = 58 := by rw [isWidth]; exact usizeOfLimbBits
      step as ⟨limbIndex, isLimbIndex⟩
      rw [widthValue, isBitPosition] at isLimbIndex
      step as ⟨width1, isWidth1⟩
      have width1Value : width1.val = 58 := by rw [isWidth1]; exact usizeOfLimbBits
      step as ⟨offset, isOffset⟩
      rw [width1Value, isBitPosition] at isOffset
      have limbIsInside : limbIndex.val < 9 := by scalar_tac
      have offsetFits : offset.val < 58 := by omega
      have isHere := digitOf_byte_here (number := number) (position := position.val)
        (place := limbIndex.val) (offset := offset.val) (by omega)
      have isNextLimb := digitOf_byte_next (number := number) (position := position.val)
        (place := limbIndex.val) (offset := offset.val) (by omega) offsetFits
      have isElsewhere := fun (other : Nat) => digitOf_byte_elsewhere (number := number)
        (position := position.val) (place := limbIndex.val) (offset := offset.val) (by omega) offsetFits
        (other := other)
      -- The limb that the byte starts in.
      apply WP.spec_bind (Pₘ := fun started : Array U64 9#usize => ∀ place : Nat, place < 9 →
        (started.val[place]!).val = if place = limbIndex.val
          then digitOf (number % 2 ^ (8 * (position.val + 1))) place
          else digitOf (number % 2 ^ (8 * position.val)) place)
      · split
        case isTrue _ =>
          step as ⟨moved, isMoved⟩
          step as ⟨mask, isMask⟩
          step as ⟨kept, isKept⟩
          step as ⟨limb, isLimb⟩
          step as ⟨joined, isJoined⟩
          step as ⟨started, isStarted⟩
          rename_i other isOther
          rw [isStarted, set_getElem! _ _ _ _ limbIsInside]
          split
          case isTrue isThisLimb =>
            rw [isThisLimb, isHere, isJoined, UScalar.val_or, isLimb, getElem_eq_getElem!,
              invariant.2 _ limbIsInside, isKept, and_mask_val isMask, isMoved, wideValue]
            congr 1
            exact Nat.mod_mod_of_dvd _ (by simp [U64.size, U64.numBits])
          case isFalse _ => exact invariant.2 other isOther
        case isFalse isOutside => exact absurd limbIsInside (by scalar_tac)
      · intro started areStarted
        step as ⟨byteEnd, isByteEnd⟩
        step as ⟨width2, isWidth2⟩
        have width2Value : width2.val = 58 := by rw [isWidth2]; exact usizeOfLimbBits
        -- The next one, when the byte goes over.
        apply WP.spec_bind (Pₘ := fun finished : Array U64 9#usize => ∀ place : Nat, place < 9 →
          (finished.val[place]!).val = digitOf (number % 2 ^ (8 * (position.val + 1))) place)
        · split
          case isTrue spans =>
            have isShared : 50 < offset.val := by scalar_tac
            step as ⟨nextIndex, isNextIndex⟩
            split
            case isTrue nextIsInside =>
              step as ⟨width3, isWidth3⟩
              have width3Value : width3.val = 58 := by rw [isWidth3]; exact usizeOfLimbBits
              step as ⟨distance, isDistance⟩
              step as ⟨high, isHigh⟩
              step as ⟨limb, isLimb⟩
              step as ⟨joined, isJoined⟩
              step as ⟨finished, isFinished⟩
              rename_i other isOther
              have nextFits : limbIndex.val + 1 < 9 := by scalar_tac
              rw [isFinished, set_getElem! _ _ _ _ (by omega), isNextIndex]
              split
              case isTrue isThisLimb =>
                rw [isThisLimb, isNextLimb isShared, isJoined, UScalar.val_or, isLimb, getElem_eq_getElem!,
                  isNextIndex, areStarted _ nextFits, ite_eq_right (by omega), isHigh, wideValue, isDistance,
                  width3Value]
              case isFalse isNotNext =>
                rw [areStarted other isOther]
                split
                · rfl
                · exact (isElsewhere other (by assumption) fun isNext => absurd isNext isNotNext).symm
            case isFalse nextIsOutside =>
              rw [WP.spec_ok]
              intro other isOther
              rw [areStarted other isOther]
              split
              · rfl
              · exact (isElsewhere other (by assumption) fun isNext => by scalar_tac).symm
          case isFalse fits =>
            rw [WP.spec_ok]
            intro other isOther
            rw [areStarted other isOther]
            split
            · rfl
            · exact (isElsewhere other (by assumption) fun _ => by scalar_tac).symm
        · intro finished areFinished
          step as ⟨next, isNext⟩
          refine ⟨by scalar_tac, fun other isOther => ?_, by scalar_tac⟩
          rw [isNext]
          exact areFinished other isOther
    case isFalse isOutside =>
      have isOver : position.val = 66 := by scalar_tac
      rw [WP.spec_ok, ← isOver]
      exact invariant.2
  · simp only [UScalar.ofNatCore_val_eq, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
    refine ⟨by decide, fun place isPlace => ?_⟩
    rw [digitOf, Nat.zero_div, Nat.zero_mod]
    match place with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

/-- The words of 66 bytes are below 256. -/
theorem numbersOf_bytes_fit (bytes : Array U8 66#usize) : ∀ byte ∈ numbersOf bytes, byte < 256 := by
  intro byte isByte
  obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
  scalar_tac

/-- `from_trusted_bytes`, for 66 bytes, gives the limbs of their number. -/
@[step]
theorem fromTrustedBytes_spec (bytes : Array U8 66#usize)
    (isShort : bigEndianValue (numbersOf bytes) < 2 ^ 521) :
    field.FieldElement.from_trusted_bytes (Array.to_slice bytes)
      ⦃ element => limbsOf element = digitsOf (bigEndianValue (numbersOf bytes)) ⦄ := by
  have hasLength : bytes.val.length = 66 := by scalar_tac
  have hasNumbers : (numbersOf bytes).length = 66 := by rw [numbersOf, List.length_map, hasLength]
  unfold field.FieldElement.from_trusted_bytes limb_layout.limbs_from_bytes
  step with limbsFromBytesLoop_spec (Array.to_slice bytes) (bigEndianValue (numbersOf bytes))
    (by rwa [Array.val_to_slice])
    (fun position isPosition => by
      rw [Array.val_to_slice, ← numbersOf_byte bytes position isPosition]
      exact (byteOf_bigEndianValue (numbersOf_bytes_fit bytes) position (by omega)).symm)
    as ⟨limbs, areDigits⟩
  refine (numbersOf_eq_map areDigits).trans ?_
  rw [Nat.mod_eq_of_lt (Nat.lt_trans isShort (by decide))]
  rfl

/-- The digits of a number of 521 bits are a tight element. -/
theorem digitsOf_isTight {number : Nat} (isShort : number < 2 ^ 521) : IsTight (digitsOf number) := by
  refine ⟨by simp [digitsOf, limbCount], fun place isPlace => ?_⟩
  have isBelowNine : place < 9 := by simpa [digitsOf] using isPlace
  rw [← getElem!_pos, digitsOf_getElem! _ isBelowNine, tightBound]
  split
  case isTrue isTop =>
    have isTopPlace : place = 8 := isTop
    rw [isTopPlace]
    exact Nat.lt_trans (digitOf_top isShort).2 (by decide)
  case isFalse _ => exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide)

/-! ## Below the prime -/

@[step]
theorem isBelowPrimeLoop_spec (bytes : Array U8 66#usize) :
    field.is_below_prime_loop bytes false 1#usize
      ⦃ answer => answer = true ↔
        ∃ place : Nat, 1 ≤ place ∧ place < 66 ∧ (bytes.val[place]!).val ≠ 255 ⦄ := by
  unfold field.is_below_prime_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 66 - place.val)
    (inv := fun ((hasSmaller, place) : Bool × Usize) =>
      1 ≤ place.val ∧ place.val ≤ 66 ∧
      (hasSmaller = true ↔
        ∃ below : Nat, 1 ≤ below ∧ below < place.val ∧ (bytes.val[below]!).val ≠ 255))
  · intro (hasSmaller, place) invariant
    unfold field.is_below_prime_loop.body field.FIELD_BYTES limb_layout.NUMBER_BYTES field.PRIME_OTHER_BYTE
    simp only at *
    obtain ⟨isAfterFirst, isAtMostEnd, isAnswer⟩ := invariant
    split
    case isTrue isInside =>
      have placeFits : place.val < 66 := by scalar_tac
      have onePlaceMore :
          (∃ below : Nat, 1 ≤ below ∧ below < place.val + 1 ∧ (bytes.val[below]!).val ≠ 255)
          ↔ hasSmaller = true ∨ (bytes.val[place.val]!).val ≠ 255 := by
        rw [isAnswer]
        constructor
        · rintro ⟨below, isAbove, isBelow, isSmaller⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp isBelow with isEarlier | isHere
          · exact Or.inl ⟨below, isAbove, isEarlier, isSmaller⟩
          · exact Or.inr (isHere ▸ isSmaller)
        · rintro (⟨below, isAbove, isEarlier, isSmaller⟩ | isSmaller)
          · exact ⟨below, isAbove, by omega, isSmaller⟩
          · exact ⟨place.val, isAfterFirst, by omega, isSmaller⟩
      apply WP.spec_bind (Pₘ := fun answer : Bool =>
        answer = true ↔ hasSmaller = true ∨ (bytes.val[place.val]!).val ≠ 255)
      · split
        case isTrue holds =>
          rw [WP.spec_ok]
          exact iff_of_true rfl (Or.inl holds)
        case isFalse fails =>
          step as ⟨byte, isByte⟩
          have byteValue : byte.val = (bytes.val[place.val]!).val := by
            rw [isByte, getElem!_pos bytes.val place.val (by scalar_tac)]
          rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, byteValue]
          exact ⟨Or.inr, fun isSmaller => isSmaller.resolve_left fails⟩
      · intro answer isNewAnswer
        step as ⟨next, isNext⟩
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [isNewAnswer, isNext, onePlaceMore]
    case isFalse isOutside =>
      have isEnd : place.val = 66 := by scalar_tac
      rw [isEnd] at isAnswer
      rw [WP.spec_ok]
      exact isAnswer
  · simp

/-- The bytes of the prime: a one, then 65 times 255. -/
theorem isBelowPrime_iff (bytes : Array U8 66#usize) :
    bigEndianValue (numbersOf bytes) < fieldPrime ↔
      (bytes.val[0]!).val = 0 ∨ ((bytes.val[0]!).val = 1 ∧
        ∃ place : Nat, 1 ≤ place ∧ place < 66 ∧ (bytes.val[place]!).val ≠ 255) := by
  have hasLength : bytes.val.length = 66 := by scalar_tac
  obtain ⟨first, lowerBytes, isWhole⟩ := List.exists_cons_of_length_pos (by omega : 0 < bytes.val.length)
  have hasLower : lowerBytes.length = 65 := by simpa [isWhole] using hasLength
  have lowerFit : ∀ byte ∈ lowerBytes.map (·.val), byte < 256 := by
    intro byte isByte
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
    scalar_tac
  obtain ⟨isBelow, isLargest⟩ := bigEndianValue_largest lowerFit
  rw [List.length_map, hasLower] at isBelow isLargest
  have isValue : bigEndianValue (numbersOf bytes)
      = first.val * 256 ^ 65 + bigEndianValue (lowerBytes.map (·.val)) := by
    rw [numbersOf, isWhole, List.map_cons, bigEndianValue_cons, List.length_map, hasLower]
  have someSmaller : (∃ place : Nat, 1 ≤ place ∧ place < 66 ∧ (bytes.val[place]!).val ≠ 255)
      ↔ bigEndianValue (lowerBytes.map (·.val)) + 1 ≠ 256 ^ 65 := by
    rw [ne_eq, isLargest, isWhole]
    constructor
    · rintro ⟨place, isAfterFirst, isPlace, isSmaller⟩ areLargest
      obtain ⟨below, rfl⟩ : ∃ below, place = below + 1 := ⟨place - 1, by omega⟩
      have isInside : below < lowerBytes.length := by omega
      rw [List.getElem!_cons_succ, getElem!_pos lowerBytes below isInside] at isSmaller
      exact isSmaller (areLargest _ (List.mem_map_of_mem (List.getElem_mem isInside)))
    · intro someIsSmaller
      by_contra noneIsSmaller
      refine someIsSmaller fun byte isByte => ?_
      obtain ⟨word, isWord, rfl⟩ := List.mem_map.mp isByte
      obtain ⟨below, isInside, rfl⟩ := List.getElem_of_mem isWord
      by_contra isSmaller
      refine noneIsSmaller ⟨below + 1, by omega, by omega, ?_⟩
      rwa [List.getElem!_cons_succ, getElem!_pos lowerBytes below isInside]
  rw [isValue, someSmaller, isWhole]
  have weight : fieldPrime + 1 = 2 * 256 ^ 65 := by decide
  generalize bigEndianValue (lowerBytes.map (·.val)) = lower at *
  generalize 256 ^ 65 = unit at *
  simp only [List.getElem!_cons_zero]
  rcases (by omega : first.val = 0 ∨ first.val = 1 ∨ 2 ≤ first.val) with isZero | isOne | isMore
  · rw [isZero]
    omega
  · rw [isOne]
    omega
  · have isTooMuch : 2 * unit ≤ first.val * unit := Nat.mul_le_mul_right unit isMore
    omega

@[step]
theorem isBelowPrime_spec (bytes : Array U8 66#usize) :
    field.is_below_prime bytes
      ⦃ answer => answer = true ↔ bigEndianValue (numbersOf bytes) < fieldPrime ⦄ := by
  unfold field.is_below_prime field.PRIME_FIRST_BYTE
  rw [isBelowPrime_iff]
  step as ⟨first, isFirst⟩
  have firstValue : first.val = (bytes.val[0]!).val := by
    rw [isFirst, getElem!_pos bytes.val 0 (by scalar_tac)]
  rw [← firstValue]
  split
  case isTrue isNotOne =>
    have isNotOneValue : first.val ≠ 1 := by simpa [UScalar.eq_equiv] using isNotOne
    rw [WP.spec_ok, decide_eq_true_iff]
    constructor
    · intro isSmaller
      exact Or.inl (by scalar_tac)
    · rintro (isZero | ⟨isOne, _⟩)
      · scalar_tac
      · exact absurd isOne isNotOneValue
  case isFalse isOne =>
    have isOneValue : first.val = 1 := by simpa [UScalar.eq_equiv] using isOne
    step as ⟨answer, isAnswer⟩
    rw [isAnswer, isOneValue]
    simp

/-- `from_bytes` never panics. It accepts 66 bytes exactly when their number is below p, and gives the tight
element whose limbs stand for this number. -/
@[step]
theorem fromBytes_spec (bytes : Array U8 66#usize) :
    field.FieldElement.from_bytes bytes
      ⦃ element => match element with
        | some element => bigEndianValue (numbersOf bytes) < fieldPrime ∧ IsTight (limbsOf element) ∧
            limbsValue (limbsOf element) = bigEndianValue (numbersOf bytes)
        | none => fieldPrime ≤ bigEndianValue (numbersOf bytes) ⦄ := by
  unfold field.FieldElement.from_bytes
  step as ⟨isBelow, isAnswer⟩
  split
  case isTrue holds =>
    have isBelowPrime := isAnswer.mp holds
    have isShort : bigEndianValue (numbersOf bytes) < 2 ^ 521 := Nat.lt_trans isBelowPrime (by decide)
    step as ⟨slice, isSlice⟩
    rw [isSlice]
    step as ⟨element, areDigits⟩
    rw [areDigits]
    exact ⟨isBelowPrime, digitsOf_isTight isShort, limbsValue_digitsOf isShort⟩
  case isFalse fails =>
    rw [WP.spec_ok]
    exact Nat.le_of_not_lt fun isBelowPrime => fails (isAnswer.mpr isBelowPrime)

end P521Schnorr.Rust
