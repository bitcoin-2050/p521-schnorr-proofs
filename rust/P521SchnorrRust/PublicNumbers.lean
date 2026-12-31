/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.EncodingsSignature

/-!
# The bits of a public number in Rust

`PublicNumber` of src/wnaf.rs, as Aeneas translated it: nine words of 64 bits read from bytes, and the bits that
the verification takes in them.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The number has 576 bits: its powers of two are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The words hold this number, of 576 bits at most. -/
def HoldsNumber (words : wnaf.PublicNumber) (number : Nat) : Prop :=
  number < 2 ^ 576 ∧ ∀ place : Nat, place < 9 →
    (words.words.val[place]!).val = number / 2 ^ (64 * place) % 2 ^ 64

/-! ## Reading -/

/-- A byte put above the bytes already read. -/
theorem word_with_byte {number position place : Nat} (byte : Nat)
    (isByte : byte = number / 2 ^ (8 * position) % 2 ^ 8) :
    number % 2 ^ (8 * (position + 1)) / 2 ^ (64 * place) % 2 ^ 64 =
      if place = position / 8 then
        number % 2 ^ (8 * position) / 2 ^ (64 * place) % 2 ^ 64 ||| byte <<< (8 * (position % 8)) % 2 ^ 64
      else number % 2 ^ (8 * position) / 2 ^ (64 * place) % 2 ^ 64 := by
  have byteBit (bit : Nat) : byte.testBit bit = (decide (bit < 8) && number.testBit (8 * position + bit)) := by
    rw [isByte, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm bit]
  split
  case isTrue isHere =>
    subst isHere
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, byteBit]
    by_cases isInWord : bit < 64
    · by_cases isRead : bit < 8 * (position % 8)
      · have isBelow : bit + 64 * (position / 8) < 8 * position := by omega
        have isBelowNext : bit + 64 * (position / 8) < 8 * (position + 1) := by omega
        simp [isInWord, isBelow, isBelowNext, Nat.not_le.mpr isRead]
      · have isNotBelow : ¬bit + 64 * (position / 8) < 8 * position := by omega
        have isReached : 8 * (position % 8) ≤ bit := by omega
        have samePlace : 8 * position + (bit - 8 * (position % 8)) = bit + 64 * (position / 8) := by omega
        have sameBound : (bit - 8 * (position % 8) < 8) ↔ bit + 64 * (position / 8) < 8 * (position + 1) := by omega
        simp [isInWord, isNotBelow, isReached, samePlace, sameBound]
    · simp [isInWord]
  case isFalse isElsewhere =>
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases isInWord : bit < 64
    · have sameBound : (bit + 64 * place < 8 * (position + 1)) ↔ bit + 64 * place < 8 * position := by omega
      simp [isInWord, sameBound]
    · simp [isInWord]

theorem fromBytesLoop_spec (bytes : Slice U8) (hasRoom : bytes.val.length ≤ 72) :
    wnaf.PublicNumber.from_bytes_loop bytes (Array.repeat 9#usize 0#u64) 0#usize
      ⦃ (words : Array U64 9#usize) => ∀ place : Nat, place < 9 →
        (words.val[place]!).val = bigEndianValue (bytesOf bytes) / 2 ^ (64 * place) % 2 ^ 64 ⦄ := by
  have areBytes : ∀ byte ∈ bytesOf bytes, byte < 256 := by
    intro byte isByte
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
    scalar_tac
  have isWhole : bigEndianValue (bytesOf bytes) < 2 ^ (8 * bytes.val.length) := by
    have isBelow := (bigEndianValue_largest areBytes).1
    rwa [bytesOf_length, (by decide : 256 = 2 ^ 8), ← Nat.pow_mul] at isBelow
  unfold wnaf.PublicNumber.from_bytes_loop
  apply loop.spec_decr_nat
    (measure := fun (_, position) => bytes.val.length - position.val)
    (inv := fun ((words, position) : Array U64 9#usize × Usize) => position.val ≤ bytes.val.length ∧
      ∀ place : Nat, place < 9 → (words.val[place]!).val =
        bigEndianValue (bytesOf bytes) % 2 ^ (8 * position.val) / 2 ^ (64 * place) % 2 ^ 64)
  · intro (words, position) invariant
    unfold wnaf.PublicNumber.from_bytes_loop.body wnaf.WORD_COUNT wnaf.WORD_BYTES
    simp only at *
    obtain ⟨isAtMostEnd, areWords⟩ := invariant
    split
    case isTrue isInside =>
      have isPosition : position.val < bytes.val.length := by scalar_tac
      step as ⟨limit, isLimit⟩
      split
      case isTrue isInWords =>
        step as ⟨lastPlace, isLastPlace⟩
        step as ⟨bytePlace, isBytePlace⟩
        step as ⟨byte, isByte⟩
        simp only [lift, bind_ok]
        step as ⟨rank, isRank⟩
        step as ⟨shift, isShift⟩
        step as ⟨moved, isMoved⟩
        step as ⟨wordPlace, isWordPlace⟩
        step as ⟨word, isWord⟩
        step as ⟨written, isWritten⟩
        step as ⟨next, isNext⟩
        have isInPlaces : wordPlace.val < (9#usize : Usize).val := by
          rw [isWordPlace]
          have : (9#usize : Usize).val = 9 := rfl
          omega
        have bytesLength : (Slice.len bytes).val = bytes.val.length := Slice.len_val bytes
        have samePlace : bytePlace.val = bytes.val.length - 1 - position.val := by omega
        have byteValue : byte.val = bigEndianValue (bytesOf bytes) / 2 ^ (8 * position.val) % 2 ^ 8 := by
          have isRead := byteOf_bigEndianValue areBytes position.val (by rwa [bytesOf_length])
          rw [byteOf, bytesOf_length, getElem!_pos (bytesOf bytes) _ (by rw [bytesOf_length]; omega)] at isRead
          rw [isRead, isByte]
          simp only [bytesOf, List.getElem_map, samePlace]
        refine ⟨by omega, fun place isPlace => ?_, by omega⟩
        rw [isNext, word_with_byte byte.val byteValue, isWritten, setWord_getElem! _ _ _ _ isInPlaces, isWordPlace]
        split
        case isTrue isHere =>
          have isWordValue : word.val = bigEndianValue (bytesOf bytes) % 2 ^ (8 * position.val) / 2 ^ (64 * place) %
              2 ^ 64 := by
            rw [isWord, getElem_eq_getElem!, ← areWords place isPlace, isHere, isWordPlace]
          have wordSize : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [UScalar.val_or, isWordValue, isMoved, isShift, isRank, wordSize, core.convert.num.FromU64U8.from_val_eq]
        case isFalse isElsewhere => exact areWords place isPlace
      case isFalse isOutside => exact absurd isPosition (by scalar_tac)
    case isFalse isOutside =>
      have isEnd : position.val = bytes.val.length := by scalar_tac
      rw [WP.spec_ok]
      rw [isEnd, Nat.mod_eq_of_lt isWhole] at areWords
      exact areWords
  · refine ⟨Nat.zero_le _, fun place isPlace => ?_⟩
    have isNothing : bigEndianValue (bytesOf bytes) % 2 ^ (8 * 0) / 2 ^ (64 * place) % 2 ^ 64 = 0 := by
      rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_div, Nat.zero_mod]
    refine Eq.trans ?_ isNothing.symm
    match place with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

/-- `from_bytes` never panics on at most 72 bytes, and holds their number, the first byte weighing the most. -/
@[step]
theorem publicNumberFromBytes_spec (bytes : Slice U8) (hasRoom : bytes.val.length ≤ 72) :
    wnaf.PublicNumber.from_bytes bytes ⦃ words => HoldsNumber words (bigEndianValue (bytesOf bytes)) ⦄ := by
  have areBytes : ∀ byte ∈ bytesOf bytes, byte < 256 := by
    intro byte isByte
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
    scalar_tac
  unfold wnaf.PublicNumber.from_bytes
  step with fromBytesLoop_spec bytes hasRoom as ⟨words, areWords⟩
  refine ⟨Nat.lt_of_lt_of_le (bigEndianValue_largest areBytes).1 ?_, areWords⟩
  rw [bytesOf_length]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hasRoom) (by decide)

/-! ## The words -/

/-- `word` never panics: past the end there is a zero, and the number has no bit there. -/
@[step]
theorem word_spec (words : wnaf.PublicNumber) (number : Nat) (holds : HoldsNumber words number) (place : Usize) :
    wnaf.PublicNumber.word words place ⦃ word => word.val = number / 2 ^ (64 * place.val) % 2 ^ 64 ⦄ := by
  unfold wnaf.PublicNumber.word wnaf.WORD_COUNT
  split
  case isTrue isInside =>
    have isPlace : place.val < 9 := by scalar_tac
    step as ⟨word, isWord⟩
    rw [isWord, getElem_eq_getElem!]
    exact holds.2 place.val isPlace
  case isFalse isOutside =>
    have isPast : 9 ≤ place.val := by scalar_tac
    have isShort : number < 2 ^ (64 * place.val) :=
      Nat.lt_of_lt_of_le holds.1 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [WP.spec_ok, Nat.div_eq_of_lt isShort]
    rfl

/-- `count` words from the place `first` hold the number between these places. -/
theorem slice_spec (words : wnaf.PublicNumber) (number : Nat) (holds : HoldsNumber words number)
    (first count : Usize) (isFirst : first.val ≤ 9) (isCount : count.val ≤ 9) :
    wnaf.PublicNumber.slice words first count ⦃ part =>
      HoldsNumber part (number / 2 ^ (64 * first.val) % 2 ^ (64 * count.val)) ⦄ := by
  unfold wnaf.PublicNumber.slice wnaf.PublicNumber.slice_loop
  apply WP.spec_bind (Pₘ := fun (part : Array U64 9#usize) => ∀ place : Nat, place < 9 → (part.val[place]!).val =
    if place < count.val then number / 2 ^ (64 * (first.val + place)) % 2 ^ 64 else 0)
  · apply loop.spec_decr_nat
      (measure := fun (_, place) => count.val - place.val)
      (inv := fun ((part, place) : Array U64 9#usize × Usize) => place.val ≤ count.val ∧
        ∀ below : Nat, below < 9 → (part.val[below]!).val =
          if below < place.val then number / 2 ^ (64 * (first.val + below)) % 2 ^ 64 else 0)
    · intro (part, place) invariant
      unfold wnaf.PublicNumber.slice_loop.body
      simp only at *
      obtain ⟨isAtMostCount, areWords⟩ := invariant
      split
      case isTrue isInside =>
        have isPlace : place.val < count.val := by scalar_tac
        step as ⟨source, isSource⟩
        step with word_spec words number holds source as ⟨word, isWord⟩
        step as ⟨written, isWritten⟩
        step as ⟨next, isNext⟩
        refine ⟨by omega, fun below isBelow => ?_, by omega⟩
        rw [isWritten, setWord_getElem! _ _ _ _ (by change place.val < 9; omega)]
        by_cases isHere : below = place.val
        · rw [ite_eq_left isHere, ite_eq_left (by omega), isWord, isSource, isHere]
        · rw [ite_eq_right isHere, areWords below isBelow]
          have sameBound : below < next.val ↔ below < place.val := by omega
          simp only [sameBound]
      case isFalse isOutside =>
        have isEnd : place.val = count.val := by scalar_tac
        rw [WP.spec_ok, ← isEnd]
        exact areWords
    · refine ⟨Nat.zero_le _, fun place isPlace => ?_⟩
      match place with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  · intro part areWords
    rw [WP.spec_ok]
    refine ⟨Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega)),
      fun place isPlace => ?_⟩
    rw [areWords place isPlace]
    apply Nat.eq_of_testBit_eq
    intro bit
    split
    case isTrue isInside =>
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases isInWord : bit < 64
      · have isInPart : bit + 64 * place < 64 * count.val := by omega
        have sameBit : bit + 64 * (first.val + place) = bit + 64 * place + 64 * first.val := by omega
        simp [isInWord, isInPart, sameBit]
      · simp [isInWord]
    case isFalse isOutside =>
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
      have isPast : ¬bit + 64 * place < 64 * count.val := by omega
      simp [isPast]

/-! ## The bits -/

/-- Up to 16 bits taken in one word or in two. -/
theorem bits_of_words {number start count : Nat} (isCount : count ≤ 16) :
    (number / 2 ^ (64 * (start / 64)) % 2 ^ 64 / 2 ^ (start % 64) |||
        (number / 2 ^ (64 * (start / 64 + 1)) % 2 ^ 64) <<< (64 - start % 64) % 2 ^ 64) % 2 ^ count =
      number / 2 ^ start % 2 ^ count := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases isInCount : bit < count
  · by_cases isInFirst : bit + start % 64 < 64
    · have isNotInSecond : ¬64 - start % 64 ≤ bit := by omega
      have samePlace : bit + start % 64 + 64 * (start / 64) = bit + start := by omega
      simp [isInCount, isInFirst, isNotInSecond, samePlace]
    · have isInSecond : 64 - start % 64 ≤ bit := by omega
      have isInWord : bit < 64 := by omega
      have isInWordToo : bit - (64 - start % 64) < 64 := by omega
      have samePlace : bit - (64 - start % 64) + 64 * (start / 64 + 1) = bit + start := by omega
      simp [isInCount, isInFirst, isInSecond, isInWord, isInWordToo, samePlace]
  · simp [isInCount]

/-- The same bits when they start with a word. -/
theorem bits_of_word {number start count : Nat} (isCount : count ≤ 16) (noShift : start % 64 = 0) :
    number / 2 ^ (64 * (start / 64)) % 2 ^ 64 / 2 ^ (start % 64) % 2 ^ count = number / 2 ^ start % 2 ^ count := by
  have samePlace : 64 * (start / 64) = start := by omega
  rw [noShift, samePlace, Nat.pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

/-- A word below `2^16` is the same number in the signed type. -/
theorem smallCast_val (word : U64) (isSmall : word.val < 2 ^ 16) :
    (UScalar.hcast IScalarTy.I32 word).val = (word.val : Int) := by
  have isCast := UScalar.hcast_inBounds_spec IScalarTy.I32 word (by scalar_tac)
  rwa [lift, WP.spec_ok] at isCast

/-- `bits` never panics for 1 to 16 bits, and gives the bits of the number from the place `start`. -/
@[step]
theorem bits_spec (words : wnaf.PublicNumber) (number : Nat) (holds : HoldsNumber words number)
    (start count : Usize) (isCount : count.val ≤ 16) (hasRoom : start.val ≤ 2 ^ 20) :
    wnaf.PublicNumber.bits words start count ⦃ bits => bits.val = ((number / 2 ^ start.val % 2 ^ count.val : Nat) : Int) ⦄ := by
  unfold wnaf.PublicNumber.bits wnaf.WORD_BITS
  step as ⟨wordPlace, isWordPlace⟩
  step as ⟨shift, isShift⟩
  step with word_spec words number holds wordPlace as ⟨low, isLow⟩
  step as ⟨lowBits, areLowBits⟩
  have wordSize : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have shiftFits : shift.val < 64 := by omega
  rw [Nat.shiftRight_eq_div_pow, isLow, isWordPlace, isShift] at areLowBits
  apply WP.spec_bind (Pₘ := fun joined : U64 =>
    joined.val % 2 ^ count.val = number / 2 ^ start.val % 2 ^ count.val)
  · split
    case isTrue hasShift =>
      step as ⟨nextPlace, isNextPlace⟩
      step with word_spec words number holds nextPlace as ⟨high, isHigh⟩
      step as ⟨distance, isDistance⟩
      step as ⟨highBits, areHighBits⟩
      rw [UScalar.val_or, areLowBits, areHighBits, isHigh, isNextPlace, isDistance, isWordPlace, isShift, wordSize]
      exact bits_of_words isCount
    case isFalse noShift =>
      have isZero : shift.val = 0 := by simpa [UScalar.eq_equiv] using noShift
      rw [WP.spec_ok, areLowBits]
      exact bits_of_word isCount (by omega)
  · intro joined isJoined
    step as ⟨power, isPower⟩
    have powerFits : 2 ^ count.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) isCount
    have powerValue : power.val = 2 ^ count.val := by
      rw [isPower, wordSize, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt powerFits (by decide))
    have isPositive : 0 < 2 ^ count.val := Nat.two_pow_pos _
    step as ⟨mask, isMask⟩
    simp only [lift, bind_ok, WP.spec_ok]
    have keptValue : (joined &&& mask).val = number / 2 ^ start.val % 2 ^ count.val := by
      rw [← isJoined]
      exact and_mask_val (by rw [isMask, powerValue])
    have keptFits : number / 2 ^ start.val % 2 ^ count.val < 2 ^ count.val := Nat.mod_lt _ isPositive
    rw [smallCast_val _ (by rw [keptValue]; omega), keptValue]

end P521Schnorr.Rust
