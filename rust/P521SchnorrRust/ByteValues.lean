/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Digits

/-!
# The bytes of a number, the first one weighing the most

How the bytes of a number and its limbs of 58 bits hold the same bits. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

/-- The byte of a number at a position, counted from the lowest one. -/
def byteOf (number position : Nat) : Nat := number / 2 ^ (8 * position) % 2 ^ 8

/-- One more byte at the end. -/
theorem bigEndianValue_append (bytes : List Nat) (last : Nat) :
    bigEndianValue (bytes ++ [last]) = 256 * bigEndianValue bytes + last := by
  simp [bigEndianValue]

/-- The byte above the lowest one is the one of the number without its lowest byte. -/
theorem byteOf_succ (number position : Nat) : byteOf number (position + 1) = byteOf (number / 256) position := by
  rw [byteOf, byteOf, Nat.div_div_eq_div_mul, Nat.mul_add 8 position 1, Nat.pow_add, Nat.mul_comm (2 ^ _)]

/-- Bytes that are those of a number, position by position, stand for its rest. -/
theorem bigEndianValue_of_bytes {bytes : List Nat} (number : Nat)
    (areBytes : ∀ position < bytes.length, bytes[bytes.length - 1 - position]! = byteOf number position) :
    bigEndianValue bytes = number % 256 ^ bytes.length := by
  induction bytes using List.reverseRecOn generalizing number with
  | nil => simp [bigEndianValue, Nat.mod_one]
  | append_singleton higherBytes last recursion =>
    have isLast : last = byteOf number 0 := by
      simpa using areBytes 0 (by simp)
    have areHigher : ∀ position < higherBytes.length,
        higherBytes[higherBytes.length - 1 - position]! = byteOf (number / 256) position := by
      intro position isPosition
      have isNext := areBytes (position + 1) (by simpa using isPosition)
      rw [byteOf_succ] at isNext
      rw [← isNext, List.length_append, List.length_singleton]
      have samePlace : higherBytes.length + 1 - 1 - (position + 1) = higherBytes.length - 1 - position := by
        omega
      have isInside : higherBytes.length - 1 - position < higherBytes.length := by omega
      rw [samePlace]
      simp [List.getElem?_append_left isInside]
    rw [bigEndianValue_append, recursion _ areHigher, isLast, List.length_append, List.length_singleton,
      Nat.pow_succ', Nat.mod_mul, byteOf]
    simp [Nat.add_comm]

/-- The bytes that a number was read from. -/
theorem byteOf_bigEndianValue {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256) (position : Nat)
    (isPosition : position < bytes.length) :
    byteOf (bigEndianValue bytes) position = bytes[bytes.length - 1 - position]! := by
  induction bytes using List.reverseRecOn generalizing position with
  | nil => simp at isPosition
  | append_singleton higherBytes last recursion =>
    have lastFits : last < 256 := areBytes last (by simp)
    rw [bigEndianValue_append]
    match position with
    | 0 =>
      simp [byteOf, Nat.mod_eq_of_lt lastFits]
    | below + 1 =>
      have isBelow : below < higherBytes.length := by simpa using isPosition
      have isHigher := recursion (fun byte isByte => areBytes byte (by simp [isByte])) below isBelow
      have withoutLast : (256 * bigEndianValue higherBytes + last) / 256 = bigEndianValue higherBytes := by omega
      rw [byteOf_succ, withoutLast, isHigher, List.length_append, List.length_singleton]
      have samePlace : higherBytes.length + 1 - 1 - (below + 1) = higherBytes.length - 1 - below := by omega
      have isInside : higherBytes.length - 1 - below < higherBytes.length := by omega
      rw [samePlace]
      simp [List.getElem?_append_left isInside]

/-! ## The first byte, and the largest number -/

/-- The first byte weighs the most. -/
theorem bigEndianValue_cons (first : Nat) (lowerBytes : List Nat) :
    bigEndianValue (first :: lowerBytes) = first * 256 ^ lowerBytes.length + bigEndianValue lowerBytes := by
  induction lowerBytes using List.reverseRecOn with
  | nil => simp [bigEndianValue]
  | append_singleton higherBytes last recursion =>
    rw [← List.cons_append, bigEndianValue_append, recursion, bigEndianValue_append, List.length_append,
      List.length_singleton, Nat.pow_succ]
    ring

/-- The largest number of some bytes is the one whose bytes are all 255. -/
theorem bigEndianValue_largest {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256) :
    bigEndianValue bytes < 256 ^ bytes.length ∧
      (bigEndianValue bytes + 1 = 256 ^ bytes.length ↔ ∀ byte ∈ bytes, byte = 255) := by
  induction bytes using List.reverseRecOn with
  | nil => simp [bigEndianValue]
  | append_singleton higherBytes last recursion =>
    have lastFits : last < 256 := areBytes last (by simp)
    obtain ⟨isBelow, isLargest⟩ := recursion fun byte isByte => areBytes byte (by simp [isByte])
    rw [bigEndianValue_append, List.length_append, List.length_singleton, Nat.pow_succ]
    refine ⟨by omega, ?_⟩
    have splitQuestion : 256 * bigEndianValue higherBytes + last + 1 = 256 ^ higherBytes.length * 256
        ↔ bigEndianValue higherBytes + 1 = 256 ^ higherBytes.length ∧ last = 255 := by omega
    rw [splitQuestion, isLargest]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨areLargest, isLargestLast⟩ byte (isHigher | isLast)
      · exact areLargest byte isHigher
      · exact isLast ▸ isLargestLast
    · intro areLargest
      exact ⟨fun byte isByte => areLargest byte (Or.inl isByte), areLargest last (Or.inr rfl)⟩

/-! ## The bits -/

theorem testBit_digitOf (number place bit : Nat) :
    (digitOf number place).testBit bit = (decide (bit < 58) && number.testBit (58 * place + bit)) := by
  rw [digitOf, limbBits, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

theorem testBit_byteOf (number position bit : Nat) :
    (byteOf number position).testBit bit = (decide (bit < 8) && number.testBit (8 * position + bit)) := by
  rw [byteOf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

/-! ## One more byte -/

/-- The bits of a limb, when only the bytes below a position are known. -/
theorem testBit_digitOf_low (number known place bit : Nat) :
    (digitOf (number % 2 ^ known) place).testBit bit
      = (decide (bit < 58) && (decide (58 * place + bit < known) && number.testBit (58 * place + bit))) := by
  rw [testBit_digitOf, Nat.testBit_mod_two_pow]

/-- The limb that a byte starts in. -/
theorem digitOf_byte_here {number position place offset : Nat} (isPlace : 8 * position = 58 * place + offset) :
    digitOf (number % 2 ^ (8 * (position + 1))) place
      = digitOf (number % 2 ^ (8 * position)) place ||| byteOf number position <<< offset % 2 ^ 58 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_or, testBit_digitOf_low, testBit_digitOf_low, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    testBit_byteOf]
  by_cases isInLimb : bit < 58
  · by_cases isKnown : 58 * place + bit < 8 * position
    · have isStillKnown : 58 * place + bit < 8 * (position + 1) := by omega
      have isBeforeByte : ¬bit ≥ offset := by omega
      simp [isInLimb, isKnown, isStillKnown, isBeforeByte]
    · have isInByteOrAbove : bit ≥ offset := by omega
      have sameBit : 8 * position + (bit - offset) = 58 * place + bit := by omega
      have sameBound : (58 * place + bit < 8 * (position + 1)) = (bit - offset < 8) := by
        apply propext
        omega
      simp [isInLimb, isKnown, isInByteOrAbove, sameBit, sameBound]
  · simp [isInLimb]

/-- The next limb, for a byte that two limbs share. -/
theorem digitOf_byte_next {number position place offset : Nat} (isPlace : 8 * position = 58 * place + offset)
    (offsetFits : offset < 58) (isShared : 50 < offset) :
    digitOf (number % 2 ^ (8 * (position + 1))) (place + 1)
      = digitOf (number % 2 ^ (8 * position)) (place + 1) ||| byteOf number position >>> (58 - offset) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_or, testBit_digitOf_low, testBit_digitOf_low, Nat.testBit_shiftRight, testBit_byteOf]
  have isUnknown : ¬58 * (place + 1) + bit < 8 * position := by omega
  have sameBit : 8 * position + (58 - offset + bit) = 58 * (place + 1) + bit := by omega
  have sameBound : (58 * (place + 1) + bit < 8 * (position + 1)) = (58 - offset + bit < 8) := by
    apply propext
    omega
  by_cases isInByte : 58 - offset + bit < 8
  · have isInLimb : bit < 58 := by omega
    simp [isInLimb, isUnknown, sameBit, sameBound, isInByte]
  · simp [isUnknown, sameBound, isInByte]

/-- Every other limb. -/
theorem digitOf_byte_elsewhere {number position place offset : Nat}
    (isPlace : 8 * position = 58 * place + offset) (offsetFits : offset < 58)
    {other : Nat} (isNotHere : other ≠ place) (isNotNext : other = place + 1 → offset ≤ 50) :
    digitOf (number % 2 ^ (8 * (position + 1))) other = digitOf (number % 2 ^ (8 * position)) other := by
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [testBit_digitOf_low, testBit_digitOf_low]
  by_cases isInLimb : bit < 58
  · have sameBound : (58 * other + bit < 8 * (position + 1)) = (58 * other + bit < 8 * position) := by
      apply propext
      omega
    simp [isInLimb, sameBound]
  · simp [isInLimb]

end P521Schnorr
