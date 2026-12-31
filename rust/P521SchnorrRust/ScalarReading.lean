/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Field

/-!
# The reading of a scalar in Rust

`from_bytes` of src/scalar.rs and what it calls, as Aeneas translated them: 66 bytes are a scalar exactly when
their number is below n, and nothing is reduced.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The mask of two answers -/

/-- `and` is yes when both masks are. -/
@[step]
theorem maskAnd_spec {isFirst isSecond : Prop} (first second : constant_time.Mask) (firstIsMask : IsMaskOf isFirst first)
    (secondIsMask : IsMaskOf isSecond second) :
    constant_time.Mask.and first second ⦃ mask => IsMaskOf (isFirst ∧ isSecond) mask ⦄ := by
  unfold constant_time.Mask.and
  simp only [lift, bind_ok, WP.spec_ok, IsMaskOf]
  rw [UScalar.bv_and]
  constructor
  · rintro ⟨firstHolds, secondHolds⟩
    rw [firstIsMask.1 firstHolds, secondIsMask.1 secondHolds, BitVec.allOnes_and]
  · intro fails
    by_cases firstHolds : isFirst
    · rw [secondIsMask.2 fun secondHolds => fails ⟨firstHolds, secondHolds⟩]
      exact BitVec.and_zero
    · rw [firstIsMask.2 firstHolds]
      exact BitVec.zero_and

/-! ## The subtraction that says which number is smaller -/

/-- One limb less another and a borrow, in a word that wraps: the top bit says that it went below zero, and the
low bits are those of the difference with the borrow of the next limb. -/
theorem borrowed_word {minuend subtrahend borrow : Nat} (minuendFits : minuend < 2 ^ 58)
    (subtrahendFits : subtrahend < 2 ^ 58) (isBit : borrow ≤ 1) :
    let wrapped := (2 ^ 64 - borrow + (2 ^ 64 - subtrahend + minuend) % 2 ^ 64) % 2 ^ 64
    wrapped / 2 ^ 63 ≤ 1 ∧ minuend + wrapped / 2 ^ 63 * 2 ^ 58 = wrapped % 2 ^ 58 + subtrahend + borrow := by
  intro wrapped
  omega

theorem wrappingSub_val (left right : U64) :
    (core.num.U64.wrapping_sub left right).val = (2 ^ 64 - right.val + left.val) % 2 ^ 64 :=
  BitVec.toNat_sub left.bv right.bv

/-- Nine limbs, all taken. -/
theorem valueBelow_nine (limbs : Array U64 9#usize) : valueBelow (numbersOf limbs) 9 = limbsValue (numbersOf limbs) := by
  rw [valueBelow, List.take_of_length_le (by simp [numbersOf])]

/-- The limbs below a place stand for a number below the unit of this place. -/
theorem valueBelow_lt (limbs : Array U64 9#usize)
    (limbsFit : ∀ place : Nat, place < 9 → (limbs.val[place]!).val < 2 ^ 58) {place : Nat} (isPlace : place ≤ 9) :
    valueBelow (numbersOf limbs) place < 2 ^ (limbBits * place) := by
  induction place with
  | zero => simp [valueBelow, limbsValue]
  | succ below isInduction =>
    have isBelow : below < 9 := by omega
    rw [valueBelow_succ _ _ (by simpa [numbersOf] using isBelow), numbersOf_getElem! _ _ isBelow,
      Nat.mul_add limbBits below 1, Nat.pow_add]
    have limbFits : (limbs.val[below]!).val + 1 ≤ 2 ^ (limbBits * 1) := limbsFit below isBelow
    have isInductionHere := isInduction (by omega)
    calc valueBelow (numbersOf limbs) below + (limbs.val[below]!).val * 2 ^ (limbBits * below)
        < 2 ^ (limbBits * below) + (limbs.val[below]!).val * 2 ^ (limbBits * below) := by omega
      _ = 2 ^ (limbBits * below) * ((limbs.val[below]!).val + 1) := by ring
      _ ≤ 2 ^ (limbBits * below) * 2 ^ (limbBits * 1) := Nat.mul_le_mul_left _ limbFits

/-- One limb more: the new borrow says which number is smaller. -/
theorem borrow_decides {minuendBelow subtrahendBelow unit minuend subtrahend borrow newBorrow kept : Nat}
    (minuendIsBelow : minuendBelow < unit) (subtrahendIsBelow : subtrahendBelow < unit) (isBit : borrow ≤ 1)
    (isSmaller : borrow = 1 ↔ minuendBelow < subtrahendBelow)
    (isBorrowed : newBorrow ≤ 1 ∧ minuend + newBorrow * 2 ^ 58 = kept + subtrahend + borrow) (isKept : kept < 2 ^ 58) :
    newBorrow = 1 ↔ minuendBelow + minuend * unit < subtrahendBelow + subtrahend * unit := by
  obtain ⟨isNewBit, isBalance⟩ := isBorrowed
  constructor
  · intro isOne
    rw [isOne] at isBalance
    have isNotLarger : minuend + 1 ≤ subtrahend + borrow := by omega
    have isScaled := Nat.mul_le_mul_right unit isNotLarger
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at isScaled
    rcases (by omega : borrow = 0 ∨ borrow = 1) with isZero | isOne
    · rw [isZero, Nat.zero_mul] at isScaled
      omega
    · have isBelow := isSmaller.mp isOne
      rw [isOne, Nat.one_mul] at isScaled
      omega
  · intro isBelow
    by_contra isNotOne
    have isZero : newBorrow = 0 := by omega
    rw [isZero] at isBalance
    have isLarger : subtrahend + borrow ≤ minuend := by omega
    have isScaled := Nat.mul_le_mul_right unit isLarger
    rw [Nat.add_mul] at isScaled
    rcases (by omega : borrow = 0 ∨ borrow = 1) with isZero | isOne
    · have isNotBelow := mt isSmaller.mpr (by omega)
      rw [isZero, Nat.zero_mul] at isScaled
      omega
    · rw [isOne, Nat.one_mul] at isScaled
      omega

/-- `subtract_limbs` never panics on limbs of 58 bits. Its borrow is 1 exactly when the first number is the
smaller. -/
@[step]
theorem subtractLimbsLoop_spec (minuend subtrahend : Array U64 9#usize)
    (minuendFits : ∀ place : Nat, place < 9 → (minuend.val[place]!).val < 2 ^ 58)
    (subtrahendFits : ∀ place : Nat, place < 9 → (subtrahend.val[place]!).val < 2 ^ 58) :
    scalar.subtract_limbs_loop minuend subtrahend (Array.repeat 9#usize 0#u64) 0#u64 0#usize
      ⦃ (_, borrow) => borrow.val ≤ 1 ∧
        (borrow.val = 1 ↔ limbsValue (numbersOf minuend) < limbsValue (numbersOf subtrahend)) ⦄ := by
  unfold scalar.subtract_limbs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, place) => 9 - place.val)
    (inv := fun ((_, borrow, place) : Array U64 9#usize × U64 × Usize) => place.val ≤ 9 ∧ borrow.val ≤ 1 ∧
      (borrow.val = 1 ↔
        valueBelow (numbersOf minuend) place.val < valueBelow (numbersOf subtrahend) place.val))
  · intro (difference, borrow, place) invariant
    unfold scalar.subtract_limbs_loop.body limb_layout.LIMB_COUNT scalar.WORD_TOP_BIT
    simp only at *
    obtain ⟨isAtMostNine, isBit, isSmaller⟩ := invariant
    split
    case isTrue isInside =>
      have isPlace : place.val < 9 := by scalar_tac
      step as ⟨minuendLimb, isMinuendLimb⟩
      step as ⟨subtrahendLimb, isSubtrahendLimb⟩
      simp only [lift, bind_ok]
      rw [getElem_eq_getElem!] at isMinuendLimb isSubtrahendLimb
      have isBorrowed := borrowed_word (minuendFits place.val isPlace) (subtrahendFits place.val isPlace) isBit
      rw [← isMinuendLimb, ← isSubtrahendLimb] at isBorrowed
      have wrappedValue : (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub minuendLimb subtrahendLimb) borrow).val =
          (2 ^ 64 - borrow.val + (2 ^ 64 - subtrahendLimb.val + minuendLimb.val) % 2 ^ 64) % 2 ^ 64 := by
        rw [wrappingSub_val, wrappingSub_val]
      step as ⟨newBorrow, isNewBorrow⟩
      step as ⟨mask, isMask⟩
      step as ⟨written, isWritten⟩
      step as ⟨next, isNext⟩
      have newBorrowValue : newBorrow.val =
          (2 ^ 64 - borrow.val + (2 ^ 64 - subtrahendLimb.val + minuendLimb.val) % 2 ^ 64) % 2 ^ 64 / 2 ^ 63 := by
        rw [isNewBorrow, Nat.shiftRight_eq_div_pow, wrappedValue]
      simp only at isBorrowed
      rw [← newBorrowValue] at isBorrowed
      have hasMinuend : place.val < (numbersOf minuend).length := by simpa [numbersOf] using isPlace
      have hasSubtrahend : place.val < (numbersOf subtrahend).length := by simpa [numbersOf] using isPlace
      refine ⟨by scalar_tac, isBorrowed.1, ?_, by scalar_tac⟩
      rw [isNext, valueBelow_succ _ _ hasMinuend, valueBelow_succ _ _ hasSubtrahend, numbersOf_getElem! _ _ isPlace,
        numbersOf_getElem! _ _ isPlace, ← isMinuendLimb, ← isSubtrahendLimb]
      exact borrow_decides (valueBelow_lt minuend minuendFits isAtMostNine)
        (valueBelow_lt subtrahend subtrahendFits isAtMostNine) isBit isSmaller isBorrowed
          (Nat.mod_lt _ (by decide))
    case isFalse isOutside =>
      have isEnd : place.val = 9 := by scalar_tac
      rw [WP.spec_ok]
      rw [isEnd, valueBelow_nine, valueBelow_nine] at isSmaller
      exact ⟨isBit, isSmaller⟩
  · simp [valueBelow, limbsValue]

/-! ## The scalar -/

/-- `limbs_from_bytes`, for any 66 bytes, gives the nine lowest limbs of their number. -/
theorem limbsFromBytes_spec (bytes : Array U8 66#usize) :
    limb_layout.limbs_from_bytes 9#usize (Array.to_slice bytes) ⦃ (limbs : Array U64 9#usize) =>
      numbersOf limbs = digitsOf (bigEndianValue (numbersOf bytes)) ⦄ := by
  have hasLength : bytes.val.length = 66 := by scalar_tac
  have hasNumbers : (numbersOf bytes).length = 66 := by rw [numbersOf, List.length_map, hasLength]
  have isWhole : bigEndianValue (numbersOf bytes) < 2 ^ (8 * 66) := by
    have isBelow := (bigEndianValue_largest (numbersOf_bytes_fit bytes)).1
    rw [hasNumbers] at isBelow
    exact Nat.lt_of_lt_of_le isBelow (by decide)
  unfold limb_layout.limbs_from_bytes
  apply WP.spec_mono (limbsFromBytesLoop_spec (Array.to_slice bytes) (bigEndianValue (numbersOf bytes))
    (by rwa [Array.val_to_slice])
    (fun position isPosition => by
      rw [Array.val_to_slice, ← numbersOf_byte bytes position isPosition]
      exact (byteOf_bigEndianValue (numbersOf_bytes_fit bytes) position (by omega)).symm))
  intro limbs areDigits
  rw [Nat.mod_eq_of_lt isWhole] at areDigits
  exact numbersOf_eq_map areDigits

/-- The limbs of the order n in the crate. -/
theorem orderLimbs_spec : curve.ORDER_LIMBS ⦃ limbs => numbersOf limbs = digitsOf groupOrder ⦄ := by
  have isOrder : bigEndianValue (numbersOf curve.ORDER_BYTES) = groupOrder := by
    unfold curve.ORDER_BYTES
    decide
  unfold curve.ORDER_LIMBS
  simp only [lift, bind_ok]
  apply WP.spec_mono (limbsFromBytes_spec curve.ORDER_BYTES)
  intro limbs areDigits
  rw [areDigits, isOrder]

/-- The limbs of a number have 58 bits. -/
theorem digits_fit {limbs : Array U64 9#usize} {number : Nat} (areDigits : numbersOf limbs = digitsOf number) :
    ∀ place : Nat, place < 9 → (limbs.val[place]!).val < 2 ^ 58 := by
  intro place isPlace
  rw [← numbersOf_getElem! _ _ isPlace, areDigits, digitsOf_getElem! _ isPlace, digitOf]
  exact Nat.mod_lt _ (by decide)

/-- `from_bytes` never panics. It accepts 66 bytes exactly when their number is below n, and gives the reduced scalar
whose limbs stand for this number: nothing is reduced. -/
@[step]
theorem scalarFromBytes_spec (bytes : Array U8 66#usize) :
    scalar.Scalar.from_bytes bytes
      ⦃ result => match result with
        | some scalar => bigEndianValue (numbersOf bytes) < groupOrder ∧ IsReduced groupOrder (numbersOf scalar.limbs) ∧
            limbsValue (numbersOf scalar.limbs) = bigEndianValue (numbersOf bytes)
        | none => groupOrder ≤ bigEndianValue (numbersOf bytes) ⦄ := by
  unfold scalar.Scalar.from_bytes
  step as ⟨first, isFirst⟩
  step as ⟨extraBits, areExtraBits⟩
  simp only [lift, bind_ok]
  step as ⟨noExtraBit, isExtraMask⟩
  step with limbsFromBytes_spec bytes as ⟨limbs, areDigits⟩
  step with orderLimbs_spec as ⟨orderLimbs, areOrderDigits⟩
  unfold scalar.subtract_limbs
  step with subtractLimbsLoop_spec limbs orderLimbs (digits_fit areDigits) (digits_fit areOrderDigits)
    as ⟨difference, borrow, isBit, isSmaller⟩
  step as ⟨isBelowOrder, isBorrowMask⟩
  step with maskAnd_spec noExtraBit isBelowOrder isExtraMask isBorrowMask as ⟨both, isBothMask⟩
  step with isYes_spec both isBothMask as ⟨answer, isAnswer⟩
  have hasLength : bytes.val.length = 66 := by scalar_tac
  obtain ⟨firstByte, lowerBytes, isWhole⟩ := List.exists_cons_of_length_pos (by omega : 0 < bytes.val.length)
  have hasLower : lowerBytes.length = 65 := by simpa [isWhole] using hasLength
  have isValue : bigEndianValue (numbersOf bytes) = first.val * 256 ^ 65 + bigEndianValue (lowerBytes.map (·.val)) := by
    have isFirstByte : first = firstByte := by rw [isFirst]; simp [isWhole]
    rw [numbersOf, isWhole, List.map_cons, bigEndianValue_cons, List.length_map, hasLower, isFirstByte]
  have lowerFits : bigEndianValue (lowerBytes.map (·.val)) < 256 ^ 65 := by
    have isBelow := (bigEndianValue_largest (bytes := lowerBytes.map (·.val)) (by
      intro byte isByte
      obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
      scalar_tac)).1
    rwa [List.length_map, hasLower] at isBelow
  have extraBitsValue : (core.convert.num.FromU64U8.from extraBits).val = first.val / 2 := by
    rw [core.convert.num.FromU64U8.from_val_eq, areExtraBits, Nat.shiftRight_eq_div_pow]
  have orderValue : limbsValue (numbersOf orderLimbs) = groupOrder := by
    rw [areOrderDigits]
    exact limbsValue_digitsOf (by decide)
  have highUnit : 2 ^ 521 = 2 * 256 ^ 65 := by decide
  rw [extraBitsValue, isSmaller, orderValue] at isAnswer
  have limbsValueWhenShort (isShort : bigEndianValue (numbersOf bytes) < 2 ^ 521) :
      limbsValue (numbersOf limbs) = bigEndianValue (numbersOf bytes) := by
    rw [areDigits]
    exact limbsValue_digitsOf isShort
  split
  case isTrue holds =>
    rw [WP.spec_ok]
    obtain ⟨noExtra, isBelow⟩ := isAnswer.mp holds
    have isShort : bigEndianValue (numbersOf bytes) < 2 ^ 521 := by
      rw [isValue, highUnit]
      have firstFits : first.val ≤ 1 := by omega
      have isScaled := Nat.mul_le_mul_right (256 ^ 65) firstFits
      omega
    have isNumber := limbsValueWhenShort isShort
    have isBelowNumber : bigEndianValue (numbersOf bytes) < groupOrder := by rwa [← isNumber]
    refine ⟨isBelowNumber, ⟨by simp [numbersOf, limbCount], fun limb isLimb => ?_, isBelow⟩, isNumber⟩
    rw [areDigits] at isLimb
    obtain ⟨place, _, rfl⟩ := List.mem_map.mp isLimb
    exact Nat.mod_lt _ (by decide)
  case isFalse fails =>
    rw [WP.spec_ok]
    by_contra isBelow
    have isBelowNumber : bigEndianValue (numbersOf bytes) < groupOrder := Nat.lt_of_not_le isBelow
    have isShort : bigEndianValue (numbersOf bytes) < 2 ^ 521 := Nat.lt_trans isBelowNumber (by decide)
    refine fails (isAnswer.mpr ⟨?_, by rwa [limbsValueWhenShort isShort]⟩)
    rw [isValue, highUnit] at isShort
    by_contra hasExtra
    have isLarge := Nat.mul_le_mul_right (256 ^ 65) (by omega : 2 ≤ first.val)
    omega

end P521Schnorr.Rust
