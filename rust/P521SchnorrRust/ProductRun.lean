/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.ProductSum

/-!
# The run of doublings of the verification in Rust

`add_multiple`, `add_chunk_term` and `run` of src/verify_multiply.rs, as Aeneas translated them: from the highest digit
down, the sum is doubled, then each number adds the multiple that its digit asks for.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

variable {E : Type} [AddCommGroup E] {value : CurvePoint → E}

/-! ## The term of a digit -/

theorem negate_gives (isGroup : IsCurveGroup value) {jacobian : point.JacobianPoint} {element : E}
    (gives : Gives value jacobian element) :
    point.JacobianPoint.negate jacobian ⦃ result => Gives value result (-element) ⦄ := by
  obtain ⟨curvePoint, standsFor, isElement⟩ := gives
  apply WP.spec_mono (jacobianNegate_spec jacobian curvePoint standsFor)
  intro result isResult
  exact ⟨_, isResult, by rw [isGroup.opposite standsFor.2.2.2.1, isElement]⟩

theorem affineNegate_gives (isGroup : IsCurveGroup value) {affine : point.AffinePoint} {element : E}
    (gives : AffineGives value affine element) :
    point.AffinePoint.negate affine ⦃ result => AffineGives value result (-element) ⦄ := by
  obtain ⟨curvePoint, isPoint, isElement⟩ := gives
  apply WP.spec_mono (affineNegate_spec affine curvePoint isPoint)
  intro result isResult
  exact ⟨_, isResult, by rw [isGroup.opposite isPoint.2.2.1, isElement]⟩

/-- A digit that is not zero is odd: its size is `2 place + 1`, and the place is in the table. -/
theorem digit_place {window : Nat} {digit : Int} (isWindow : 2 ≤ window) (isDigit : IsDigit window digit)
    (isNotZero : digit ≠ 0) :
    digit.natAbs = 2 * (digit.natAbs / 2) + 1 ∧ digit.natAbs / 2 < 2 ^ (window - 2) := by
  obtain ⟨isOdd, isAbove, isBelow⟩ := isDigit.resolve_left isNotZero
  have isTwice : (2 : Int) ^ (window - 1) = 2 * ((2 ^ (window - 2) : Nat) : Int) := by
    have isNext : window - 1 = window - 2 + 1 := by omega
    rw [isNext, pow_succ]
    push_cast
    ring
  rw [isTwice] at isAbove isBelow
  generalize 2 ^ (window - 2) = half at *
  omega

/-- The multiple by a digit is the one by its size, or the opposite. -/
theorem digit_smul (digit : Int) (element : E) :
    digit • element = if 0 < digit then digit.natAbs • element else -(digit.natAbs • element) := by
  split
  case isTrue isPositive =>
    rw [← natCast_zsmul, Int.natAbs_of_nonneg (le_of_lt isPositive)]
  case isFalse isNegative =>
    rw [← natCast_zsmul, ← neg_zsmul, Int.ofNat_natAbs_of_nonpos (not_lt.mp isNegative), neg_neg]

/-- `add_multiple` never panics on a digit of the window, and adds the multiple that it asks for. -/
theorem addMultiple_spec (isGroup : IsCurveGroup value) {mode : verify_multiply.AdditionMode}
    {sum : verify_multiply.RunningSum} {element base : E} (isSum : IsSum value mode sum element)
    (table : Array point.JacobianPoint 8#usize)
    (isTable : ∀ place < 8, ∃ entry, table.val[place]? = some entry ∧ Gives value entry ((2 * place + 1) • base))
    (digit : I16) (isDigit : IsDigit 5 digit.val) :
    verify_multiply.RunningSum.add_multiple sum table digit mode
      ⦃ result => IsSum value mode result (element + digit.val • base) ⦄ := by
  have isZeroIff : digit = 0#i16 ↔ digit.val = 0 := by rw [IScalar.eq_equiv]; rfl
  have isPositiveIff : digit > 0#i16 ↔ 0 < digit.val := Iff.rfl
  unfold verify_multiply.RunningSum.add_multiple
  split
  case isTrue isZero =>
    rw [WP.spec_ok, isZeroIff.mp isZero, zero_zsmul, add_zero]
    exact isSum
  case isFalse isNotZero =>
    obtain ⟨isSize, isInTable⟩ := digit_place (by decide) isDigit (mt isZeroIff.mpr isNotZero)
    have hasTable : table.val.length = 8 := table.property
    step as ⟨place, isPlace⟩
    have placeFits : place.val < 8 := by rw [isPlace]; exact isInTable
    obtain ⟨known, isKnown, gives⟩ := isTable place.val placeFits
    step as ⟨entry, isEntry⟩
    have isSameEntry : entry = known := by
      have isInside : place.val < table.val.length := by omega
      rw [List.getElem?_eq_getElem isInside, Option.some.injEq] at isKnown
      rw [isEntry, isKnown]
    subst isSameEntry
    have isMultiple : (2 * place.val + 1) • base = digit.val.natAbs • base := by rw [isPlace, ← isSize]
    rw [isMultiple] at gives
    rw [digit_smul]
    split
    case isTrue isPositive =>
      rw [ite_eq_left (isPositiveIff.mp isPositive)]
      exact sumAdd_spec isGroup isSum gives
    case isFalse isNegative =>
      rw [ite_eq_right (mt isPositiveIff.mpr isNegative)]
      step with negate_gives isGroup gives as ⟨opposite, oppositeGives⟩
      exact sumAdd_spec isGroup isSum oppositeGives

/-! ## The term of a chunk of the number that multiplies G -/

/-- The window of the digits of each chunk. -/
def chunkWindow (chunk : Nat) : Nat := if chunk = 2 then 5 else 10

/-- The digits of the three chunks, place by place. -/
def HoldDigits (chunks : Array (Array I16 257#usize) 3#usize) (digitOf : Nat → Nat → Int) : Prop :=
  ∀ chunk < 3, ∃ digits, chunks.val[chunk]? = some digits ∧ ∀ place < 257, digitAt digits place = digitOf chunk place

@[step]
theorem fullChunkEntries_spec : tables.FULL_CHUNK_ENTRIES ⦃ count => count.val = 256 ⦄ := by
  unfold tables.FULL_CHUNK_ENTRIES tables.FULL_CHUNK_WINDOW
  step as ⟨shift, isShift⟩
  have shiftValue : shift.val = 8 := by omega
  have shiftFits : shift.val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with isSmall | isLarge <;> omega
  step as ⟨count, isCount⟩
  have sizeValue : 2 ^ 32 ≤ Usize.size := by
    rcases System.Platform.numBits_eq with isSmall | isLarge <;> simp [Usize.size, Usize.numBits, *]
  rw [isCount, shiftValue]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) sizeValue)

/-- `add_chunk_term` never panics, and adds the multiple of `2^(256 chunk) G` that the digit asks for. -/
theorem addChunkTerm_spec (isGroup : IsCurveGroup value) {mode : verify_multiply.AdditionMode}
    {sum : verify_multiply.RunningSum} {element : E} (isSum : IsSum value mode sum element)
    (plan : verify_multiply.MultiplicationPlan) (digitOf : Nat → Nat → Int)
    (holdDigits : HoldDigits plan.chunk_digits digitOf) (chunk place : Usize) (isChunk : chunk.val < 3)
    (isPlace : place.val < 257) (isDigit : IsDigit (chunkWindow chunk.val) (digitOf chunk.val place.val)) :
    verify_multiply.MultiplicationPlan.add_chunk_term plan sum chunk place mode ⦃ result =>
      IsSum value mode result
        (element + digitOf chunk.val place.val • 2 ^ (256 * chunk.val) • value basePoint) ⦄ := by
  obtain ⟨digits, isDigits, areDigits⟩ := holdDigits chunk.val isChunk
  have hasChunks : plan.chunk_digits.val.length = 3 := plan.chunk_digits.property
  unfold verify_multiply.MultiplicationPlan.add_chunk_term
  step as ⟨found, isFound⟩
  have isSameDigits : found = digits := by
    have isInside : chunk.val < plan.chunk_digits.val.length := by omega
    rw [List.getElem?_eq_getElem isInside, Option.some.injEq] at isDigits
    rw [isFound, isDigits]
  subst isSameDigits
  step as ⟨digit, isDigitRead⟩
  have digitValue : digit.val = digitOf chunk.val place.val := by
    have hasDigits : found.val.length = 257 := found.property
    rw [← areDigits place.val isPlace, digitAt, isDigitRead, getElem!_pos found.val place.val (by omega)]
  rw [← digitValue] at isDigit ⊢
  have isZeroIff : digit = 0#i16 ↔ digit.val = 0 := by rw [IScalar.eq_equiv]; rfl
  have isPositiveIff : digit > 0#i16 ↔ 0 < digit.val := Iff.rfl
  split
  case isTrue isZero =>
    rw [WP.spec_ok, isZeroIff.mp isZero, zero_zsmul, add_zero]
    exact isSum
  case isFalse isNotZero =>
    have isWindow : 2 ≤ chunkWindow chunk.val := by unfold chunkWindow; split <;> decide
    obtain ⟨isSize, isInTable⟩ := digit_place isWindow isDigit (mt isZeroIff.mpr isNotZero)
    have isInChunk : digit.val.natAbs / 2 < 256 ∧ 256 * chunk.val + digit.val.natAbs / 2 < 520 := by
      unfold chunkWindow at isInTable
      split at isInTable <;> omega
    step as ⟨entryCount, isEntryCount⟩
    step as ⟨tableStart, isTableStart⟩
    step as ⟨table, isTable⟩
    have hasTable : table.val.length = 520 := table.property
    step as ⟨entryPlace, isEntryPlace⟩
    step as ⟨tablePlace, isTablePlace⟩
    obtain ⟨known, isKnown, isPoint⟩ := isTable chunk.val (digit.val.natAbs / 2) isChunk isInChunk.1 isInChunk.2
    have samePlace : tablePlace.val = 256 * chunk.val + digit.val.natAbs / 2 := by
      rw [isTablePlace, isTableStart, isEntryCount, isEntryPlace, Nat.mul_comm]
    step as ⟨entry, isEntry⟩
    have isSameEntry : entry = known := by
      have isInside : 256 * chunk.val + digit.val.natAbs / 2 < table.val.length := by omega
      rw [List.getElem?_eq_getElem isInside, Option.some.injEq] at isKnown
      rw [isEntry, ← isKnown]
      simp only [samePlace]
    subst isSameEntry
    have gives : AffineGives value entry (digit.val.natAbs • 2 ^ (256 * chunk.val) • value basePoint) := by
      refine ⟨_, isPoint, ?_⟩
      rw [isGroup.multiple _ basePoint_isOnCurve, ← isSize, mul_nsmul']
    rw [digit_smul]
    split
    case isTrue isPositive =>
      rw [ite_eq_left (isPositiveIff.mp isPositive)]
      exact sumAddAffine_spec isGroup isSum gives
    case isFalse isNegative =>
      rw [ite_eq_right (mt isPositiveIff.mpr isNegative)]
      step with affineNegate_gives isGroup gives as ⟨opposite, oppositeGives⟩
      exact sumAddAffine_spec isGroup isSum oppositeGives

end P521Schnorr.Rust
