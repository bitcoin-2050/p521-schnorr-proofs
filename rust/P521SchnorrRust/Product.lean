/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.ProductRun

/-!
# The multiplication of the verification in Rust

`MultiplicationPlan::new`, `MultiplicationPlan::run` and `generator_minus_point` of src/verify_multiply.rs, as Aeneas
translated them: the result is `s G - e P`, whatever the point and the two numbers.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- Three chunks of 256 bits: their powers of two are computed, not left as they are written.
set_option exponentiation.threshold 800

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

variable {E : Type} [AddCommGroup E] {value : CurvePoint → E}

/-! ## The run -/

/-- What the digits from the place `start` up stand for, in the group: those of e for `base`, and those of each chunk of
s for its multiple of G. -/
def partialProduct (value : CurvePoint → E) (base : E) (pointDigitOf : Nat → Int) (chunkDigitOf : Nat → Nat → Int)
    (start : Nat) : E :=
  digitsValue pointDigitOf start (257 - start) • base +
    ∑ chunk ∈ Finset.range 3,
      digitsValue (chunkDigitOf chunk) start (257 - start) • 2 ^ (256 * chunk) • value basePoint

/-- One place lower: twice the sum, and the term of each digit. -/
theorem partialProduct_step (value : CurvePoint → E) (base : E) (pointDigitOf : Nat → Int)
    (chunkDigitOf : Nat → Nat → Int) {place : Nat} (isPlace : place < 257) :
    partialProduct value base pointDigitOf chunkDigitOf place =
      partialProduct value base pointDigitOf chunkDigitOf (place + 1) +
        partialProduct value base pointDigitOf chunkDigitOf (place + 1) + pointDigitOf place • base +
        ∑ chunk ∈ Finset.range 3, chunkDigitOf chunk place • 2 ^ (256 * chunk) • value basePoint := by
  have isNext : 257 - place = 257 - (place + 1) + 1 := by omega
  simp only [partialProduct, isNext, digitsValue, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  generalize (2 : Nat) ^ (256 * 0) • value basePoint = first
  generalize (2 : Nat) ^ (256 * 1) • value basePoint = second
  generalize (2 : Nat) ^ (256 * 2) • value basePoint = third
  module

/-- The digits of a plan: they are in their windows, and zero from the place `digitCount` up. -/
structure ArePlannedDigits (pointDigits : Array I16 257#usize) (chunkDigits : Array (Array I16 257#usize) 3#usize)
    (digitCount : Nat) (pointDigitOf : Nat → Int) (chunkDigitOf : Nat → Nat → Int) : Prop where
  pointDigits : ∀ place < 257, digitAt pointDigits place = pointDigitOf place
  chunkDigits : HoldDigits chunkDigits chunkDigitOf
  pointWindow : ∀ place < 257, IsDigit 5 (pointDigitOf place)
  chunkWindows : ∀ chunk < 3, ∀ place < 257, IsDigit (chunkWindow chunk) (chunkDigitOf chunk place)
  isCount : digitCount ≤ 257
  pointEnd : ∀ place < 257, digitCount ≤ place → pointDigitOf place = 0
  chunkEnd : ∀ chunk < 3, ∀ place < 257, digitCount ≤ place → chunkDigitOf chunk place = 0

theorem runChunks_spec (isGroup : IsCurveGroup value) {mode : verify_multiply.AdditionMode}
    {sum : verify_multiply.RunningSum} {element : E} (isSum : IsSum value mode sum element)
    (table : Array point.JacobianPoint 8#usize) (pointDigits : Array I16 257#usize)
    (chunkDigits : Array (Array I16 257#usize) 3#usize) (digitCount place : Usize) (isPlace : place.val < 257)
    (chunkDigitOf : Nat → Nat → Int) (holdDigits : HoldDigits chunkDigits chunkDigitOf)
    (areDigits : ∀ chunk < 3, IsDigit (chunkWindow chunk) (chunkDigitOf chunk place.val)) :
    verify_multiply.MultiplicationPlan.run_loop0_loop0 table pointDigits chunkDigits digitCount mode sum place 0#usize
      ⦃ result => IsSum value mode result (element + ∑ chunk ∈ Finset.range 3,
        chunkDigitOf chunk place.val • 2 ^ (256 * chunk) • value basePoint) ⦄ := by
  unfold verify_multiply.MultiplicationPlan.run_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, chunk) => 3 - chunk.val)
    (inv := fun ((current, chunk) : verify_multiply.RunningSum × Usize) => chunk.val ≤ 3 ∧
      IsSum value mode current (element + ∑ earlier ∈ Finset.range chunk.val,
        chunkDigitOf earlier place.val • 2 ^ (256 * earlier) • value basePoint))
  · intro (current, chunk) invariant
    unfold verify_multiply.MultiplicationPlan.run_loop0_loop0.body tables.CHUNK_COUNT
    simp only at *
    obtain ⟨isAtMostEnd, isCurrent⟩ := invariant
    split
    case isTrue isInside =>
      have isChunk : chunk.val < 3 := by scalar_tac
      step with addChunkTerm_spec isGroup isCurrent
        { point_table := table, point_digits := pointDigits, chunk_digits := chunkDigits, digit_count := digitCount }
        chunkDigitOf holdDigits chunk place isChunk isPlace (areDigits chunk.val isChunk) as ⟨added, isAdded⟩
      step as ⟨next, isNext⟩
      refine ⟨by omega, ?_, by omega⟩
      rwa [isNext, Finset.sum_range_succ, ← add_assoc]
    case isFalse isOutside =>
      have isEnd : chunk.val = 3 := by scalar_tac
      rw [isEnd] at isCurrent
      rw [WP.spec_ok]
      exact isCurrent
  · refine ⟨by decide, ?_⟩
    change IsSum value mode sum (element + ∑ earlier ∈ Finset.range 0, _)
    rwa [Finset.sum_range_zero, add_zero]

/-- `run` never panics. With the additions that have every case it gives the whole product; with the short ones it gives
the product or infinity. -/
theorem run_spec (isGroup : IsCurveGroup value) (plan : verify_multiply.MultiplicationPlan)
    (mode : verify_multiply.AdditionMode) (base : E) (pointDigitOf : Nat → Int) (chunkDigitOf : Nat → Nat → Int)
    (isTable : ∀ place < 8, ∃ entry, plan.point_table.val[place]? = some entry ∧
      Gives value entry ((2 * place + 1) • base))
    (areDigits : ArePlannedDigits plan.point_digits plan.chunk_digits plan.digit_count.val pointDigitOf chunkDigitOf) :
    verify_multiply.MultiplicationPlan.run plan mode ⦃ result => ∃ curvePoint, StandsFor result curvePoint ∧
      (value curvePoint = partialProduct value base pointDigitOf chunkDigitOf 0 ∨
        (mode = .Unchecked ∧ curvePoint = .infinity)) ⦄ := by
  unfold verify_multiply.MultiplicationPlan.run
  step with empty_spec isGroup mode as ⟨empty, isEmpty⟩
  apply WP.spec_bind (Pₘ := fun sum => IsSum value mode sum (partialProduct value base pointDigitOf chunkDigitOf 0))
  · unfold verify_multiply.MultiplicationPlan.run_loop0
    apply loop.spec_decr_nat
      (measure := fun (_, place) => place.val)
      (inv := fun ((sum, place) : verify_multiply.RunningSum × Usize) => place.val ≤ 257 ∧
        IsSum value mode sum (partialProduct value base pointDigitOf chunkDigitOf place.val))
    · intro (sum, place) invariant
      unfold verify_multiply.MultiplicationPlan.run_loop0.body
      simp only at *
      obtain ⟨isAtMostEnd, isSum⟩ := invariant
      split
      case isTrue isInside =>
        have isPositive : 0 < place.val := by scalar_tac
        step as ⟨below, isBelow⟩
        have isPlace : below.val < 257 := by omega
        have isAbove : place.val = below.val + 1 := by omega
        step with sumDouble_spec isGroup isSum as ⟨doubled, isDoubled⟩
        step as ⟨digit, isDigitRead⟩
        have digitValue : digit.val = pointDigitOf below.val := by
          have hasDigits : plan.point_digits.val.length = 257 := plan.point_digits.property
          rw [← areDigits.pointDigits below.val isPlace, digitAt, isDigitRead,
            getElem!_pos plan.point_digits.val below.val (by omega)]
        step with addMultiple_spec isGroup isDoubled plan.point_table isTable digit
          (by rw [digitValue]; exact areDigits.pointWindow below.val isPlace) as ⟨added, isAdded⟩
        step with runChunks_spec isGroup isAdded plan.point_table plan.point_digits plan.chunk_digits
          plan.digit_count below isPlace chunkDigitOf areDigits.chunkDigits
          (fun chunk isChunk => areDigits.chunkWindows chunk isChunk below.val isPlace) as ⟨result, isResult⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [partialProduct_step value base pointDigitOf chunkDigitOf isPlace, ← isAbove, ← digitValue]
        exact isResult
      case isFalse isOutside =>
        have isEnd : place.val = 0 := by scalar_tac
        rw [isEnd] at isSum
        rw [WP.spec_ok]
        exact isSum
    · refine ⟨areDigits.isCount, ?_⟩
      have isNothing : partialProduct value base pointDigitOf chunkDigitOf plan.digit_count.val = 0 := by
        have isCount := areDigits.isCount
        rw [partialProduct, digitsValue_zero _ _ fun place isAbove isBelow =>
          areDigits.pointEnd place (by omega) isAbove, zero_zsmul, zero_add]
        refine Finset.sum_eq_zero fun chunk isChunk => ?_
        rw [digitsValue_zero _ _ fun place isAbove isBelow =>
          areDigits.chunkEnd chunk (Finset.mem_range.mp isChunk) place (by omega) isAbove, zero_zsmul]
      rwa [isNothing]
  · rintro sum ⟨curvePoint, standsFor, _, isElement⟩
    unfold verify_multiply.RunningSum.impl.point
    rw [WP.spec_ok]
    exact ⟨curvePoint, standsFor, isElement.imp id fun isStuck => ⟨isStuck.1, isStuck.2.2⟩⟩

/-! ## The plan -/

/-- A number of 521 bits is made of its three chunks of 256 bits. -/
theorem chunks_join {number : Nat} (isShort : number < 2 ^ 521) :
    number / 2 ^ (256 * 0) % 2 ^ 256 * 2 ^ (256 * 0) + number / 2 ^ (256 * 1) % 2 ^ 256 * 2 ^ (256 * 1) +
      number / 2 ^ (256 * 2) % 2 ^ 256 * 2 ^ (256 * 2) = number := by
  have isTopShort : number / 2 ^ (256 * 2) < 2 ^ 256 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le isShort (by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)))
  rw [Nat.mod_eq_of_lt isTopShort, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mul_one]
  have isDouble : 2 ^ (256 * 2) = 2 ^ 256 * 2 ^ 256 := by rw [← Nat.pow_add]
  rw [isDouble, ← Nat.div_div_eq_div_mul]
  generalize 2 ^ 256 = unit
  have isLow := Nat.div_add_mod number unit
  have isHigh := Nat.div_add_mod (number / unit) unit
  calc number % unit + number / unit % unit * unit + number / unit / unit * (unit * unit)
      = unit * (unit * (number / unit / unit) + number / unit % unit) + number % unit := by ring
    _ = number := by rw [isHigh, isLow]

/-- `s G - e P` from its digits, once every digit is counted. -/
theorem partialProduct_whole (value : CurvePoint → E) (base : E) {pointDigitOf : Nat → Int}
    {chunkDigitOf : Nat → Nat → Int} {pointScalar generatorScalar : Nat} (isShort : generatorScalar < 2 ^ 521)
    (isPoint : digitsValue pointDigitOf 0 257 = pointScalar)
    (areChunks : ∀ chunk < 3, digitsValue (chunkDigitOf chunk) 0 257 =
      ((generatorScalar / 2 ^ (256 * chunk) % 2 ^ 256 : Nat) : Int)) :
    partialProduct value base pointDigitOf chunkDigitOf 0 =
      generatorScalar • value basePoint + pointScalar • base := by
  rw [partialProduct, Nat.sub_zero, isPoint, natCast_zsmul, add_comm]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [areChunks 0 (by decide), areChunks 1 (by decide), areChunks 2 (by decide), natCast_zsmul, natCast_zsmul,
    natCast_zsmul, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul', ← add_nsmul, ← add_nsmul, chunks_join isShort]

/-- The digits of a chunk in the plan, and zero where there is no chunk. -/
def plannedDigit (chunks : Array (Array I16 257#usize) 3#usize) (chunk place : Nat) : Int :=
  ((chunks.val[chunk]?).map fun digits => digitAt digits place).getD 0

theorem chunkWords_spec : verify_multiply.CHUNK_WORDS ⦃ count => count.val = 4 ⦄ := by
  unfold verify_multiply.CHUNK_WORDS tables.CHUNK_BITS
  step as ⟨count, isCount⟩
  rw [isCount]

/-- The digits of the chunks below `limit`, all zero from the place `digitCount` up. -/
def AreChunkDigits (chunks : Array (Array I16 257#usize) 3#usize) (digitCount generatorScalar limit : Nat) : Prop :=
  ∀ chunk < limit, ∃ digits, chunks.val[chunk]? = some digits ∧
    digitsValue (digitAt digits) 0 257 = ((generatorScalar / 2 ^ (256 * chunk) % 2 ^ 256 : Nat) : Int) ∧
    (∀ place < 257, IsDigit (chunkWindow chunk) (digitAt digits place)) ∧
    ∀ place < 257, digitCount ≤ place → digitAt digits place = 0

theorem planLoop_spec (generatorWords : wnaf.PublicNumber) (generatorScalar : Nat)
    (holdsGenerator : HoldsNumber generatorWords generatorScalar) (pointCount : Usize) (isCount : pointCount.val ≤ 257)
    (start : Array (Array I16 257#usize) 3#usize) :
    verify_multiply.MultiplicationPlan.new_loop generatorWords pointCount start 0#usize
      ⦃ (digitCount : Usize) (chunks : Array (Array I16 257#usize) 3#usize) => pointCount.val ≤ digitCount.val ∧
        digitCount.val ≤ 257 ∧ AreChunkDigits chunks digitCount.val generatorScalar 3 ⦄ := by
  unfold verify_multiply.MultiplicationPlan.new_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, chunk) => 3 - chunk.val)
    (inv := fun ((digitCount, chunks, chunk) : Usize × Array (Array I16 257#usize) 3#usize × Usize) =>
      chunk.val ≤ 3 ∧ pointCount.val ≤ digitCount.val ∧ digitCount.val ≤ 257 ∧
        AreChunkDigits chunks digitCount.val generatorScalar chunk.val)
  · intro (digitCount, chunks, chunk) invariant
    unfold verify_multiply.MultiplicationPlan.new_loop.body tables.CHUNK_COUNT tables.TOP_CHUNK_WINDOW
      tables.FULL_CHUNK_WINDOW
    simp only at *
    obtain ⟨isAtMostEnd, isAbove, isInArray, areDigits⟩ := invariant
    split
    case isTrue isInside =>
      have isChunk : chunk.val < 3 := by scalar_tac
      have hasChunks : chunks.val.length = 3 := chunks.property
      step as ⟨next, isNext⟩
      apply WP.spec_bind (Pₘ := fun window : Usize => window.val = chunkWindow chunk.val)
      · unfold chunkWindow
        split
        case isTrue isLast =>
          have isLastValue : next.val = 3 := congrArg UScalar.val isLast
          rw [WP.spec_ok, ite_eq_left (by omega)]
          rfl
        case isFalse isNotLast =>
          have isNotLastValue : next.val ≠ 3 := fun isLast => isNotLast (UScalar.eq_equiv _ _ |>.mpr isLast)
          rw [WP.spec_ok, ite_eq_right (by omega)]
          rfl
      · intro window isWindow
        step with chunkWords_spec as ⟨wordCount, isWordCount⟩
        step as ⟨firstWord, isFirstWord⟩
        rw [isWordCount] at isFirstWord
        step with slice_spec generatorWords generatorScalar holdsGenerator firstWord wordCount (by omega) (by omega)
          as ⟨part, holdsPart⟩
        have isPart : generatorScalar / 2 ^ (64 * firstWord.val) % 2 ^ (64 * wordCount.val) =
            generatorScalar / 2 ^ (256 * chunk.val) % 2 ^ 256 := by
          have isPlace : 64 * firstWord.val = 256 * chunk.val := by omega
          rw [isPlace, isWordCount]
        rw [isPart] at holdsPart
        have windowFits : 2 ≤ window.val ∧ window.val ≤ 15 := by
          rw [isWindow]
          unfold chunkWindow
          split <;> decide
        step with wnafDigits_spec part _ holdsPart 257#usize window windowFits (by decide)
          (Nat.mod_lt _ (Nat.two_pow_pos _)) as ⟨digits, chunkCount, areChunkDigits⟩
        rw [isWindow] at areChunkDigits
        step as ⟨written, isWritten⟩
        apply WP.spec_bind (Pₘ := fun newCount : Usize => digitCount.val ≤ newCount.val ∧
          chunkCount.val ≤ newCount.val ∧ newCount.val ≤ 257)
        · have isChunkCount : chunkCount.val ≤ 257 := areChunkDigits.2.2.1
          split
          case isTrue isMore =>
            have isMoreValue : digitCount.val < chunkCount.val := isMore
            rw [WP.spec_ok]
            omega
          case isFalse isNotMore =>
            have isNotMoreValue : ¬digitCount.val < chunkCount.val := isNotMore
            rw [WP.spec_ok]
            omega
        · rintro newCount ⟨isAboveCount, isAboveChunk, isNewInArray⟩
          rw [WP.spec_ok]
          change next.val ≤ 3 ∧ pointCount.val ≤ newCount.val ∧ newCount.val ≤ 257 ∧
            AreChunkDigits written newCount.val generatorScalar next.val ∧ 3 - next.val < 3 - chunk.val
          refine ⟨by omega, by omega, isNewInArray, fun earlier isEarlier => ?_, by omega⟩
          by_cases isHere : earlier = chunk.val
          · subst isHere
            exact ⟨digits, by rw [isWritten, Array.set_val_eq, List.getElem?_set_self (by omega)], areChunkDigits.1,
              areChunkDigits.2.1, fun place isPlace isPast => areChunkDigits.2.2.2 place isPlace (by omega)⟩
          · obtain ⟨kept, isKept, isValue, areInWindow, areZero⟩ := areDigits earlier (by omega)
            exact ⟨kept, by rw [isWritten, Array.set_val_eq, List.getElem?_set_ne (by omega), isKept], isValue,
              areInWindow, fun place isPlace isPast => areZero place isPlace (by omega)⟩
    case isFalse isOutside =>
      have isEnd : chunk.val = 3 := by scalar_tac
      rw [isEnd] at areDigits
      rw [WP.spec_ok]
      exact ⟨isAbove, isInArray, areDigits⟩
  · exact ⟨by decide, Nat.le_refl _, isCount, fun chunk isChunk => absurd isChunk (Nat.not_lt_zero _)⟩

/-- `MultiplicationPlan::new` never panics on a finite point P, an s of 521 bits and an e of 256 bits. It holds the odd
multiples of -P and the digits of both numbers. -/
theorem plan_spec (isGroup : IsCurveGroup value) (generatorWords pointWords : wnaf.PublicNumber)
    (generatorScalar pointScalar : Nat) (holdsGenerator : HoldsNumber generatorWords generatorScalar)
    (holdsPoint : HoldsNumber pointWords pointScalar) (pointIsShort : pointScalar < 2 ^ 256)
    (affine : point.AffinePoint) (base : CurvePoint) (isPoint : IsPoint affine base) :
    verify_multiply.MultiplicationPlan.new generatorWords pointWords affine ⦃ plan =>
      (∀ place < 8, ∃ entry, plan.point_table.val[place]? = some entry ∧
        Gives value entry ((2 * place + 1) • -value base)) ∧
      ∃ pointDigitOf chunkDigitOf,
        ArePlannedDigits plan.point_digits plan.chunk_digits plan.digit_count.val pointDigitOf chunkDigitOf ∧
        digitsValue pointDigitOf 0 257 = pointScalar ∧
        ∀ chunk < 3, digitsValue (chunkDigitOf chunk) 0 257 =
          ((generatorScalar / 2 ^ (256 * chunk) % 2 ^ 256 : Nat) : Int) ⦄ := by
  unfold verify_multiply.MultiplicationPlan.new verify_multiply.POINT_WINDOW
  step with wnafDigits_spec pointWords pointScalar holdsPoint 257#usize 5#usize (by decide) (by decide) pointIsShort
    as ⟨pointDigits, pointCount, arePointDigits⟩
  step with planLoop_spec generatorWords generatorScalar holdsGenerator pointCount arePointDigits.2.2.1 _
    as ⟨digitCount, chunks, isAbove, isInArray, areChunkDigits⟩
  step with affineNegate_spec affine base isPoint as ⟨opposite, oppositeIsPoint⟩
  step with oddMultiples_spec isGroup opposite _ oppositeIsPoint as ⟨table, isTable⟩
  rw [isGroup.opposite isPoint.2.2.1] at isTable
  have isPlanned {chunk : Nat} {digits : Array I16 257#usize} (isDigits : chunks.val[chunk]? = some digits)
      (place : Nat) : plannedDigit chunks chunk place = digitAt digits place := by
    rw [plannedDigit, isDigits]
    rfl
  refine ⟨isTable, digitAt pointDigits, plannedDigit chunks, ?_, arePointDigits.1, fun chunk isChunk => ?_⟩
  · refine ⟨fun _ _ => rfl, fun chunk isChunk => ?_, arePointDigits.2.1, fun chunk isChunk place isPlace => ?_,
      isInArray, fun place isPlace isPast => arePointDigits.2.2.2 place isPlace (by omega),
      fun chunk isChunk place isPlace isPast => ?_⟩
    · obtain ⟨digits, isDigits, _⟩ := areChunkDigits chunk isChunk
      exact ⟨digits, isDigits, fun place _ => (isPlanned isDigits place).symm⟩
    · obtain ⟨digits, isDigits, _, areInWindow, _⟩ := areChunkDigits chunk isChunk
      rw [isPlanned isDigits]
      exact areInWindow place isPlace
    · obtain ⟨digits, isDigits, _, _, areZero⟩ := areChunkDigits chunk isChunk
      rw [isPlanned isDigits]
      exact areZero place isPlace isPast
  · obtain ⟨digits, isDigits, isValue, _⟩ := areChunkDigits chunk isChunk
    rw [← isValue]
    exact digitsValue_congr 0 257 fun place _ _ => isPlanned isDigits place

/-! ## The product -/

/-- `generator_minus_point` never panics on a finite point P, an s of 521 bits and an e of 256 bits, and gives
`s G - e P`: infinity, and every sum on the way to it, included. -/
@[step]
theorem generatorMinusPoint_spec (generatorWords pointWords : wnaf.PublicNumber) (generatorScalar pointScalar : Nat)
    (holdsGenerator : HoldsNumber generatorWords generatorScalar) (holdsPoint : HoldsNumber pointWords pointScalar)
    (generatorIsShort : generatorScalar < 2 ^ 521) (pointIsShort : pointScalar < 2 ^ 256)
    (affine : point.AffinePoint) (base : CurvePoint) (isPoint : IsPoint affine base) :
    verify_multiply.generator_minus_point generatorWords pointWords affine ⦃ result =>
      StandsFor result (pointSum (pointMultiple generatorScalar basePoint)
        (oppositePoint (pointMultiple pointScalar base))) ⦄ := by
  obtain ⟨E, _, value, isGroup⟩ := exists_curveGroup
  have baseIsOnCurve := isPoint.2.2.1
  have generatorIsOnCurve := pointMultiple_isOnCurve generatorScalar basePoint_isOnCurve
  have multipleIsOnCurve := pointMultiple_isOnCurve pointScalar baseIsOnCurve
  have oppositeIsOnCurve := oppositePoint_isOnCurve multipleIsOnCurve
  unfold verify_multiply.generator_minus_point
  step with plan_spec isGroup generatorWords pointWords generatorScalar pointScalar holdsGenerator holdsPoint
    pointIsShort affine base isPoint
    as ⟨plan, isTable, pointDigitOf, chunkDigitOf, areDigits, isPointScalar, areChunks⟩
  have isWhole := partialProduct_whole value (-value base) generatorIsShort isPointScalar areChunks
  have isTarget {result : point.JacobianPoint} {curvePoint : CurvePoint} (standsFor : StandsFor result curvePoint)
      (isRight : value curvePoint = partialProduct value (-value base) pointDigitOf chunkDigitOf 0) :
      StandsFor result (pointSum (pointMultiple generatorScalar basePoint)
        (oppositePoint (pointMultiple pointScalar base))) := by
    have isSame : curvePoint = pointSum (pointMultiple generatorScalar basePoint)
        (oppositePoint (pointMultiple pointScalar base)) := by
      refine isGroup.injective standsFor.2.2.2.1 (pointSum_isOnCurve generatorIsOnCurve oppositeIsOnCurve) ?_
      rw [isRight, isWhole, isGroup.sum generatorIsOnCurve oppositeIsOnCurve, isGroup.opposite multipleIsOnCurve,
        isGroup.multiple _ basePoint_isOnCurve, isGroup.multiple _ baseIsOnCurve, smul_neg]
    rwa [← isSame]
  step with run_spec isGroup plan .Unchecked (-value base) pointDigitOf chunkDigitOf isTable areDigits
    as ⟨result, curvePoint, standsFor, isElement⟩
  step with isInfinity_spec result curvePoint standsFor as ⟨isInfinity, infinityAnswer⟩
  split
  case isTrue holds =>
    step with run_spec isGroup plan .Checked (-value base) pointDigitOf chunkDigitOf isTable areDigits
      as ⟨checked, checkedPoint, checkedStandsFor, isCheckedElement⟩
    exact isTarget checkedStandsFor (isCheckedElement.resolve_right fun isShort => nomatch isShort.1)
  case isFalse fails =>
    rw [WP.spec_ok]
    exact isTarget standsFor (isElement.resolve_right fun isStuck => fails (infinityAnswer.mpr isStuck))

end P521Schnorr.Rust
