/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.EncodingsReadings
public import P521SchnorrRust.Sponge

/-!
# The bytes of a point in Rust

`encode_point`, `decode_coordinate` and `decode_point` of src/encoding.rs, and `PublicKey::from_bytes` of
src/verify.rs, as Aeneas translated them, against specification/P521Schnorr/Encoding.lean.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The first byte of an array -/

/-- The bytes of an array are bytes. -/
theorem numbersOf_fit {length : Usize} (bytes : Array U8 length) : ∀ byte ∈ numbersOf bytes, byte < 256 := by
  intro byte isByte
  obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
  scalar_tac

theorem bytes_length {length : Usize} (bytes : Array U8 length) : (numbersOf bytes).length = length.val := by
  rw [numbersOf, List.length_map]
  exact bytes.property

/-- The first byte of an array, and the others. -/
theorem numbersOf_eq_cons {length : Usize} (bytes : Array U8 length) (isNotEmpty : 0 < length.val) :
    ∃ lower, numbersOf bytes = (bytes.val[0]!).val :: lower ∧ lower.length = length.val - 1 ∧
      ∀ byte : U8, numbersOf (bytes.set 0#usize byte) = byte.val :: lower := by
  have hasLength : bytes.val.length = length.val := bytes.property
  obtain ⟨first, lower, isWhole⟩ := List.exists_cons_of_length_pos (hasLength ▸ isNotEmpty)
  refine ⟨lower.map (·.val), ?_, ?_, fun byte => ?_⟩
  · simp [numbersOf, isWhole]
  · rw [List.length_map, ← hasLength, isWhole, List.length_cons, Nat.add_sub_cancel]
  · simp [numbersOf, Array.set_val_eq, isWhole]

/-- A byte with a mask, as a whole number. -/
theorem byteAnd_val (left right : U8) : (left &&& right).val = left.val &&& right.val := UScalar.val_and left right

theorem byteOr_val (left right : U8) : (left ||| right).val = left.val ||| right.val := UScalar.val_or left right

/-! ## Writing -/

/-- `encode_point` never panics, and gives `C(P)`. -/
@[step]
theorem encodePoint_spec (affine : point.AffinePoint) (x y : Nat) (isPoint : IsPoint affine (.finite x y)) :
    encoding.encode_point affine ⦃ bytes => numbersOf bytes = pointEncoding x y ⦄ := by
  obtain ⟨xIsTight, yIsTight, isOnCurve, isForm⟩ := (isPoint_iff _ _).mp isPoint
  obtain ⟨isX, isY⟩ := CurvePoint.finite.inj isForm
  unfold encoding.encode_point encoding.POINT_PARITY_BIT
  step with toBytes_spec affine.x_coordinate xIsTight as ⟨bytes, areBytes⟩
  step with isOdd_spec affine.y_coordinate yIsTight as ⟨yIsOdd, isParity⟩
  rw [← isX] at areBytes
  rw [← isY] at isParity
  obtain ⟨lower, isWhole, hasLower, whenSet⟩ := numbersOf_eq_cons bytes (by decide)
  have parityValue : (core.convert.num.FromU8Bool.from yIsOdd).val = y % 2 := by
    cases yIsOdd
    · have isEven : y % 2 = 0 := by simpa using isParity
      rw [isEven]
      rfl
    · have isOdd : y % 2 = 1 := by simpa using isParity
      rw [isOdd]
      rfl
  simp only [lift, bind_ok]
  step as ⟨parityBit, isParityBit⟩
  step as ⟨first, isFirst⟩
  step as ⟨result, isResult⟩
  have firstValue : (bytes.val[0]!).val = first.val := by
    rw [isFirst, getElem!_pos bytes.val 0 (by scalar_tac)]
  have hasLowerBytes : lower.length = 65 := hasLower
  rw [firstValue] at isWhole
  rw [isWhole, bigEndianValue_cons, hasLowerBytes] at areBytes
  -- x has 521 bits: its first byte is a bit, and the parity goes above it.
  have isBit : first.val < 2 := by
    by_contra isLarge
    have isScaled := Nat.mul_le_mul_right (256 ^ 65) (by omega : 2 ≤ first.val)
    have xIsShort : x < 2 * 256 ^ 65 := Nat.lt_trans isOnCurve.1 (by decide)
    omega
  have isParityBelow : y % 2 < 2 := Nat.mod_lt _ (by decide)
  have joinedValue : (first ||| parityBit).val = first.val + 128 * (y % 2) := by
    rw [byteOr_val, isParityBit, parityValue]
    generalize first.val = low at isBit ⊢
    generalize y % 2 = parity at isParityBelow ⊢
    interval_cases low <;> interval_cases parity <;> rfl
  have parityUnit : 2 ^ 527 = 128 * 256 ^ 65 := by decide
  have wordFits : x + 2 ^ 527 * (y % 2) < 256 ^ pointByteCount := by
    have xIsShort : x < 2 * 256 ^ 65 := Nat.lt_trans isOnCurve.1 (by decide)
    have isWholeUnit : 256 ^ pointByteCount = 256 * 256 ^ 65 := by decide
    rw [parityUnit, isWholeUnit]
    generalize y % 2 = parity at isParityBelow ⊢
    interval_cases parity <;> omega
  rw [pointEncoding, eq_bigEndianBytes_iff (numbersOf_fit result) wordFits, bytes_length, isResult, whenSet,
    bigEndianValue_cons, hasLowerBytes, joinedValue, ← areBytes, parityUnit]
  exact ⟨rfl, by ring⟩

/-! ## Reading -/

/-- What `decode_coordinate` answers for 66 bytes. -/
theorem decodeCoordinate_spec (bytes : Array U8 66#usize) :
    encoding.decode_coordinate bytes ⦃ result => match result with
      | .Ok (x, yIsOdd) => pointReservedBits (numbersOf bytes) = 0 ∧ IsTight (limbsOf x) ∧
          limbsValue (limbsOf x) = pointCoordinate (numbersOf bytes) ∧
          pointCoordinate (numbersOf bytes) < fieldPrime ∧ yIsOdd.toNat = pointParity (numbersOf bytes)
      | .Err .ReservedBitsSet => pointReservedBits (numbersOf bytes) ≠ 0
      | .Err .CoordinateNotBelowPrime => pointReservedBits (numbersOf bytes) = 0 ∧
          fieldPrime ≤ pointCoordinate (numbersOf bytes)
      | .Err .NotOnCurve => False ⦄ := by
  obtain ⟨lower, isWhole, _, whenSet⟩ := numbersOf_eq_cons bytes (by decide)
  unfold encoding.decode_coordinate encoding.POINT_RESERVED_BITS encoding.POINT_PARITY_BIT
  step as ⟨first, isFirst⟩
  have firstValue : (bytes.val[0]!).val = first.val := by
    rw [isFirst, getElem!_pos bytes.val 0 (by scalar_tac)]
  rw [firstValue] at isWhole
  simp only [lift, bind_ok]
  have firstFits : first.val < 256 := by scalar_tac
  obtain ⟨isReservedRest, isKeptRest, isParityRest⟩ := pointFirstByte_bits firstFits
  have isReserved : pointReservedBits (numbersOf bytes) = (first &&& 126#u8).val := by
    rw [isWhole, pointReservedBits, List.headD_cons, byteAnd_val]
    rfl
  have isCoordinate : pointCoordinate (numbersOf bytes) =
      bigEndianValue (numbersOf (bytes.set 0#usize (first &&& ~~~128#u8))) := by
    have isKept : (first &&& ~~~128#u8).val = first.val &&& 0x7f := by
      rw [byteAnd_val]
      rfl
    rw [isWhole, pointCoordinate, List.headD_cons, List.tail_cons, whenSet, isKept]
  have isParity : (first &&& 128#u8 != 0#u8).toNat = pointParity (numbersOf bytes) := by
    have areSame : ∀ byte : Fin 256, (decide (byte.val &&& 0x80 ≠ 0)).toNat = byte.val >>> 7 := by decide +kernel
    rw [isWhole, pointParity, List.headD_cons, ← areSame ⟨first.val, firstFits⟩]
    congr 1
  split
  case isTrue isSet =>
    rw [WP.spec_ok, isReserved]
    simpa [UScalar.eq_equiv] using isSet
  case isFalse isNotSet =>
    have noReservedBit : pointReservedBits (numbersOf bytes) = 0 := by
      rw [isReserved]
      simpa [UScalar.eq_equiv] using isNotSet
    step as ⟨cleared, isCleared⟩
    step with fromBytes_spec cleared as ⟨element, isElement⟩
    rw [isCleared, ← isCoordinate] at isElement
    match element with
    | none =>
      rw [WP.spec_ok]
      exact ⟨noReservedBit, isElement⟩
    | some element =>
      rw [WP.spec_ok]
      exact ⟨noReservedBit, isElement.2.1, isElement.2.2, isElement.1, isParity⟩

/-- An answer of `decode_point` is the reading that the bytes deserve. -/
def IsPointAnswer (bytes : List Nat) : core.result.Result point.AffinePoint encoding.PointError → Prop
  | .Ok affine => ∃ x y, IsPointReading bytes (.point x y) ∧ IsPoint affine (.finite x y)
  | .Err .ReservedBitsSet => IsPointReading bytes .reservedBitsSet
  | .Err .CoordinateNotBelowPrime => IsPointReading bytes .coordinateNotBelowPrime
  | .Err .NotOnCurve => IsPointReading bytes .notOnCurve

/-- `decode_point` never panics. It gives the point exactly when the 66 bytes are its encoding, and otherwise the
first reason to refuse them. -/
@[step]
theorem decodePoint_spec (bytes : Array U8 66#usize) :
    encoding.decode_point bytes ⦃ result => IsPointAnswer (numbersOf bytes) result ⦄ := by
  have hasLength : (numbersOf bytes).length = pointByteCount := bytes_length bytes
  -- The question mark gives a refusal back as it came.
  have isRefusal (cause : encoding.PointError) :=
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec point.AffinePoint
      (core.convert.FromSame encoding.PointError) cause cause rfl
  unfold encoding.decode_point
  step with decodeCoordinate_spec bytes as ⟨coordinate, isCoordinate⟩
  match coordinate with
  | .Err .ReservedBitsSet =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (isRefusal _)
    rintro _ rfl
    exact ⟨hasLength, isCoordinate⟩
  | .Err .CoordinateNotBelowPrime =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (isRefusal _)
    rintro _ rfl
    exact ⟨hasLength, isCoordinate⟩
  | .Err .NotOnCurve => exact False.elim isCoordinate
  | .Ok (x, yIsOdd) =>
    obtain ⟨noReservedBit, xIsTight, isX, isBelow, isParity⟩ := isCoordinate
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with fromXAndParity_spec x yIsOdd xIsTight as ⟨found, isFound⟩
    rw [isX, Nat.mod_eq_of_lt isBelow, isParity] at isFound
    match found with
    | none =>
      rw [WP.spec_ok]
      exact ⟨hasLength, noReservedBit, isBelow, isFound⟩
    | some affine =>
      rw [WP.spec_ok]
      obtain ⟨_, y, isY, isPoint⟩ := isFound
      have isOnCurve := isPoint.2.2.1
      exact ⟨_, y, ⟨isOnCurve, (eq_pointEncoding_iff (numbersOf_fit bytes) isBelow).mpr
        ⟨hasLength, noReservedBit, rfl, isY.symm⟩⟩, isPoint⟩

/-! ## The public key -/

/-- The bytes of a slice, as whole numbers. -/
theorem numbersOf_from {length : Usize} (bytes : Slice U8) (hasLength : bytes.val.length = length.val) :
    numbersOf (Std.Array.from (n := length) bytes.val hasLength) = bytesOf bytes := by
  rw [numbersOf, Array.from_val, bytesOf]

/-- An answer of `PublicKey::from_bytes` is the reading that the bytes deserve, with the length or the first byte that
was refused. The key keeps the bytes it was read from. -/
def IsKeyAnswer (bytes : List Nat) : core.result.Result verify.PublicKey error.PublicKeyError → Prop
  | .Ok key => ∃ x y, IsPointReading bytes (.point x y) ∧ IsPoint key.point (.finite x y) ∧
      numbersOf key.encoding = bytes
  | .Err (.WrongLength length) => IsPointReading bytes .wrongLength ∧ length.val = bytes.length
  | .Err (.ReservedBitsSet firstByte) => IsPointReading bytes .reservedBitsSet ∧ firstByte.val = bytes.headD 0
  | .Err .CoordinateNotBelowPrime => IsPointReading bytes .coordinateNotBelowPrime
  | .Err .NotOnCurve => IsPointReading bytes .notOnCurve

/-- `PublicKey::from_bytes` never panics, for bytes of any length. It gives the key exactly when the bytes are the
encoding of a point, and otherwise the first reason to refuse them. -/
theorem publicKeyFromBytes_spec (bytes : Slice U8) :
    verify.PublicKey.from_bytes bytes ⦃ result => IsKeyAnswer (bytesOf bytes) result ⦄ := by
  unfold verify.PublicKey.from_bytes core.array.TryFromSharedArraySlice.try_from
  split
  case isFalse isOtherLength =>
    simp only [bind_ok]
    rw [WP.spec_ok]
    refine ⟨?_, by rw [bytesOf_length, Slice.len_val]⟩
    rw [IsPointReading, bytesOf_length]
    simpa [UScalar.eq_equiv, pointByteCount] using isOtherLength
  case isTrue isRightLength =>
    simp only [bind_ok]
    generalize isArray : Std.Array.from (n := 66#usize) bytes.val _ = array
    have areBytes : numbersOf array = bytesOf bytes := by
      rw [← isArray]
      exact numbersOf_from bytes _
    step with decodePoint_spec array as ⟨answer, isAnswer⟩
    rw [areBytes] at isAnswer
    match answer with
    | .Ok affine =>
      obtain ⟨x, y, isReading, isPoint⟩ := isAnswer
      exact (WP.spec_ok _).mpr ⟨x, y, isReading, isPoint, areBytes⟩
    | .Err .CoordinateNotBelowPrime => exact (WP.spec_ok _).mpr isAnswer
    | .Err .NotOnCurve => exact (WP.spec_ok _).mpr isAnswer
    | .Err .ReservedBitsSet =>
      simp only
      step as ⟨first, isFirst⟩
      refine ⟨isAnswer, ?_⟩
      obtain ⟨lower, isWhole, _, _⟩ := numbersOf_eq_cons array (by decide)
      rw [← areBytes, isWhole, List.headD_cons, isFirst, getElem!_pos array.val 0 (by scalar_tac)]

end P521Schnorr.Rust
