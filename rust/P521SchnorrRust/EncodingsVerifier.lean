/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.EncodingsSignature

/-!
# The reading of a signature in Rust

`read_wire` and `decode_parts` of src/verify.rs, as Aeneas translated them, then both together: a signature is
read exactly when the draft accepts its bytes, with one refusal for each cause.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The length and the reserved bits -/

/-- An answer of `read_wire`: the two parts that the draft reads, or the reason to refuse the bytes, with the length
or the first byte that was refused. -/
def IsWireAnswer (wire : List Nat) : core.result.Result encoding.SignatureParts error.VerificationError → Prop
  | .Ok parts => wire.length = signatureByteCount ∧ signatureReservedBits wire = 0 ∧
      numbersOf parts.nonce_point = noncePointBytes wire ∧ numbersOf parts.response = responseBytes wire
  | .Err (.WrongSignatureLength length) => IsSignatureReading wire .wrongLength ∧ length.val = wire.length
  | .Err (.SignatureReservedBitsSet firstByte) =>
      IsSignatureReading wire .reservedBitsSet ∧ firstByte.val = wire.headD 0
  | .Err .NonceCoordinateNotBelowPrime => False
  | .Err .ResponseNotBelowOrder => False
  | .Err .NonceNotOnCurve => False
  | .Err .EquationFails => False

/-- `read_wire` never panics, for bytes of any length. -/
@[step]
theorem readWire_spec (signature : Slice U8) :
    verify.read_wire signature ⦃ result => IsWireAnswer (bytesOf signature) result ⦄ := by
  unfold verify.read_wire core.array.TryFromSharedArraySlice.try_from encoding.SIGNATURE_RESERVED_BITS
  split
  case isFalse isOtherLength =>
    simp only [bind_ok]
    rw [WP.spec_ok]
    refine ⟨?_, by rw [bytesOf_length, Slice.len_val]⟩
    rw [IsSignatureReading, bytesOf_length]
    simpa [UScalar.eq_equiv, signatureByteCount] using isOtherLength
  case isTrue isRightLength =>
    simp only [bind_ok]
    generalize isArray : Std.Array.from (n := 131#usize) signature.val _ = wire
    have areBytes : numbersOf wire = bytesOf signature := by
      rw [← isArray]
      exact numbersOf_from signature _
    have hasLength : (bytesOf signature).length = signatureByteCount := by
      rw [← areBytes]
      exact bytes_length wire
    obtain ⟨rest, isWhole, _, _⟩ := numbersOf_eq_cons wire (by decide)
    step as ⟨first, isFirst⟩
    have firstValue : (bytesOf signature).headD 0 = first.val := by
      rw [← areBytes, isWhole, List.headD_cons, isFirst, getElem!_pos wire.val 0 (by scalar_tac)]
    have isReserved : signatureReservedBits (bytesOf signature) = (first &&& 124#u8).val := by
      rw [signatureReservedBits, firstValue, byteAnd_val]
      rfl
    simp only [lift, bind_ok]
    split
    case isTrue isSet =>
      rw [WP.spec_ok]
      refine ⟨⟨hasLength, ?_⟩, firstValue.symm⟩
      rw [isReserved]
      simpa [UScalar.eq_equiv] using isSet
    case isFalse isNotSet =>
      step with split_spec wire as ⟨parts, isNonce, isResponse⟩
      rw [areBytes] at isNonce isResponse
      refine ⟨hasLength, ?_, isNonce, isResponse⟩
      rw [isReserved]
      simpa [UScalar.eq_equiv] using isNotSet

/-! ## The two numbers, then the curve -/

/-- An answer of `decode_parts` for the bytes of `C(R)` and of `S(s)`. -/
def ArePartsRead (pointBytes scalarBytes : List Nat) :
    core.result.Result verify.DecodedSignature error.VerificationError → Prop
  | .Ok decoded => bigEndianValue scalarBytes < groupOrder ∧
      ∃ y, y % 2 = pointParity pointBytes ∧ IsPoint decoded.nonce_point (.finite (pointCoordinate pointBytes) y) ∧
        IsReduced groupOrder (numbersOf decoded.response.limbs) ∧
        limbsValue (numbersOf decoded.response.limbs) = bigEndianValue scalarBytes
  | .Err .NonceCoordinateNotBelowPrime => fieldPrime ≤ pointCoordinate pointBytes
  | .Err .ResponseNotBelowOrder =>
      pointCoordinate pointBytes < fieldPrime ∧ groupOrder ≤ bigEndianValue scalarBytes
  | .Err .NonceNotOnCurve => pointCoordinate pointBytes < fieldPrime ∧ bigEndianValue scalarBytes < groupOrder ∧
      HasNoPoint (pointCoordinate pointBytes) (pointParity pointBytes)
  | .Err (.WrongSignatureLength _) => False
  | .Err (.SignatureReservedBitsSet _) => False
  | .Err .EquationFails => False

/-- `decode_parts` never panics. The bytes of the point must have no reserved bit: it does not look at them, and
`split` leaves none. -/
@[step]
theorem decodeParts_spec (parts : encoding.SignatureParts)
    (noReservedBit : pointReservedBits (numbersOf parts.nonce_point) = 0) :
    verify.decode_parts parts ⦃ result =>
      ArePartsRead (numbersOf parts.nonce_point) (numbersOf parts.response) result ⦄ := by
  unfold verify.decode_parts
  step with decodeCoordinate_spec parts.nonce_point as ⟨coordinate, isCoordinate⟩
  match coordinate with
  | .Err .ReservedBitsSet => exact absurd noReservedBit isCoordinate
  | .Err .CoordinateNotBelowPrime => exact (WP.spec_ok _).mpr isCoordinate.2
  | .Err .NotOnCurve => exact False.elim isCoordinate
  | .Ok (x, yIsOdd) =>
    obtain ⟨_, xIsTight, isX, xIsBelow, isParity⟩ := isCoordinate
    simp only
    step with scalarFromBytes_spec parts.response as ⟨scalar, isScalar⟩
    match scalar with
    | none => exact (WP.spec_ok _).mpr ⟨xIsBelow, isScalar⟩
    | some response =>
      obtain ⟨responseIsBelow, isReduced, isResponse⟩ := isScalar
      simp only
      step with fromXAndParity_spec x yIsOdd xIsTight as ⟨found, isFound⟩
      rw [isX, Nat.mod_eq_of_lt xIsBelow, isParity] at isFound
      match found with
      | none => exact (WP.spec_ok _).mpr ⟨xIsBelow, responseIsBelow, isFound⟩
      | some noncePoint =>
        obtain ⟨_, y, isY, isPoint⟩ := isFound
        exact (WP.spec_ok _).mpr ⟨responseIsBelow, y, isY, isPoint, isReduced, isResponse⟩

/-! ## Both together -/

/-- The bytes of a signature read as `PublicKey::verify` reads them: `read_wire`, then `decode_parts`. -/
def readSignature (signature : Slice U8) :
    Result (core.result.Result verify.DecodedSignature error.VerificationError) := do
  let answer ← verify.read_wire signature
  match answer with
  | .Ok parts => verify.decode_parts parts
  | .Err cause => ok (.Err cause)

/-- An answer of the reading of a signature is the reading that the bytes deserve. -/
def IsSignatureAnswer (wire : List Nat) :
    core.result.Result verify.DecodedSignature error.VerificationError → Prop
  | .Ok decoded => ∃ x y response, IsSignatureReading wire (.signature x y response) ∧
      IsPoint decoded.nonce_point (.finite x y) ∧ IsReduced groupOrder (numbersOf decoded.response.limbs) ∧
      limbsValue (numbersOf decoded.response.limbs) = response
  | .Err (.WrongSignatureLength length) => IsSignatureReading wire .wrongLength ∧ length.val = wire.length
  | .Err (.SignatureReservedBitsSet firstByte) =>
      IsSignatureReading wire .reservedBitsSet ∧ firstByte.val = wire.headD 0
  | .Err .NonceCoordinateNotBelowPrime => IsSignatureReading wire .coordinateNotBelowPrime
  | .Err .ResponseNotBelowOrder => IsSignatureReading wire .responseNotBelowOrder
  | .Err .NonceNotOnCurve => IsSignatureReading wire .notOnCurve
  | .Err .EquationFails => False

/-- The reading of a signature never panics, for bytes of any length. It gives the point and the number exactly when
the bytes are the encoding of a signature, and otherwise the first reason to refuse them. -/
theorem readSignature_spec (signature : Slice U8) :
    readSignature signature ⦃ result => IsSignatureAnswer (bytesOf signature) result ⦄ := by
  have areBytes : ∀ byte ∈ bytesOf signature, byte < 256 := by
    intro byte isByte
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
    scalar_tac
  unfold readSignature
  step with readWire_spec signature as ⟨answer, isAnswer⟩
  match answer with
  | .Err (.WrongSignatureLength _) => exact (WP.spec_ok _).mpr isAnswer
  | .Err (.SignatureReservedBitsSet _) => exact (WP.spec_ok _).mpr isAnswer
  | .Err .NonceCoordinateNotBelowPrime => exact False.elim isAnswer
  | .Err .ResponseNotBelowOrder => exact False.elim isAnswer
  | .Err .NonceNotOnCurve => exact False.elim isAnswer
  | .Err .EquationFails => exact False.elim isAnswer
  | .Ok parts =>
    obtain ⟨hasLength, noReservedBit, isNonce, isResponse⟩ := isAnswer
    simp only
    apply WP.spec_mono (decodeParts_spec parts (by rw [isNonce]; exact noncePointBytes_noReservedBit _))
    rw [isNonce, isResponse]
    intro result isRead
    match result with
    | .Err (.WrongSignatureLength _) => exact False.elim isRead
    | .Err (.SignatureReservedBitsSet _) => exact False.elim isRead
    | .Err .NonceCoordinateNotBelowPrime => exact ⟨hasLength, noReservedBit, isRead⟩
    | .Err .ResponseNotBelowOrder => exact ⟨hasLength, noReservedBit, isRead⟩
    | .Err .NonceNotOnCurve => exact ⟨hasLength, noReservedBit, isRead⟩
    | .Err .EquationFails => exact False.elim isRead
    | .Ok decoded =>
      obtain ⟨responseIsBelow, y, isY, isPoint, isReduced, isValue⟩ := isRead
      have isOnCurve := isPoint.2.2.1
      exact ⟨_, y, _, ⟨isOnCurve, responseIsBelow,
        (eq_signatureEncoding_of_parts areBytes y isOnCurve.1 responseIsBelow).mpr
          ⟨hasLength, noReservedBit, rfl, isY.symm, rfl⟩⟩, isPoint, isReduced, isValue⟩

end P521Schnorr.Rust
