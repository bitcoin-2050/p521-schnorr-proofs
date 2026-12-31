/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Verification
public import P521SchnorrRust.EncodingsVerifier
public import P521SchnorrRust.Framing
public import P521SchnorrRust.Product

/-!
# The verification of a signature in Rust

`verify_parts` and `PublicKey::verify` of src/verify.rs, as Aeneas translated them: for any key, any message and any
bytes, the answer is yes exactly when the draft accepts the signature.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The key was read from these bytes. -/
def IsKeyOf (key : verify.PublicKey) (publicKey : List Nat) : Prop :=
  ∃ x y, IsPointReading publicKey (.point x y) ∧ IsPoint key.point (.finite x y) ∧ numbersOf key.encoding = publicKey

/-- An answer of `verify`: yes when the draft accepts, and otherwise the first reason to refuse, in the order of the
crate. -/
def IsVerdict (publicKey message signature : List Nat) :
    core.result.Result Unit error.VerificationError → Prop
  | .Ok _ => IsAccepted publicKey message signature
  | .Err (.WrongSignatureLength length) => IsSignatureReading signature .wrongLength ∧ length.val = signature.length
  | .Err (.SignatureReservedBitsSet firstByte) =>
      IsSignatureReading signature .reservedBitsSet ∧ firstByte.val = signature.headD 0
  | .Err .NonceCoordinateNotBelowPrime => IsSignatureReading signature .coordinateNotBelowPrime
  | .Err .ResponseNotBelowOrder => IsSignatureReading signature .responseNotBelowOrder
  | .Err .NonceNotOnCurve => IsSignatureReading signature .notOnCurve
  | .Err .EquationFails => (∃ x y response, IsSignatureReading signature (.signature x y response)) ∧
      ¬IsAccepted publicKey message signature

/-! ## The equation -/

/-- `s G - e P = R` and `s G = R + e P` say the same thing. -/
theorem difference_eq_iff {key nonce : CurvePoint} (keyIsOnCurve : IsOnCurve key) (nonceIsOnCurve : IsOnCurve nonce)
    (response challenge : Nat) :
    pointSum (pointMultiple response basePoint) (oppositePoint (pointMultiple challenge key)) = nonce ↔
      EquationHolds key nonce response challenge := by
  obtain ⟨E, _, value, isGroup⟩ := exists_curveGroup
  have leftIsOnCurve := pointMultiple_isOnCurve response basePoint_isOnCurve
  have rightIsOnCurve := pointMultiple_isOnCurve challenge keyIsOnCurve
  have oppositeIsOnCurve := oppositePoint_isOnCurve rightIsOnCurve
  have differenceValue : value (pointSum (pointMultiple response basePoint) (oppositePoint (pointMultiple challenge key)))
      = value (pointMultiple response basePoint) - value (pointMultiple challenge key) := by
    rw [isGroup.sum leftIsOnCurve oppositeIsOnCurve, isGroup.opposite rightIsOnCurve, sub_eq_add_neg]
  have sumValue := isGroup.sum nonceIsOnCurve rightIsOnCurve
  constructor
  · intro isNonce
    refine isGroup.injective leftIsOnCurve (pointSum_isOnCurve nonceIsOnCurve rightIsOnCurve) ?_
    rw [sumValue, ← isNonce, differenceValue, sub_add_cancel]
  · intro holds
    refine isGroup.injective (pointSum_isOnCurve leftIsOnCurve oppositeIsOnCurve) nonceIsOnCurve ?_
    rw [differenceValue, holds, sumValue, add_sub_cancel_right]

/-- The bytes of a key and of a signature decide the points and the number: the draft accepts exactly when the equation
holds for them. -/
theorem isAccepted_iff {publicKey message signature : List Nat} {keyX keyY x y response : Nat}
    (keyFits : ∀ byte ∈ publicKey, byte < 256) (signatureFits : ∀ byte ∈ signature, byte < 256)
    (isKey : IsPointReading publicKey (.point keyX keyY))
    (isSignature : IsSignatureReading signature (.signature x y response)) :
    IsAccepted publicKey message signature ↔ EquationHolds (.finite keyX keyY) (.finite x y) response
      (challengeNumber (pointEncoding x y) publicKey message) := by
  constructor
  · rintro ⟨otherKeyX, otherKeyY, otherX, otherY, otherResponse, isOtherKey, isOtherSignature, holds⟩
    have isSameKey := (pointReading_isUnique keyFits).unique isOtherKey isKey
    have isSameSignature := (signatureReading_isUnique signatureFits).unique isOtherSignature isSignature
    rw [PointReading.point.injEq] at isSameKey
    rw [SignatureReading.signature.injEq] at isSameSignature
    obtain ⟨rfl, rfl⟩ := isSameKey
    obtain ⟨rfl, rfl, rfl⟩ := isSameSignature
    exact holds
  · intro holds
    exact ⟨keyX, keyY, x, y, response, isKey, isSignature, holds⟩

/-! ## The answer -/

theorem bytesOf_toSlice {length : Usize} (bytes : Array U8 length) : bytesOf (Array.to_slice bytes) = numbersOf bytes := by
  rw [bytesOf, Array.val_to_slice, numbersOf]

/-- `verify_parts` never panics for a key that was read from its bytes and the two parts of a signature. -/
theorem verifyParts_spec (key : verify.PublicKey) (publicKey : List Nat) (isKey : IsKeyOf key publicKey)
    (message : Slice U8) (parts : encoding.SignatureParts) (signature : List Nat)
    (signatureFits : ∀ byte ∈ signature, byte < 256) (hasLength : signature.length = signatureByteCount)
    (noReservedBit : signatureReservedBits signature = 0)
    (isNonce : numbersOf parts.nonce_point = noncePointBytes signature)
    (isResponse : numbersOf parts.response = responseBytes signature) :
    verify.verify_parts key message parts
      ⦃ result => IsVerdict publicKey (bytesOf message) signature result ⦄ := by
  obtain ⟨keyX, keyY, isKeyReading, keyIsPoint, isKeyEncoding⟩ := isKey
  have keyFits : ∀ byte ∈ publicKey, byte < 256 := isKeyEncoding ▸ numbersOf_fit key.encoding
  have isRefusal (cause : error.VerificationError) :=
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec Unit
      (core.convert.FromSame error.VerificationError) cause cause rfl
  unfold verify.verify_parts
  step with decodeParts_spec parts (by rw [isNonce]; exact noncePointBytes_noReservedBit _) as ⟨decoded, isDecoded⟩
  rw [isNonce, isResponse] at isDecoded
  match decoded with
  | .Err (.WrongSignatureLength _) => exact False.elim isDecoded
  | .Err (.SignatureReservedBitsSet _) => exact False.elim isDecoded
  | .Err .EquationFails => exact False.elim isDecoded
  | .Err .NonceCoordinateNotBelowPrime =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (isRefusal _)
    rintro _ rfl
    exact ⟨hasLength, noReservedBit, isDecoded⟩
  | .Err .ResponseNotBelowOrder =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (isRefusal _)
    rintro _ rfl
    exact ⟨hasLength, noReservedBit, isDecoded⟩
  | .Err .NonceNotOnCurve =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (isRefusal _)
    rintro _ rfl
    exact ⟨hasLength, noReservedBit, isDecoded⟩
  | .Ok decoded =>
    obtain ⟨responseIsBelow, y, isParity, nonceIsPoint, _, _⟩ := isDecoded
    have nonceIsOnCurve := nonceIsPoint.2.2.1
    have isEncoding := (eq_signatureEncoding_of_parts signatureFits y nonceIsOnCurve.1 responseIsBelow).mpr
      ⟨hasLength, noReservedBit, rfl, isParity.symm, rfl⟩
    have isReading : IsSignatureReading signature
        (.signature (pointCoordinate (noncePointBytes signature)) y (bigEndianValue (responseBytes signature))) :=
      ⟨nonceIsOnCurve, responseIsBelow, isEncoding⟩
    have isNonceEncoding : noncePointBytes signature =
        pointEncoding (pointCoordinate (noncePointBytes signature)) y :=
      (eq_pointEncoding_iff (noncePointBytes_fit signatureFits) nonceIsOnCurve.1).mpr
        ⟨noncePointBytes_length hasLength, noncePointBytes_noReservedBit _, rfl, isParity.symm⟩
    clear isEncoding
    generalize pointCoordinate (noncePointBytes signature) = x at *
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨challenge, isChallenge⟩
    simp only [lift, bind_ok]
    have hasResponse : (Array.to_slice parts.response).val.length = 66 := by
      rw [Array.val_to_slice]
      exact parts.response.property
    have hasChallenge : (Array.to_slice challenge).val.length = 32 := by
      rw [Array.val_to_slice]
      exact challenge.property
    step with publicNumberFromBytes_spec (Array.to_slice parts.response) (by omega) as ⟨responseWords, holdsResponse⟩
    step with publicNumberFromBytes_spec (Array.to_slice challenge) (by omega) as ⟨challengeWords, holdsChallenge⟩
    rw [bytesOf_toSlice, isResponse] at holdsResponse
    rw [bytesOf_toSlice] at holdsChallenge
    have challengeIsShort : bigEndianValue (numbersOf challenge) < 2 ^ 256 := by
      have isBelow := (bigEndianValue_largest (numbersOf_fit challenge)).1
      rw [bytes_length] at isBelow
      exact isBelow
    step with generatorMinusPoint_spec responseWords challengeWords _ _ holdsResponse holdsChallenge
      (Nat.lt_trans responseIsBelow (by decide)) challengeIsShort key.point _ keyIsPoint
      as ⟨combination, isCombination⟩
    step with equalsAffine_spec combination decoded.nonce_point _ _ isCombination nonceIsPoint as ⟨answer, isAnswer⟩
    rw [isChallenge, isNonce, isKeyEncoding, isNonceEncoding, ← challengeNumber,
      difference_eq_iff keyIsPoint.2.2.1 nonceIsOnCurve,
      ← isAccepted_iff keyFits signatureFits isKeyReading isReading] at isAnswer
    split
    case isTrue holds => exact (WP.spec_ok _).mpr (isAnswer.mp holds)
    case isFalse fails => exact (WP.spec_ok _).mpr ⟨⟨_, _, _, isReading⟩, mt isAnswer.mpr fails⟩

/-- `PublicKey::verify` never panics, for a key that was read from its bytes, any message and any bytes given as a
signature. Its answer is the one that the draft gives, with the first reason of a refusal. -/
theorem verify_spec (key : verify.PublicKey) (publicKey : List Nat) (isKey : IsKeyOf key publicKey)
    (message signature : Slice U8) :
    verify.PublicKey.verify key message signature
      ⦃ result => IsVerdict publicKey (bytesOf message) (bytesOf signature) result ⦄ := by
  have signatureFits : ∀ byte ∈ bytesOf signature, byte < 256 := by
    intro byte isByte
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
    scalar_tac
  have isRefusal (cause : error.VerificationError) :=
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec Unit
      (core.convert.FromSame error.VerificationError) cause cause rfl
  unfold verify.PublicKey.verify
  step with readWire_spec signature as ⟨read, isRead⟩
  match read with
  | .Err .NonceCoordinateNotBelowPrime => exact False.elim isRead
  | .Err .ResponseNotBelowOrder => exact False.elim isRead
  | .Err .NonceNotOnCurve => exact False.elim isRead
  | .Err .EquationFails => exact False.elim isRead
  | .Err (.WrongSignatureLength _) =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (isRefusal _)
    rintro _ rfl
    exact isRead
  | .Err (.SignatureReservedBitsSet _) =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (isRefusal _)
    rintro _ rfl
    exact isRead
  | .Ok parts =>
    obtain ⟨hasLength, noReservedBit, isNonce, isResponse⟩ := isRead
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact verifyParts_spec key publicKey isKey message parts _ signatureFits hasLength noReservedBit isNonce isResponse

/-! ## The theorem -/

/-- The bytes of a key, read, then the signature verified with it: what a program does that receives all three. -/
def verifyBytes (publicKey message signature : Slice U8) : Result Bool := do
  let key ← verify.PublicKey.from_bytes publicKey
  match key with
  | .Ok key => do
    let answer ← verify.PublicKey.verify key message signature
    match answer with
    | .Ok _ => ok true
    | .Err _ => ok false
  | .Err _ => ok false

/-- For any bytes given as a key, a message and a signature, of any length, the crate accepts exactly when draft 6
accepts, and never panics. -/
theorem verifyBytes_spec (publicKey message signature : Slice U8) :
    verifyBytes publicKey message signature ⦃ answer =>
      answer = true ↔ IsAccepted (bytesOf publicKey) (bytesOf message) (bytesOf signature) ⦄ := by
  have areBytes (bytes : Slice U8) : ∀ byte ∈ bytesOf bytes, byte < 256 := by
    intro byte isByte
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp isByte
    scalar_tac
  -- A key that is refused has a reading that is not a point.
  have isRefused {reading : PointReading} (isReading : IsPointReading (bytesOf publicKey) reading)
      (isNotPoint : ∀ x y, reading ≠ .point x y) :
      ¬IsAccepted (bytesOf publicKey) (bytesOf message) (bytesOf signature) := by
    rintro ⟨x, y, _, _, _, isPoint, _⟩
    exact isNotPoint x y ((pointReading_isUnique (areBytes publicKey)).unique isReading isPoint)
  -- And so has a signature that is refused before the equation.
  have isRefusedToo {reading : SignatureReading} (isReading : IsSignatureReading (bytesOf signature) reading)
      (isNotSignature : ∀ x y response, reading ≠ .signature x y response) :
      ¬IsAccepted (bytesOf publicKey) (bytesOf message) (bytesOf signature) := by
    rintro ⟨_, _, x, y, response, _, isSignature, _⟩
    exact isNotSignature x y response
      ((signatureReading_isUnique (areBytes signature)).unique isReading isSignature)
  have saysNo (isNotAccepted : ¬IsAccepted (bytesOf publicKey) (bytesOf message) (bytesOf signature)) :
      (ok false : Result Bool) ⦃ answer =>
        answer = true ↔ IsAccepted (bytesOf publicKey) (bytesOf message) (bytesOf signature) ⦄ :=
    (WP.spec_ok _).mpr (iff_of_false Bool.false_ne_true isNotAccepted)
  unfold verifyBytes
  step with publicKeyFromBytes_spec publicKey as ⟨key, isKeyAnswer⟩
  match key with
  | .Err (.WrongLength _) => exact saysNo (isRefused isKeyAnswer.1 nofun)
  | .Err (.ReservedBitsSet _) => exact saysNo (isRefused isKeyAnswer.1 nofun)
  | .Err .CoordinateNotBelowPrime =>
    exact saysNo (isRefused (reading := .coordinateNotBelowPrime) isKeyAnswer nofun)
  | .Err .NotOnCurve => exact saysNo (isRefused (reading := .notOnCurve) isKeyAnswer nofun)
  | .Ok key =>
    simp only
    step with verify_spec key (bytesOf publicKey) isKeyAnswer message signature as ⟨answer, isAnswer⟩
    match answer with
    | .Ok _ => exact (WP.spec_ok _).mpr (iff_of_true rfl isAnswer)
    | .Err (.WrongSignatureLength _) => exact saysNo (isRefusedToo isAnswer.1 nofun)
    | .Err (.SignatureReservedBitsSet _) => exact saysNo (isRefusedToo isAnswer.1 nofun)
    | .Err .NonceCoordinateNotBelowPrime =>
      exact saysNo (isRefusedToo (reading := .coordinateNotBelowPrime) isAnswer nofun)
    | .Err .ResponseNotBelowOrder =>
      exact saysNo (isRefusedToo (reading := .responseNotBelowOrder) isAnswer nofun)
    | .Err .NonceNotOnCurve =>
      exact saysNo (isRefusedToo (reading := .notOnCurve) isAnswer nofun)
    | .Err .EquationFails => exact saysNo isAnswer.2

end P521Schnorr.Rust
