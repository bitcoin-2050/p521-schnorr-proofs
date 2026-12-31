/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.ExportVerification
public import P521SchnorrRust.ExportedEncodings
public import P521SchnorrRust.ExportedHash
public import P521SchnorrRust.ExportedProduct

/-!
# The verdict that Rocq reads is the one of the draft

`accepts` of `specification/P521Schnorr/ExportVerification.lean` answers yes exactly when the draft accepts, for any
bytes given as a key, a message and a signature, with every table that passes the test `areTables`.
-/

@[expose] public section

namespace P521Schnorr.Exported

open Export (pointRead)

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-! ## The challenge fits in 256 bits -/

theorem squeezeBlocks_areBytes (state : List Lane) (count : Nat) : ∀ byte ∈ squeezeBlocks state count, byte < 256 := by
  induction count generalizing state with
  | zero => exact fun _ isByte => absurd isByte List.not_mem_nil
  | succ count areBytes =>
    intro byte isByte
    rcases List.mem_append.mp isByte with isFirst | isLater
    · obtain ⟨position, _, rfl⟩ := List.mem_map.mp isFirst
      exact Nat.mod_lt _ (by decide)
    · exact areBytes _ byte isLater

theorem challengeNumber_isShort (noncePoint publicKey message : List Nat) :
    challengeNumber noncePoint publicKey message < 2 ^ 256 := by
  have areBytes : ∀ byte ∈ challengeBytes noncePoint publicKey message, byte < 256 :=
    fun byte isByte => squeezeBlocks_areBytes _ _ byte (List.mem_of_mem_take isByte)
  have isShort : (challengeBytes noncePoint publicKey message).length ≤ 32 := List.length_take_le _ _
  calc challengeNumber noncePoint publicKey message
      < 256 ^ (challengeBytes noncePoint publicKey message).length := (bigEndianValue_largest areBytes).1
    _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by decide) isShort
    _ = 2 ^ 256 := by decide

/-! ## What is read in the bytes -/

/-- A point is read exactly when the bytes are its encoding. -/
theorem pointRead_isReading {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256)
    (hasLength : bytes.length = pointByteCount) {x y : Nat} (isRead : pointRead (Export.pointAnswer bytes) = some (x, y)) :
    IsPointReading bytes (.point x (y % fieldPrime)) := by
  have isReading := pointAnswer_isReading areBytes hasLength
  cases answer : Export.pointAnswer bytes with
  | point readX readY =>
    rw [answer] at isRead isReading
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj isRead)
    exact isReading
  | _ => rw [answer] at isRead; exact absurd isRead nofun

theorem pointRead_of_isReading {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256) {x y : Nat}
    (isPoint : IsPointReading bytes (.point x y)) :
    ∃ readY, pointRead (Export.pointAnswer bytes) = some (x, readY) ∧ readY % fieldPrime = y := by
  have hasLength : bytes.length = pointByteCount := ((eq_pointEncoding_iff areBytes isPoint.1.1).mp isPoint.2).1
  have isSame := (pointReading_isUnique areBytes).unique (pointAnswer_isReading areBytes hasLength) isPoint
  cases answer : Export.pointAnswer bytes with
  | point readX readY =>
    rw [answer] at isSame
    obtain ⟨rfl, isY⟩ := PointReading.point.inj isSame
    exact ⟨readY, rfl, isY⟩
  | _ => rw [answer] at isSame; exact absurd isSame nofun

theorem order_eq : Export.order = groupOrder := by decide

theorem hasReservedSignatureBits_iff {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) :
    Export.hasReservedSignatureBits wire = false ↔ signatureReservedBits wire = 0 := by
  match wire with
  | [] => decide
  | first :: lower =>
    have areSame : ∀ byte : Fin 256, (!Nat.beq (byte.val / 4 % 32) 0) = false ↔ byte.val &&& 0x7c = 0 := by
      decide +kernel
    exact areSame ⟨first, areBytes first List.mem_cons_self⟩

/-- A signature is read exactly when its two parts are. -/
theorem isSignatureReading_iff {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) {x y response : Nat} :
    IsSignatureReading wire (.signature x y response) ↔ wire.length = signatureByteCount ∧
      signatureReservedBits wire = 0 ∧ response < groupOrder ∧ bigEndianValue (responseBytes wire) = response ∧
      IsPointReading (noncePointBytes wire) (.point x y) := by
  constructor
  · rintro ⟨isOnCurve, isBelow, isEncoding⟩
    have parts := (eq_signatureEncoding_of_parts areBytes y isOnCurve.1 isBelow).mp isEncoding
    have isNonce := ((eq_signatureEncoding_iff areBytes y isOnCurve.1 isBelow).mp isEncoding).2.2.1
    exact ⟨parts.1, parts.2.1, isBelow, parts.2.2.2.2, isOnCurve, isNonce⟩
  · rintro ⟨hasLength, noReservedBit, isBelow, isResponse, isOnCurve, isNonce⟩
    obtain ⟨_, _, isX, isParity⟩ := (eq_pointEncoding_iff (noncePointBytes_fit areBytes) isOnCurve.1).mp isNonce
    exact ⟨isOnCurve, isBelow, (eq_signatureEncoding_of_parts areBytes y isOnCurve.1 isBelow).mpr
      ⟨hasLength, noReservedBit, isX, isParity, isResponse⟩⟩

/-! ## The verdict -/

theorem isAffineForm_ofRead (x y : Nat) : IsAffineForm x y (.finite x (y % fieldPrime)) :=
  ⟨rfl, (Nat.mod_mod _ _).symm⟩

/-- The equation that is asked of two points that were read is the one of the draft. -/
theorem isEquationTrue_iff {tables : Export.Tables} (areTables : Export.areTables tables = true)
    {publicKey noncePoint response : List Nat} (message : List Nat) {keyX keyY x y : Nat}
    (isKey : IsPointReading publicKey (.point keyX (keyY % fieldPrime)))
    (isNonce : IsPointReading noncePoint (.point x (y % fieldPrime))) (isBelow : bigEndianValue response < groupOrder) :
    Export.isEquationTrue tables message noncePoint response (some (keyX, keyY)) (some (x, y)) = true ↔
      EquationHolds (.finite keyX (keyY % fieldPrime)) (.finite x (y % fieldPrime)) (bigEndianValue response)
        (challengeNumber (pointEncoding x (y % fieldPrime)) publicKey message) := by
  have isOnCurve : Export.isOnCurve keyX keyY = true := by
    rw [isOnCurve_iff, Nat.mod_eq_of_lt isKey.1.1]
    exact isKey.1
  have keyIsEncoded : Export.pointEncoding keyX keyY = publicKey := by
    rw [pointEncoding_eq, Nat.mod_eq_of_lt isKey.1.1]
    exact isKey.2.symm
  rw [Export.isEquationTrue, isOnCurve, Bool.true_and, keyIsEncoded, challengeOf_eq, numberOf_eq, numberOf_eq,
    ← challengeNumber.eq_def, ← isNonce.2]
  exact generatorMinusPoint_isPoint_iff areTables (Nat.lt_trans isBelow (by decide)) (challengeNumber_isShort _ _ _)
    (isAffineForm_ofRead keyX keyY) isKey.1 (isAffineForm_ofRead x y) isNonce.1

/-- The exported verdict is the one of the draft. -/
theorem accepts_iff {tables : Export.Tables} (areTables : Export.areTables tables = true)
    {publicKey signature : List Nat} (message : List Nat) (keyIsBytes : ∀ byte ∈ publicKey, byte < 256)
    (signatureIsBytes : ∀ byte ∈ signature, byte < 256) :
    Export.accepts tables publicKey message signature = true ↔ IsAccepted publicKey message signature := by
  simp only [Export.accepts, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ← Bool.not_eq_true, Nat.ble_eq, Nat.not_le,
    numberOf_eq, order_eq, noncePointBytes_eq signatureIsBytes, responseBytes_eq signatureIsBytes]
  rw [Bool.not_eq_true, hasReservedSignatureBits_iff signatureIsBytes]
  constructor
  · rintro ⟨keyLength, signatureLength, noReservedBit, isBelow, isTrue⟩
    match keyRead : pointRead (Export.pointAnswer publicKey),
      nonceRead : pointRead (Export.pointAnswer (noncePointBytes signature)) with
    | none, none => rw [keyRead, nonceRead] at isTrue; exact absurd isTrue nofun
    | none, some _ => rw [keyRead, nonceRead] at isTrue; exact absurd isTrue nofun
    | some _, none => rw [keyRead, nonceRead] at isTrue; exact absurd isTrue nofun
    | some (keyX, keyY), some (x, y) =>
      rw [keyRead, nonceRead] at isTrue
      have isKey := pointRead_isReading keyIsBytes keyLength keyRead
      have isNonce := pointRead_isReading (noncePointBytes_fit signatureIsBytes) (noncePointBytes_length signatureLength)
        nonceRead
      exact ⟨keyX, _, x, _, _, isKey, (isSignatureReading_iff signatureIsBytes).mpr
        ⟨signatureLength, noReservedBit, isBelow, rfl, isNonce⟩, (isEquationTrue_iff areTables message isKey isNonce
        isBelow).mp isTrue⟩
  · rintro ⟨keyX, keyY, x, y, response, isKey, isSignature, holds⟩
    obtain ⟨signatureLength, noReservedBit, isBelow, rfl, isNonce⟩ :=
      (isSignatureReading_iff signatureIsBytes).mp isSignature
    obtain ⟨keyReadY, keyRead, rfl⟩ := pointRead_of_isReading keyIsBytes isKey
    obtain ⟨readY, nonceRead, rfl⟩ := pointRead_of_isReading (noncePointBytes_fit signatureIsBytes) isNonce
    refine ⟨((eq_pointEncoding_iff keyIsBytes isKey.1.1).mp isKey.2).1, signatureLength, noReservedBit, isBelow, ?_⟩
    rw [keyRead, nonceRead]
    exact (isEquationTrue_iff areTables message isKey isNonce isBelow).mpr holds

end P521Schnorr.Exported
