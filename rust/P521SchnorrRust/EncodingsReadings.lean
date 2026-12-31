/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Encoding
public import P521SchnorrRust.PointsReading

/-!
# Each byte string has one reading and only one

The readings of `specification/P521Schnorr/Encoding.lean` cover every byte string and exclude one another: a
point or a signature is read exactly when the bytes are its encoding, and each refusal has one cause. Nothing
here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-! ## Bytes and numbers -/

theorem bigEndianBytes_succ (count number : Nat) :
    bigEndianBytes (count + 1) number = number / 256 ^ count % 256 :: bigEndianBytes count number := by
  simp [bigEndianBytes, List.range_succ]

theorem bigEndianBytes_length (count number : Nat) : (bigEndianBytes count number).length = count := by
  simp [bigEndianBytes]

/-- The bytes written for a number stand for this number, when there are enough of them. -/
theorem bigEndianValue_bigEndianBytes (count number : Nat) :
    bigEndianValue (bigEndianBytes count number) = number % 256 ^ count := by
  induction count with
  | zero => simp [bigEndianBytes, bigEndianValue, Nat.mod_one]
  | succ count isInduction =>
    rw [bigEndianBytes_succ, bigEndianValue_cons, bigEndianBytes_length, isInduction, Nat.pow_succ, Nat.mod_mul]
    ring

/-- Bytes are those written for their number. -/
theorem bigEndianBytes_bigEndianValue {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256) :
    bigEndianBytes bytes.length (bigEndianValue bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons first lower isInduction =>
    have firstFits : first < 256 := areBytes first List.mem_cons_self
    have lowerFit : ∀ byte ∈ lower, byte < 256 := fun byte isByte => areBytes byte (List.mem_cons_of_mem _ isByte)
    have lowerIsBelow := (bigEndianValue_largest lowerFit).1
    have ignoresFirst (count : Nat) (isCount : count ≤ lower.length) :
        bigEndianBytes count (first * 256 ^ lower.length + bigEndianValue lower) =
          bigEndianBytes count (bigEndianValue lower) := by
      refine List.map_congr_left fun position isPosition => ?_
      have isBelow : position < lower.length := by
        have := List.mem_range.mp (List.mem_reverse.mp isPosition)
        omega
      obtain ⟨rest, isRest⟩ := Nat.exists_eq_add_of_lt isBelow
      have isMultiple : first * 256 ^ lower.length = 256 ^ position * (256 * (first * 256 ^ rest)) := by
        rw [isRest, Nat.pow_succ, Nat.pow_add]
        ring
      rw [isMultiple, Nat.mul_add_div (by positivity), Nat.mul_add_mod]
    rw [List.length_cons, bigEndianBytes_succ, bigEndianValue_cons, ignoresFirst _ (Nat.le_refl _),
      isInduction lowerFit, Nat.mul_comm first, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lowerIsBelow,
      Nat.add_zero, Nat.mod_eq_of_lt firstFits]

/-- Bytes are the encoding of a number that fits exactly when they stand for it. -/
theorem eq_bigEndianBytes_iff {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256) {count number : Nat}
    (numberFits : number < 256 ^ count) :
    bytes = bigEndianBytes count number ↔ bytes.length = count ∧ bigEndianValue bytes = number := by
  constructor
  · intro isEncoding
    rw [isEncoding, bigEndianBytes_length, bigEndianValue_bigEndianBytes, Nat.mod_eq_of_lt numberFits]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (bigEndianBytes_bigEndianValue areBytes).symm

/-! ## The first byte -/

/-- The bits of the first byte of a point, as quotients and rests. -/
theorem pointFirstByte_bits {first : Nat} (isByte : first < 256) :
    first &&& 0x7e = 2 * (first / 2 % 64) ∧ first &&& 0x7f = first % 128 ∧ first >>> 7 = first / 128 := by
  have areBits : ∀ byte : Fin 256, byte.val &&& 0x7e = 2 * (byte.val / 2 % 64) ∧
      byte.val &&& 0x7f = byte.val % 128 ∧ byte.val >>> 7 = byte.val / 128 := by decide +kernel
  exact areBits ⟨first, isByte⟩

/-- The first byte of a signature is made of the two first bytes that are read in it. -/
theorem signatureFirstByte_joined {first : Nat} (isByte : first < 256) (noReservedBit : first &&& 0x7c = 0) :
    first &&& 0x81 ||| (first >>> 1 &&& 1) <<< 1 = first := by
  have areJoined : ∀ byte : Fin 256, byte.val &&& 0x7c = 0 →
      byte.val &&& 0x81 ||| (byte.val >>> 1 &&& 1) <<< 1 = byte.val := by decide +kernel
  exact areJoined ⟨first, isByte⟩ noReservedBit

/-- The two first bytes are read back in the first byte that joins them. -/
theorem signatureFirstByte_split {pointFirst scalarFirst : Nat} (isByte : pointFirst < 256)
    (noReservedBit : pointFirst &&& 0x7e = 0) (isBit : scalarFirst < 2) :
    (pointFirst ||| scalarFirst <<< 1) &&& 0x7c = 0 ∧ (pointFirst ||| scalarFirst <<< 1) &&& 0x81 = pointFirst ∧
      (pointFirst ||| scalarFirst <<< 1) >>> 1 &&& 1 = scalarFirst := by
  have areSplit : ∀ byte : Fin 256, ∀ bit : Fin 2, byte.val &&& 0x7e = 0 →
      (byte.val ||| bit.val <<< 1) &&& 0x7c = 0 ∧ (byte.val ||| bit.val <<< 1) &&& 0x81 = byte.val ∧
        (byte.val ||| bit.val <<< 1) >>> 1 &&& 1 = bit.val := by decide +kernel
  exact areSplit ⟨pointFirst, isByte⟩ ⟨scalarFirst, isBit⟩ noReservedBit

/-! ## The readings of a point -/

/-- The bytes of a number are bytes. -/
theorem bigEndianBytes_fit (count number : Nat) : ∀ byte ∈ bigEndianBytes count number, byte < 256 := by
  intro byte isByte
  obtain ⟨position, _, rfl⟩ := List.mem_map.mp isByte
  exact Nat.mod_lt _ (by decide)

/-- Bytes encode a point exactly when their length is the right one, no reserved bit is set, and the coordinate and
the parity that are read are those of the point. -/
theorem eq_pointEncoding_iff {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256) {x y : Nat}
    (xIsBelow : x < fieldPrime) : bytes = pointEncoding x y ↔ bytes.length = pointByteCount ∧
      pointReservedBits bytes = 0 ∧ pointCoordinate bytes = x ∧ pointParity bytes = y % 2 := by
  have xIsShort : x < 2 * 256 ^ 65 := Nat.lt_trans xIsBelow (by decide)
  have parityUnit : 2 ^ 527 = 128 * 256 ^ 65 := by decide
  have wordFits : x + 2 ^ 527 * (y % 2) < 256 ^ pointByteCount := by
    have isBit : y % 2 < 2 := Nat.mod_lt _ (by decide)
    have isWhole : 256 ^ pointByteCount = 256 * 256 ^ 65 := by decide
    rw [parityUnit, isWhole]
    generalize 256 ^ 65 = unit at *
    interval_cases y % 2 <;> omega
  rw [pointEncoding, eq_bigEndianBytes_iff areBytes wordFits]
  refine and_congr_right fun hasLength => ?_
  match bytes with
  | [] => exact absurd hasLength (by decide)
  | first :: lower =>
    have hasLower : lower.length = 65 := Nat.succ.inj hasLength
    have firstFits : first < 256 := areBytes first List.mem_cons_self
    have lowerIsBelow := (bigEndianValue_largest fun byte isByte => areBytes byte (List.mem_cons_of_mem _ isByte)).1
    obtain ⟨isReserved, isKept, isParity⟩ := pointFirstByte_bits firstFits
    have isBit : y % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [pointReservedBits, pointCoordinate, pointParity, List.headD_cons, List.tail_cons, isReserved, isKept,
      isParity, bigEndianValue_cons, bigEndianValue_cons, hasLower, parityUnit]
    rw [hasLower] at lowerIsBelow
    generalize bigEndianValue lower = lowerValue at *
    generalize y % 2 = parity at *
    -- The first byte is `128 a + 2 r + b`: its parity bit, its reserved bits, and the high bit of x.
    obtain ⟨a, r, b, isFirst, aFits, rFits, bFits⟩ : ∃ a r b, first = 128 * a + 2 * r + b ∧ a < 2 ∧ r < 64 ∧ b < 2 :=
      ⟨first / 128, first / 2 % 64, first % 2, by omega, by omega, by omega, by omega⟩
    have isA : first / 128 = a := by omega
    have isR : first / 2 % 64 = r := by omega
    have isB : first % 128 = 2 * r + b := by omega
    rw [isA, isR, isB, isFirst]
    generalize 256 ^ 65 = unit at *
    constructor
    · intro isWord
      have isZero : r = 0 := by
        by_contra isNotZero
        have isLarge : 1 * unit ≤ r * unit := Nat.mul_le_mul_right _ (by omega)
        have isSmall : r * unit ≤ 63 * unit := Nat.mul_le_mul_right _ (by omega)
        interval_cases a <;> interval_cases b <;> interval_cases parity <;>
          simp only [Nat.add_mul, Nat.mul_assoc] at isWord <;> omega
      subst isZero
      interval_cases a <;> interval_cases b <;> interval_cases parity <;> omega
    · rintro ⟨isZero, isX, rfl⟩
      have isZero : r = 0 := by omega
      subst isZero
      rw [← isX]
      ring

/-- Every byte string has one reading as a point, and only one. -/
theorem pointReading_isUnique {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256) :
    ∃! reading, IsPointReading bytes reading := by
  have isEncoding {x y : Nat} (isOnCurve : IsOnCurve (.finite x y)) := eq_pointEncoding_iff areBytes (y := y) isOnCurve.1
  by_cases hasLength : bytes.length = pointByteCount
  case neg =>
    refine ⟨.wrongLength, hasLength, fun other isOther => ?_⟩
    cases other with
    | wrongLength => rfl
    | point x y => exact absurd ((isEncoding isOther.1).mp isOther.2).1 hasLength
    | _ => exact absurd isOther.1 hasLength
  by_cases noReservedBit : pointReservedBits bytes = 0
  case neg =>
    refine ⟨.reservedBitsSet, ⟨hasLength, noReservedBit⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => rfl
    | point x y => exact absurd ((isEncoding isOther.1).mp isOther.2).2.1 noReservedBit
    | _ => exact absurd isOther.2.1 noReservedBit
  by_cases isBelow : pointCoordinate bytes < fieldPrime
  case neg =>
    refine ⟨.coordinateNotBelowPrime, ⟨hasLength, noReservedBit, Nat.le_of_not_lt isBelow⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => exact absurd noReservedBit isOther.2
    | coordinateNotBelowPrime => rfl
    | notOnCurve => exact absurd isOther.2.2.1 isBelow
    | point x y =>
      have isX := ((isEncoding isOther.1).mp isOther.2).2.2.1
      exact absurd (isX ▸ isOther.1.1) isBelow
  by_cases hasPoint : HasNoPoint (pointCoordinate bytes) (pointParity bytes)
  case pos =>
    refine ⟨.notOnCurve, ⟨hasLength, noReservedBit, isBelow, hasPoint⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => exact absurd noReservedBit isOther.2
    | coordinateNotBelowPrime => exact absurd isBelow (Nat.not_lt_of_le isOther.2.2)
    | notOnCurve => rfl
    | point x y =>
      obtain ⟨_, _, isX, isParity⟩ := (isEncoding isOther.1).mp isOther.2
      exact absurd (isX ▸ isOther.1) (hasPoint y isParity.symm)
  case neg =>
    simp only [HasNoPoint, not_forall, not_not] at hasPoint
    obtain ⟨y, isParity, isOnCurve⟩ := hasPoint
    refine ⟨.point (pointCoordinate bytes) y,
      ⟨isOnCurve, (isEncoding isOnCurve).mpr ⟨hasLength, noReservedBit, rfl, isParity.symm⟩⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => exact absurd noReservedBit isOther.2
    | coordinateNotBelowPrime => exact absurd isBelow (Nat.not_lt_of_le isOther.2.2)
    | notOnCurve => exact absurd isOnCurve (isOther.2.2.2 y isParity)
    | point otherX otherY =>
      obtain ⟨_, _, isX, isOtherParity⟩ := (isEncoding isOther.1).mp isOther.2
      have otherIsOnCurve := isOther.1
      rw [← isX] at otherIsOnCurve ⊢
      rw [sameParity_eq otherIsOnCurve isOnCurve (isOtherParity.symm.trans isParity.symm)]

/-! ## The readings of a signature -/

/-- The bytes of an encoded point: a first byte without a reserved bit, then 65 others. -/
theorem pointEncoding_eq_cons {x : Nat} (y : Nat) (xIsBelow : x < fieldPrime) :
    ∃ first lower, pointEncoding x y = first :: lower ∧ lower.length = 65 ∧ first < 256 ∧ first &&& 0x7e = 0 := by
  have hasParts := ((eq_pointEncoding_iff (bytes := pointEncoding x y) (bigEndianBytes_fit _ _) xIsBelow).mp rfl).2.1
  have isCons : pointEncoding x y = _ :: _ := bigEndianBytes_succ 65 _
  rw [isCons, pointReservedBits, List.headD_cons] at hasParts
  exact ⟨_, _, isCons, bigEndianBytes_length _ _, Nat.mod_lt _ (by decide), hasParts⟩

/-- The bytes of an encoded scalar: a bit, then 65 bytes. -/
theorem scalarEncoding_eq_cons {scalar : Nat} (isBelow : scalar < groupOrder) :
    ∃ first lower, scalarEncoding scalar = first :: lower ∧ lower.length = 65 ∧ first < 2 := by
  have isShort : scalar < 256 ^ 65 * 2 := Nat.lt_trans isBelow (by decide)
  have isBit : scalar / 256 ^ 65 < 2 := Nat.div_lt_of_lt_mul isShort
  exact ⟨_, _, bigEndianBytes_succ 65 _, bigEndianBytes_length _ _, Nat.lt_of_le_of_lt (Nat.mod_le _ _) isBit⟩

/-- Bytes encode a signature exactly when their length is the right one, no reserved bit is set, and the bytes that
are read for its point and its number are the encodings of both. -/
theorem eq_signatureEncoding_iff {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) {x response : Nat}
    (y : Nat) (xIsBelow : x < fieldPrime) (responseIsBelow : response < groupOrder) :
    wire = signatureEncoding x y response ↔ wire.length = signatureByteCount ∧ signatureReservedBits wire = 0 ∧
      noncePointBytes wire = pointEncoding x y ∧ responseBytes wire = scalarEncoding response := by
  obtain ⟨pointFirst, pointLower, isPoint, hasPointLower, isByte, noReservedBit⟩ := pointEncoding_eq_cons y xIsBelow
  obtain ⟨scalarFirst, scalarLower, isScalar, hasScalarLower, isBit⟩ := scalarEncoding_eq_cons responseIsBelow
  rw [signatureEncoding, isPoint, isScalar, joinedEncoding]
  simp only [List.headD_cons, List.tail_cons]
  constructor
  · rintro rfl
    obtain ⟨isReserved, isPointFirst, isScalarFirst⟩ := signatureFirstByte_split isByte noReservedBit isBit
    simp only [signatureReservedBits, noncePointBytes, responseBytes, List.headD_cons, List.drop_succ_cons,
      List.drop_zero, isReserved, isPointFirst, isScalarFirst, List.length_cons, List.length_append, hasPointLower,
      hasScalarLower, signatureByteCount]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_eq hasPointLower.symm), List.take_of_length_le
        (Nat.le_of_eq hasPointLower)]
    · rw [← hasPointLower, List.drop_left, hasPointLower, List.take_of_length_le (Nat.le_of_eq hasScalarLower)]
  · rintro ⟨hasLength, isReserved, isNonce, isResponse⟩
    match wire with
    | [] => exact absurd hasLength (by decide)
    | first :: rest =>
      have hasRest : rest.length = 130 := Nat.succ.inj hasLength
      simp only [signatureReservedBits, noncePointBytes, responseBytes, List.headD_cons, List.drop_succ_cons,
        List.drop_zero, List.cons.injEq] at isReserved isNonce isResponse
      rw [List.take_of_length_le (by rw [List.length_drop, hasRest] : (rest.drop 65).length ≤ 65)] at isResponse
      rw [← isNonce.1, ← isNonce.2, ← isResponse.1, ← isResponse.2, List.take_append_drop,
        signatureFirstByte_joined (areBytes first List.mem_cons_self) isReserved]

/-- The two parts of a signature are bytes. -/
theorem noncePointBytes_fit {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) :
    ∀ byte ∈ noncePointBytes wire, byte < 256 := by
  intro byte isByte
  rcases List.mem_cons.mp isByte with rfl | isLower
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · exact areBytes byte (List.mem_of_mem_drop (List.mem_of_mem_take isLower))

theorem responseBytes_fit {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) :
    ∀ byte ∈ responseBytes wire, byte < 256 := by
  intro byte isByte
  rcases List.mem_cons.mp isByte with rfl | isLower
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · exact areBytes byte (List.mem_of_mem_drop (List.mem_of_mem_take isLower))

theorem noncePointBytes_length {wire : List Nat} (hasLength : wire.length = signatureByteCount) :
    (noncePointBytes wire).length = pointByteCount := by
  rw [noncePointBytes, List.length_cons, List.length_take, List.length_drop, hasLength]
  decide

theorem responseBytes_length {wire : List Nat} (hasLength : wire.length = signatureByteCount) :
    (responseBytes wire).length = pointByteCount := by
  rw [responseBytes, List.length_cons, List.length_take, List.length_drop, hasLength]
  decide

/-- The bytes that are read for the point of a signature never have a reserved bit. -/
theorem noncePointBytes_noReservedBit (wire : List Nat) : pointReservedBits (noncePointBytes wire) = 0 := by
  rw [pointReservedBits, noncePointBytes, List.headD_cons, Nat.and_assoc, (by decide : 0x81 &&& 0x7e = 0),
    Nat.and_zero]

/-- Bytes without a reserved bit encode the signature whose coordinate, parity and number are read in them. -/
theorem eq_signatureEncoding_of_parts {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) {x response : Nat}
    (y : Nat) (xIsBelow : x < fieldPrime) (responseIsBelow : response < groupOrder) :
    wire = signatureEncoding x y response ↔ wire.length = signatureByteCount ∧ signatureReservedBits wire = 0 ∧
      pointCoordinate (noncePointBytes wire) = x ∧ pointParity (noncePointBytes wire) = y % 2 ∧
      bigEndianValue (responseBytes wire) = response := by
  rw [eq_signatureEncoding_iff areBytes y xIsBelow responseIsBelow]
  refine and_congr_right fun hasLength => and_congr_right fun _ => ?_
  rw [eq_pointEncoding_iff (noncePointBytes_fit areBytes) xIsBelow, scalarEncoding,
    eq_bigEndianBytes_iff (responseBytes_fit areBytes) (Nat.lt_trans responseIsBelow (by decide)),
    and_iff_right (noncePointBytes_length hasLength), and_iff_right (noncePointBytes_noReservedBit wire),
    and_iff_right (responseBytes_length hasLength), and_assoc]

/-- Every byte string has one reading as a signature, and only one. -/
theorem signatureReading_isUnique {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) :
    ∃! reading, IsSignatureReading wire reading := by
  have isEncoding {x y response : Nat} (isSignature : IsOnCurve (.finite x y) ∧ response < groupOrder ∧
      wire = signatureEncoding x y response) :=
    (eq_signatureEncoding_of_parts areBytes y isSignature.1.1 isSignature.2.1).mp isSignature.2.2
  by_cases hasLength : wire.length = signatureByteCount
  case neg =>
    refine ⟨.wrongLength, hasLength, fun other isOther => ?_⟩
    cases other with
    | wrongLength => rfl
    | signature x y response => exact absurd (isEncoding isOther).1 hasLength
    | _ => exact absurd isOther.1 hasLength
  by_cases noReservedBit : signatureReservedBits wire = 0
  case neg =>
    refine ⟨.reservedBitsSet, ⟨hasLength, noReservedBit⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => rfl
    | signature x y response => exact absurd (isEncoding isOther).2.1 noReservedBit
    | _ => exact absurd isOther.2.1 noReservedBit
  by_cases xIsBelow : pointCoordinate (noncePointBytes wire) < fieldPrime
  case neg =>
    refine ⟨.coordinateNotBelowPrime, ⟨hasLength, noReservedBit, Nat.le_of_not_lt xIsBelow⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => exact absurd noReservedBit isOther.2
    | coordinateNotBelowPrime => rfl
    | signature x y response => exact absurd ((isEncoding isOther).2.2.1 ▸ isOther.1.1) xIsBelow
    | _ => exact absurd isOther.2.2.1 xIsBelow
  by_cases responseIsBelow : bigEndianValue (responseBytes wire) < groupOrder
  case neg =>
    refine ⟨.responseNotBelowOrder, ⟨hasLength, noReservedBit, xIsBelow, Nat.le_of_not_lt responseIsBelow⟩,
      fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => exact absurd noReservedBit isOther.2
    | coordinateNotBelowPrime => exact absurd xIsBelow (Nat.not_lt_of_le isOther.2.2)
    | responseNotBelowOrder => rfl
    | notOnCurve => exact absurd isOther.2.2.2.1 responseIsBelow
    | signature x y response => exact absurd ((isEncoding isOther).2.2.2.2 ▸ isOther.2.1) responseIsBelow
  by_cases hasPoint : HasNoPoint (pointCoordinate (noncePointBytes wire)) (pointParity (noncePointBytes wire))
  case pos =>
    refine ⟨.notOnCurve, ⟨hasLength, noReservedBit, xIsBelow, responseIsBelow, hasPoint⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => exact absurd noReservedBit isOther.2
    | coordinateNotBelowPrime => exact absurd xIsBelow (Nat.not_lt_of_le isOther.2.2)
    | responseNotBelowOrder => exact absurd responseIsBelow (Nat.not_lt_of_le isOther.2.2.2)
    | notOnCurve => rfl
    | signature x y response =>
      obtain ⟨_, _, isX, isParity, _⟩ := isEncoding isOther
      exact absurd (isX ▸ isOther.1) (hasPoint y isParity.symm)
  case neg =>
    simp only [HasNoPoint, not_forall, not_not] at hasPoint
    obtain ⟨y, isParity, isOnCurve⟩ := hasPoint
    refine ⟨.signature (pointCoordinate (noncePointBytes wire)) y (bigEndianValue (responseBytes wire)),
      ⟨isOnCurve, responseIsBelow, (eq_signatureEncoding_of_parts areBytes y xIsBelow responseIsBelow).mpr
        ⟨hasLength, noReservedBit, rfl, isParity.symm, rfl⟩⟩, fun other isOther => ?_⟩
    cases other with
    | wrongLength => exact absurd hasLength isOther
    | reservedBitsSet => exact absurd noReservedBit isOther.2
    | coordinateNotBelowPrime => exact absurd xIsBelow (Nat.not_lt_of_le isOther.2.2)
    | responseNotBelowOrder => exact absurd responseIsBelow (Nat.not_lt_of_le isOther.2.2.2)
    | notOnCurve => exact absurd isOnCurve (isOther.2.2.2.2 y isParity)
    | signature otherX otherY otherResponse =>
      obtain ⟨_, _, isX, isOtherParity, isResponse⟩ := isEncoding isOther
      have otherIsOnCurve := isOther.1
      rw [← isX] at otherIsOnCurve ⊢
      rw [sameParity_eq otherIsOnCurve isOnCurve (isOtherParity.symm.trans isParity.symm), isResponse]

end P521Schnorr
