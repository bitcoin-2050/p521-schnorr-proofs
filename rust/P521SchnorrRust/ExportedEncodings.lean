/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.ExportedPoints
public import P521SchnorrRust.EncodingsReadings

/-!
# The encodings that Rocq reads are those of the specification

`specification/P521Schnorr/Export.lean` says in plain words which bytes the C writes, and what it answers to the
bytes it reads. Here is that these are the encoding and the readings of the draft.
-/

@[expose] public section

namespace P521Schnorr.Exported

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-! ## Writing -/

theorem numberOf_eq (bytes : List Nat) : Export.numberOf bytes = bigEndianValue bytes := rfl

theorem bigEndianBytes_eq (count number : Nat) : Export.bigEndianBytes count number = bigEndianBytes count number := by
  induction count with
  | zero => rfl
  | succ count isInduction => rw [Export.bigEndianBytes, isInduction, bigEndianBytes_succ]

/-- The bytes of a point are `C(P)` for its coordinates below p. -/
theorem pointEncoding_eq (x y : Nat) :
    Export.pointEncoding x y = pointEncoding (x % fieldPrime) (y % fieldPrime) := bigEndianBytes_eq _ _

/-! ## The y of a parity -/

-- A power of 519 bits is never computed.
attribute [local irreducible] Export.rootCandidate Export.yOfParity

theorem rootCandidate_eq (x : Nat) : Export.rootCandidate x = Export.rightSide x ^ squareRootExponent := by
  unfold Export.rootCandidate
  rfl

theorem isOdd_iff (number : Nat) : Export.isOdd number = true ↔ number % fieldPrime % 2 = 1 := by
  rw [Export.isOdd, Nat.beq_eq]
  rfl

/-- The parity that is asked for, against the one of a number. -/
theorem parity_iff (number : Nat) (yIsOdd : Bool) :
    Export.differ (Export.isOdd number) yIsOdd = false ↔ number % fieldPrime % 2 = yIsOdd.toNat := by
  have isKnown := isOdd_iff number
  have isBit : number % fieldPrime % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize Export.isOdd number = isOdd at isKnown ⊢
  generalize number % fieldPrime % 2 = parity at *
  cases isOdd <;> cases yIsOdd <;> simp [Export.differ] at isKnown ⊢ <;> omega

/-- The search for y in the powers of the right side, whatever they are. -/
def chosenY (side root : Nat) (yIsOdd : Bool) : Option Nat :=
  bif Export.isSame (root ^ 2) side then
    bif Export.differ (Export.isOdd (bif Export.differ (Export.isOdd root) yIsOdd then Export.difference 0 root else root)) yIsOdd
    then none else some (bif Export.differ (Export.isOdd root) yIsOdd then Export.difference 0 root else root)
  else none

theorem yOfParity_eq (x : Nat) (yIsOdd : Bool) :
    Export.yOfParity x yIsOdd = chosenY (Export.rightSide x) (Export.rootCandidate x) yIsOdd := by
  rw [Export.yOfParity, Export.yCandidate, chosenY]

/-- The search for y, for a number that is the root candidate of another one. -/
theorem chosenY_spec {F : Type} [Field F] [CharP F fieldPrime] {x side root : Nat}
    (isSide : (side : F) = x ^ 3 - 3 * x + curveCoefficient) (isPower : root = side ^ squareRootExponent)
    (yIsOdd : Bool) :
    match chosenY side root yIsOdd with
    | some y => y % fieldPrime % 2 = yIsOdd.toNat ∧ IsOnCurve (.finite (x % fieldPrime) (y % fieldPrime))
    | none => ∀ y, y % 2 = yIsOdd.toNat → ¬IsOnCurve (.finite (x % fieldPrime) y) := by
  have isRoot : Export.isSame (root ^ 2) side = true ↔
      IsOnCurve (.finite (x % fieldPrime) (root % fieldPrime)) := by
    rw [isSame_iff (F := F), Rust.isOnCurve_modulo_iff (F := F), Nat.cast_pow, isSide]
  have noRoot {y : Nat} (isOnCurve : IsOnCurve (.finite (x % fieldPrime) y)) :
      IsOnCurve (.finite (x % fieldPrime) (root % fieldPrime)) := by
    have isSquare : IsCongruent fieldPrime (y ^ 2) side := by
      rw [← cast_eq_iff (F := F), Nat.cast_pow, isSide, ← Rust.isOnCurve_modulo_iff (F := F),
        Nat.mod_eq_of_lt isOnCurve.2.1]
      exact isOnCurve
    have isCandidate := (cast_eq_iff (F := F) _ _).mpr (power_isSquareRoot isSquare)
    rw [← isPower, Nat.cast_pow, isSide] at isCandidate
    exact (Rust.isOnCurve_modulo_iff (F := F) _ _).mpr isCandidate
  clear isPower
  rw [chosenY]
  cases isAnswer : Export.isSame (root ^ 2) side with
  | false =>
    rw [Bool.cond_false]
    intro y _ isOnCurve
    rw [isRoot.mpr (noRoot isOnCurve)] at isAnswer
    exact Bool.noConfusion isAnswer
  | true =>
    have rootIsOnCurve := isRoot.mp isAnswer
    rw [Bool.cond_true]
    by_cases rootIsAsked : root % fieldPrime % 2 = yIsOdd.toNat
    · rw [(parity_iff _ _).mpr rootIsAsked, Bool.cond_false, (parity_iff _ _).mpr rootIsAsked, Bool.cond_false]
      exact ⟨rootIsAsked, rootIsOnCurve⟩
    · have isOther : Export.differ (Export.isOdd root) yIsOdd = true := by
        rw [← Bool.not_eq_false, parity_iff]
        exact rootIsAsked
      rw [isOther, Bool.cond_true, difference_eq]
      have isBelow := differenceModulo_lt 0 root
      have oppositeIsOnCurve : IsOnCurve (.finite (x % fieldPrime) (differenceModulo 0 root % fieldPrime)) := by
        rw [Rust.isOnCurve_modulo_iff (F := F)] at rootIsOnCurve ⊢
        rw [cast_differenceModulo, ← rootIsOnCurve, Nat.cast_zero]
        ring
      by_cases oppositeIsAsked : differenceModulo 0 root % fieldPrime % 2 = yIsOdd.toNat
      · rw [(parity_iff _ _).mpr oppositeIsAsked, Bool.cond_false]
        exact ⟨oppositeIsAsked, oppositeIsOnCurve⟩
      · have isStillOther : Export.differ (Export.isOdd (differenceModulo 0 root)) yIsOdd = true := by
          rw [← Bool.not_eq_false, parity_iff]
          exact oppositeIsAsked
        rw [isStillOther, Bool.cond_true]
        intro other isAsked isOnCurve
        rcases sameX_iff rootIsOnCurve isOnCurve with isRootY | isOppositeY
        · exact rootIsAsked (isRootY ▸ isAsked)
        · refine oppositeIsAsked ?_
          have isOpposite : differenceModulo 0 root = other := by
            rw [differenceModulo, Nat.zero_add, Nat.sub_eq_of_eq_add' isOppositeY.symm, Nat.mod_eq_of_lt isOnCurve.2.1]
          rw [isOpposite, Nat.mod_eq_of_lt isOnCurve.2.1]
          exact isAsked

/-- The y that is found has this parity and is on the curve with this x; when none is found, there is none. -/
theorem yOfParity_spec (x : Nat) (yIsOdd : Bool) : match Export.yOfParity x yIsOdd with
    | some y => y % fieldPrime % 2 = yIsOdd.toNat ∧ IsOnCurve (.finite (x % fieldPrime) (y % fieldPrime))
    | none => ∀ y, y % 2 = yIsOdd.toNat → ¬IsOnCurve (.finite (x % fieldPrime) y) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have isChosen := chosenY_spec (F := F) (cast_rightSide x) (rootCandidate_eq x) yIsOdd
  rwa [← yOfParity_eq] at isChosen

/-! ## Reading a point -/

/-- The answer of the code, as a reading of the draft: the y is taken below p. -/
def readingOf : Export.PointAnswer → PointReading
  | .reservedBitsSet => .reservedBitsSet
  | .coordinateNotBelowPrime => .coordinateNotBelowPrime
  | .notOnCurve => .notOnCurve
  | .point x y => .point x (y % fieldPrime)

/-- The answer to any 66 bytes is the one that they deserve. -/
theorem pointAnswer_isReading {bytes : List Nat} (areBytes : ∀ byte ∈ bytes, byte < 256)
    (hasLength : bytes.length = pointByteCount) : IsPointReading bytes (readingOf (Export.pointAnswer bytes)) := by
  match bytes with
  | [] => exact absurd hasLength (by decide)
  | first :: lower =>
    have hasLower : lower.length = 65 := Nat.succ.inj hasLength
    have firstFits : first < 256 := areBytes first List.mem_cons_self
    obtain ⟨isReserved, isKept, isParity⟩ := pointFirstByte_bits firstFits
    have isCoordinate : Export.pointCoordinate (first :: lower) = pointCoordinate (first :: lower) := by
      rw [Export.pointCoordinate, numberOf_eq, pointCoordinate, List.headD_cons, List.tail_cons, isKept,
        List.drop_succ_cons, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hasLower)]
      rfl
    have isReservedBits :
        Export.hasReservedBits (first :: lower) = true ↔ pointReservedBits (first :: lower) ≠ 0 := by
      rw [Export.hasReservedBits, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, pointReservedBits,
        List.headD_cons, isReserved, Export.firstByte]
      omega
    have isParityBit : (Export.pointParity (first :: lower)).toNat = pointParity (first :: lower) := by
      have isKnown : Export.pointParity (first :: lower) = true ↔ first / 128 = 1 := by
        rw [Export.pointParity, Nat.beq_eq, Export.firstByte]
      rw [pointParity, List.headD_cons, isParity]
      generalize Export.pointParity (first :: lower) = isSet at isKnown ⊢
      cases isSet <;> simp at isKnown ⊢ <;> omega
    unfold Export.pointAnswer
    rw [cond_eq_ite, cond_eq_ite, isCoordinate]
    split
    case isTrue holds => exact ⟨hasLength, isReservedBits.mp holds⟩
    case isFalse fails =>
    have noReservedBit : pointReservedBits (first :: lower) = 0 := Decidable.not_not.mp (mt isReservedBits.mpr fails)
    split
    case isTrue holds => exact ⟨hasLength, noReservedBit, Nat.ble_eq.mp holds⟩
    case isFalse isNotAbove =>
    have isBelow : pointCoordinate (first :: lower) < fieldPrime := Nat.lt_of_not_le (mt Nat.ble_eq.mpr isNotAbove)
    have isRoot := yOfParity_spec (pointCoordinate (first :: lower)) (Export.pointParity (first :: lower))
    rw [isParityBit, Nat.mod_eq_of_lt isBelow] at isRoot
    match isFound : Export.yOfParity (pointCoordinate (first :: lower)) (Export.pointParity (first :: lower)) with
    | none =>
      rw [isFound] at isRoot
      exact ⟨hasLength, noReservedBit, isBelow, isRoot⟩
    | some y =>
      rw [isFound] at isRoot
      exact ⟨isRoot.2,
        (eq_pointEncoding_iff areBytes isBelow).mpr ⟨hasLength, noReservedBit, rfl, isRoot.1.symm⟩⟩

/-! ## The two halves of a signature -/

/-- What the arithmetic keeps of the first byte of a signature is what its masks keep. -/
theorem signatureFirstByte_arithmetic {first : Nat} (isByte : first < 256) :
    128 * (first / 128) + first % 2 = first &&& 0x81 ∧ first / 2 % 2 = first >>> 1 &&& 1 := by
  have areSame : ∀ byte : Fin 256, 128 * (byte.val / 128) + byte.val % 2 = byte.val &&& 0x81 ∧
      byte.val / 2 % 2 = byte.val >>> 1 &&& 1 := by decide +kernel
  exact areSame ⟨first, isByte⟩

theorem noncePointBytes_eq {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) :
    Export.noncePointBytes wire = noncePointBytes wire := by
  match wire with
  | [] => rfl
  | first :: lower =>
    rw [Export.noncePointBytes, noncePointBytes, List.headD_cons, Export.firstByte,
      (signatureFirstByte_arithmetic (areBytes first List.mem_cons_self)).1]

theorem responseBytes_eq {wire : List Nat} (areBytes : ∀ byte ∈ wire, byte < 256) :
    Export.responseBytes wire = responseBytes wire := by
  match wire with
  | [] => rfl
  | first :: lower =>
    rw [Export.responseBytes, responseBytes, List.headD_cons, Export.firstByte,
      (signatureFirstByte_arithmetic (areBytes first List.mem_cons_self)).2]

/-- Joining the bytes of a point and those of a scalar gives the bytes of the signature. -/
theorem joinedBytes_eq {x scalar : Nat} (y : Nat) (xIsBelow : x < fieldPrime) (scalarIsBelow : scalar < groupOrder) :
    Export.joinedBytes (pointEncoding x y) (scalarEncoding scalar) = signatureEncoding x y scalar := by
  obtain ⟨pointFirst, pointLower, isPoint, hasPointLower, isByte, noReservedBit⟩ := pointEncoding_eq_cons y xIsBelow
  obtain ⟨scalarFirst, scalarLower, isScalar, hasScalarLower, isBit⟩ := scalarEncoding_eq_cons scalarIsBelow
  have areJoined : ∀ byte : Fin 256, ∀ bit : Fin 2, byte.val &&& 0x7e = 0 →
      byte.val + 2 * bit.val = byte.val ||| bit.val <<< 1 := by decide +kernel
  rw [signatureEncoding, isPoint, isScalar, joinedEncoding, Export.joinedBytes, Export.firstByte, Export.firstByte,
    List.headD_cons, List.headD_cons, List.tail_cons, List.tail_cons, List.drop_succ_cons, List.drop_succ_cons,
    List.drop_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hasPointLower),
    List.take_of_length_le (Nat.le_of_eq hasScalarLower),
    areJoined ⟨pointFirst, isByte⟩ ⟨scalarFirst, isBit⟩ noReservedBit]

end P521Schnorr.Exported
