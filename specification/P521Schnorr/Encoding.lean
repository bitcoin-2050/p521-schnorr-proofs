/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Curve

/-!
# The bytes of a point and of a signature in draft 6 of libp521

Draft 6 of the packed Schnorr signatures on secp521r1: `Roasbeef/libp521`, commit
`88cba2909059b9b554085a8a4d6020663c1f728e`, `docs/wiki/specs/packed.md`, sections "Point encoding" and "Final
signature encoding":

    C(P) = BE_66(x + 2^527 (y mod 2))
    S(s) = BE_66(s)
    signature = C(R), with bit 1 of its first byte set to the first byte of S(s) || bytes 1 to 65 of S(s)

This file says what these bytes are, and what a reader answers to any bytes: the point or the signature that
they encode, or the first reason to refuse them. That each byte string has one answer and only one is proved
apart, in `rust/P521SchnorrRust/EncodingsReadings.lean`.

It imports nothing but the curve, so that another prover can read these statements without a library.
-/

@[expose] public section

namespace P521Schnorr

/-! ## Writing -/

/-- `BE_count(number)`: the bytes of a number, the first one weighing the most. -/
def bigEndianBytes (count number : Nat) : List Nat :=
  (List.range count).reverse.map fun position => number / 256 ^ position % 256

/-- The bytes of an encoded point, and of an encoded scalar. -/
def pointByteCount : Nat := 66

/-- The bytes of a signature. -/
def signatureByteCount : Nat := 131

/-- `C(P)` for the finite point of these coordinates. Infinity has no encoding. -/
def pointEncoding (x y : Nat) : List Nat := bigEndianBytes pointByteCount (x + 2 ^ 527 * (y % 2))

/-- `S(s)`. -/
def scalarEncoding (scalar : Nat) : List Nat := bigEndianBytes pointByteCount scalar

/-- The bytes of `C(R)` and of `S(s)` joined into those of a signature. -/
def joinedEncoding (pointBytes scalarBytes : List Nat) : List Nat :=
  (pointBytes.headD 0 ||| (scalarBytes.headD 0 <<< 1)) :: (pointBytes.tail ++ scalarBytes.tail)

/-- The bytes of the signature `(R, s)`, for the point R of these coordinates. -/
def signatureEncoding (x y scalar : Nat) : List Nat := joinedEncoding (pointEncoding x y) (scalarEncoding scalar)

/-! ## Reading a point -/

/-- The bits of the first byte of a point that must be zero: 6 to 1. -/
def pointReservedBits (bytes : List Nat) : Nat := bytes.headD 0 &&& 0x7e

/-- The number of the 66 bytes once the parity bit is cleared. -/
def pointCoordinate (bytes : List Nat) : Nat := bigEndianValue ((bytes.headD 0 &&& 0x7f) :: bytes.tail)

/-- The parity of y: bit 7 of the first byte. -/
def pointParity (bytes : List Nat) : Nat := bytes.headD 0 >>> 7

/-- No point of the curve has this x and this parity. -/
def HasNoPoint (x parity : Nat) : Prop := ∀ y, y % 2 = parity → ¬IsOnCurve (.finite x y)

/-- What a reader of points answers. -/
inductive PointReading where
  | wrongLength
  | reservedBitsSet
  | coordinateNotBelowPrime
  | notOnCurve
  | point (x y : Nat)

/-- The answer that these bytes deserve: the point they encode, or the first reason to refuse them. -/
def IsPointReading (bytes : List Nat) : PointReading → Prop
  | .wrongLength => bytes.length ≠ pointByteCount
  | .reservedBitsSet => bytes.length = pointByteCount ∧ pointReservedBits bytes ≠ 0
  | .coordinateNotBelowPrime => bytes.length = pointByteCount ∧ pointReservedBits bytes = 0 ∧
      fieldPrime ≤ pointCoordinate bytes
  | .notOnCurve => bytes.length = pointByteCount ∧ pointReservedBits bytes = 0 ∧
      pointCoordinate bytes < fieldPrime ∧ HasNoPoint (pointCoordinate bytes) (pointParity bytes)
  | .point x y => IsOnCurve (.finite x y) ∧ bytes = pointEncoding x y

/-! ## Reading a signature -/

/-- The bits of the first byte of a signature that must be zero: 6 to 2. -/
def signatureReservedBits (wire : List Nat) : Nat := wire.headD 0 &&& 0x7c

/-- The bytes of `C(R)` in a signature: `(h & 0x81) || wire[1:66]`, for its first byte h. -/
def noncePointBytes (wire : List Nat) : List Nat := (wire.headD 0 &&& 0x81) :: (wire.drop 1).take 65

/-- The bytes of `S(s)` in a signature: `((h >> 1) & 1) || wire[66:131]`. -/
def responseBytes (wire : List Nat) : List Nat := (wire.headD 0 >>> 1 &&& 1) :: (wire.drop 66).take 65

/-- What a reader of signatures answers. -/
inductive SignatureReading where
  | wrongLength
  | reservedBitsSet
  | coordinateNotBelowPrime
  | responseNotBelowOrder
  | notOnCurve
  | signature (x y response : Nat)

/-- The answer that these bytes deserve: the signature they encode, or the first reason to refuse them. The two
numbers are looked at before the curve. -/
def IsSignatureReading (wire : List Nat) : SignatureReading → Prop
  | .wrongLength => wire.length ≠ signatureByteCount
  | .reservedBitsSet => wire.length = signatureByteCount ∧ signatureReservedBits wire ≠ 0
  | .coordinateNotBelowPrime => wire.length = signatureByteCount ∧ signatureReservedBits wire = 0 ∧
      fieldPrime ≤ pointCoordinate (noncePointBytes wire)
  | .responseNotBelowOrder => wire.length = signatureByteCount ∧ signatureReservedBits wire = 0 ∧
      pointCoordinate (noncePointBytes wire) < fieldPrime ∧ groupOrder ≤ bigEndianValue (responseBytes wire)
  | .notOnCurve => wire.length = signatureByteCount ∧ signatureReservedBits wire = 0 ∧
      pointCoordinate (noncePointBytes wire) < fieldPrime ∧ bigEndianValue (responseBytes wire) < groupOrder ∧
      HasNoPoint (pointCoordinate (noncePointBytes wire)) (pointParity (noncePointBytes wire))
  | .signature x y response => IsOnCurve (.finite x y) ∧ response < groupOrder ∧
      wire = signatureEncoding x y response

/-! ## Checks of this file -/

/-- The bytes are written from the one that weighs the most. -/
theorem bigEndianBytes_example : bigEndianBytes 4 0x010203 = [0, 1, 2, 3] := by decide

/-- Bits 1 of the first bytes `0x81` and `0x01`: the example of the draft, `0x83`. -/
theorem joinedEncoding_example : joinedEncoding [0x81, 7] [0x01, 9] = [0x83, 7, 9] := by decide

end P521Schnorr
