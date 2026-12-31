/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.ExportHash
public import P521Schnorr.ExportProduct

/-!
# The verification of a signature, in words that Rocq reads

`accepts` answers yes to the signatures that draft 6 accepts, for any bytes of any length and every table that passes
the test `areTables`: that is proved in `rust/P521SchnorrRust/ExportedVerification.lean`. The rules of `Export.lean` on
how to write hold here too.
-/

@[expose] public section

namespace P521Schnorr.Export

/-- The order n of the base point. -/
def order : Nat := numberOf [
  0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfa, 0x51, 0x86,
  0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09, 0xa5, 0xd0, 0x3b, 0xb5, 0xc9, 0xb8,
  0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38, 0x64, 0x09]

/-- Whether one of the bits 6 to 2 of the first byte of a signature is set. -/
def hasReservedSignatureBits (wire : List Nat) : Bool := !Nat.beq (firstByte wire / 4 % 32) 0

/-- The point that a reader finds, when it finds one. -/
def pointRead : PointAnswer → Option Affine
  | .reservedBitsSet => none
  | .coordinateNotBelowPrime => none
  | .notOnCurve => none
  | .point x y => some (x, y)

/-- Whether both points were read, the key is on the curve, and `s G - e P` is R. The challenge is made from the bytes of
`C(R)` in the signature, and from the encoding of the key. -/
def isEquationTrue (tables : Tables) (message noncePoint response : List Nat) : Option Affine → Option Affine → Bool
  | none, none => false
  | none, some _ => false
  | some _, none => false
  | some (keyX, keyY), some nonce =>
    isOnCurve keyX keyY &&
      isPoint (generatorMinusPoint tables (numberOf response)
        (numberOf (challengeOf noncePoint (pointEncoding keyX keyY) message)) (keyX, keyY)) nonce

/-- Whether these bytes are a signature of this message by this key. -/
def accepts (tables : Tables) (key message signature : List Nat) : Bool :=
  Nat.beq key.length 66 && (Nat.beq signature.length 131 && (!hasReservedSignatureBits signature &&
    (!Nat.ble order (numberOf (responseBytes signature)) &&
      isEquationTrue tables message (noncePointBytes signature) (responseBytes signature)
        (pointRead (pointAnswer key)) (pointRead (pointAnswer (noncePointBytes signature))))))

end P521Schnorr.Export
