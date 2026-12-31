/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Draft
public import P521Schnorr.Encoding

/-!
# The signatures that draft 6 of libp521 accepts

Draft 6 of the packed Schnorr signatures on secp521r1: `Roasbeef/libp521`, commit
`88cba2909059b9b554085a8a4d6020663c1f728e`, `docs/wiki/specs/packed.md`, section "Schnorr and batch verification":
"Verify parses canonical points and a scalar and checks `s G = R + e P`", where

    e = int_be(D(32, "schnorr/challenge", C(R), C(P), m))

It imports nothing but the hash, the points and their bytes, so that another prover can read these statements without
a library.
-/

@[expose] public section

namespace P521Schnorr

/-- The number e of the challenge, from the encodings `C(R)` and `C(P)` and the message. -/
def challengeNumber (noncePoint publicKey message : List Nat) : Nat :=
  bigEndianValue (challengeBytes noncePoint publicKey message)

/-- `s G = R + e P`. -/
def EquationHolds (key nonce : CurvePoint) (response challenge : Nat) : Prop :=
  pointMultiple response basePoint = pointSum nonce (pointMultiple challenge key)

/-- The draft accepts these bytes as the signature of this message by this key: the key encodes a point P, the signature
encodes a point R and a number s below n, and the equation holds. -/
def IsAccepted (publicKey message signature : List Nat) : Prop :=
  ∃ keyX keyY x y response, IsPointReading publicKey (.point keyX keyY) ∧
    IsSignatureReading signature (.signature x y response) ∧
    EquationHolds (.finite keyX keyY) (.finite x y) response
      (challengeNumber (pointEncoding x y) publicKey message)

end P521Schnorr
