/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Shake

/-!
# The hashes of draft 6 of libp521

Draft 6 of the packed Schnorr signatures on secp521r1: `Roasbeef/libp521`, commit
`88cba2909059b9b554085a8a4d6020663c1f728e`, `docs/wiki/specs/packed.md`, section "Domain separation".
Every hash of the draft is SHAKE256 of this input, where `F` puts the length of a byte string before it,
as a big-endian unsigned 64-bit integer:

    F("libp521/v6") || F("SHAKE256") || F(tag) || U64(L) || F(input1) || ... || F(inputN)

`D(L, tag, input1, ..., inputN)` is the first `L` bytes of the output. The challenge of a signature is
`e = int_be(D(32, "schnorr/challenge", C(R), C(P), m))`.

It imports nothing but SHAKE256, so that another prover can read these statements without a library.
-/

@[expose] public section

namespace P521Schnorr

/-- The bytes of an ASCII text: the tags of the draft are ASCII. -/
def asciiBytes (text : String) : List Nat := text.toList.map Char.toNat

/-- `U64(value)`: eight bytes, the most significant first. -/
def u64Bytes (value : Nat) : List Nat :=
  (List.range 8).reverse.map fun position => value / 2 ^ (8 * position) % 2 ^ 8

/-- `F(field)`: the length of the field in bytes, then the field. -/
def framedField (field : List Nat) : List Nat := u64Bytes field.length ++ field

/-- The profile of draft 6. -/
def profileName : List Nat := asciiBytes "libp521/v6"

/-- The name of the hash. -/
def hashName : List Nat := asciiBytes "SHAKE256"

/-- `D(outputLength, tag, fields)`. -/
def draftHash (outputLength : Nat) (tag : List Nat) (fields : List (List Nat)) : List Nat :=
  shake256 (framedField profileName ++ framedField hashName ++ framedField tag ++ u64Bytes outputLength ++
    (fields.map framedField).flatten) outputLength

/-- The tag of the challenge. -/
def challengeTag : List Nat := asciiBytes "schnorr/challenge"

/-- The bytes of the challenge: `D(32, schnorr/challenge, C(R), C(P), m)`, for the encodings `C(R)` and
`C(P)` of the nonce point and of the key, and the message `m`. -/
def challengeBytes (noncePoint publicKey message : List Nat) : List Nat :=
  draftHash 32 challengeTag [noncePoint, publicKey, message]

end P521Schnorr
