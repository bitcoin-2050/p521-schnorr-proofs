/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Draft
public import P521Schnorr.Export

/-!
# SHAKE256 and the challenge, in words that Rocq reads

`Shake.lean` and `Draft.lean` once more, with numbers below 2^64 for the lanes: the operations on bits are written bit
by bit, since the kernel of Rocq cannot unfold those of Lean. The offsets of rho and the constants of iota are tables
here. That each function is the one of `Shake.lean` or of `Draft.lean`, tables included, is proved in
`rust/P521SchnorrRust/ExportedHash.lean`. The rules of `Export.lean` on how to write hold here too.
-/

@[expose] public section

namespace P521Schnorr.Export

/-! ## Lanes, as numbers below `2 ^ 64` -/

/-- Bit `place` of a number, zero the least significant. -/
def bitOf (value place : Nat) : Nat := value / 2 ^ place % 2

/-- The number of 64 bits whose bit at each place is given. -/
def laneOfBits (bit : Nat → Nat) : Nat :=
  (List.range 64).foldl (fun value step => 2 * value + bit (63 - step)) 0

def xorLanes (x y : Nat) : Nat := laneOfBits fun place => (bitOf x place + bitOf y place) % 2
def andLanes (x y : Nat) : Nat := laneOfBits fun place => bitOf x place * bitOf y place
def notLane (x : Nat) : Nat := laneOfBits fun place => 1 - bitOf x place

/-- The rotation to the left by `count` places, for `count` at most 64. -/
def rotateLane (x count : Nat) : Nat := laneOfBits fun place => bitOf x ((place + (64 - count)) % 64)

/-! ## The state, and the five steps -/

/-- The element at `place`, zero past the end. -/
def elementAt : List Nat → Nat → Nat
  | [], _ => 0
  | first :: _, 0 => first
  | _ :: others, place + 1 => elementAt others place

def laneIn (state : List Nat) (x y : Nat) : Nat := elementAt state (x % 5 + 5 * (y % 5))
def stateOf (laneOf : Nat → Nat → Nat) : List Nat := (List.range 25).map fun place => laneOf (place % 5) (place / 5)

def parityOfColumn (state : List Nat) (x : Nat) : Nat :=
  xorLanes (xorLanes (xorLanes (xorLanes (laneIn state x 0) (laneIn state x 1)) (laneIn state x 2)) (laneIn state x 3))
    (laneIn state x 4)
def correctionOfTheta (state : List Nat) (x : Nat) : Nat :=
  xorLanes (parityOfColumn state (x + 4)) (rotateLane (parityOfColumn state (x + 1)) 1)
def thetaStep (state : List Nat) : List Nat :=
  stateOf fun x y => xorLanes (laneIn state x y) (correctionOfTheta state x)

/-- The offset of lane `(x, y)` at place `x + 5 y`. -/
def rhoOffsets : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def rhoStep (state : List Nat) : List Nat := stateOf fun x y => rotateLane (laneIn state x y) (laneIn rhoOffsets x y)

def piStep (state : List Nat) : List Nat := stateOf fun x y => laneIn state (x + 3 * y) x

def chiStep (state : List Nat) : List Nat :=
  stateOf fun x y => xorLanes (laneIn state x y) (andLanes (notLane (laneIn state (x + 1) y)) (laneIn state (x + 2) y))

/-- The constant of each round, byte after byte. -/
def roundConstants : List Nat := [
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01], [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x82],
  [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x8a], [0x80, 0x00, 0x00, 0x00, 0x80, 0x00, 0x80, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x8b], [0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x01],
  [0x80, 0x00, 0x00, 0x00, 0x80, 0x00, 0x80, 0x81], [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x09],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x8a], [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x88],
  [0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x80, 0x09], [0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x0a],
  [0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x80, 0x8b], [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x8b],
  [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x89], [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x03],
  [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x02], [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x0a], [0x80, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x0a],
  [0x80, 0x00, 0x00, 0x00, 0x80, 0x00, 0x80, 0x81], [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x80],
  [0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x01], [0x80, 0x00, 0x00, 0x00, 0x80, 0x00, 0x80, 0x08]].map numberOf
def iotaStep (state : List Nat) (constant : Nat) : List Nat :=
  stateOf fun x y => bif Nat.beq x 0 && Nat.beq y 0 then xorLanes (laneIn state 0 0) constant else laneIn state x y

def roundStep (state : List Nat) (constant : Nat) : List Nat :=
  iotaStep (chiStep (piStep (rhoStep (thetaStep state)))) constant
def permuted (state : List Nat) : List Nat := roundConstants.foldl roundStep state

/-! ## The sponge -/

/-- A byte put into the state, at a place below 200. -/
def withByte (state : List Nat) (position byte : Nat) : List Nat :=
  (List.range 25).map fun place =>
    bif Nat.beq place (position / 8) then
      xorLanes (elementAt state place) (byte % 2 ^ 64 * 2 ^ (8 * (position % 8)) % 2 ^ 64)
    else elementAt state place
def withBlock (state block : List Nat) : List Nat :=
  (List.range 136).foldl (fun state position => withByte state position (elementAt block position)) state
def byteOfState (state : List Nat) (position : Nat) : Nat :=
  elementAt state (position / 8) / 2 ^ (8 * (position % 8)) % 2 ^ 8

/-- The bytes after a message, when its last block lacks `missing` bytes. -/
def paddingOf (missing : Nat) : List Nat :=
  bif Nat.beq missing 1 then [0x9f] else [0x1f] ++ List.replicate (missing - 2) 0 ++ [0x80]

def stateAfter (state padded : List Nat) : List Nat :=
  (pieces 136 padded (padded.length / 136)).foldl (fun state block => permuted (withBlock state block)) state
def bytesFrom (state : List Nat) : Nat → List Nat
  | 0 => []
  | count + 1 => (List.range 136).map (byteOfState state) ++ bytesFrom (permuted state) count

def shake (message : List Nat) (outputLength : Nat) : List Nat :=
  (bytesFrom (stateAfter (List.replicate 25 0) (message ++ paddingOf (136 - message.length % 136)))
    (outputLength / 136 + 1)).take outputLength

/-! ## The hashes of the draft -/

/-- `libp521/v6`, `SHAKE256` and `schnorr/challenge`. -/
def profileBytes : List Nat := [108, 105, 98, 112, 53, 50, 49, 47, 118, 54]
def hashBytes : List Nat := [83, 72, 65, 75, 69, 50, 53, 54]
def challengeTagBytes : List Nat := [115, 99, 104, 110, 111, 114, 114, 47, 99, 104, 97, 108, 108, 101, 110, 103, 101]

def hashOfDraft (outputLength : Nat) (tag : List Nat) (fields : List (List Nat)) : List Nat :=
  shake (framedField profileBytes ++ framedField hashBytes ++ framedField tag ++ u64Bytes outputLength ++
    (fields.map framedField).flatten) outputLength

/-- The bytes of the challenge e, from `C(R)`, `C(P)` and the message. -/
def challengeOf (noncePoint publicKey message : List Nat) : List Nat :=
  hashOfDraft 32 challengeTagBytes [noncePoint, publicKey, message]

end P521Schnorr.Export
