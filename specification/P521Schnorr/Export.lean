/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module

/-!
# The points and the encodings, in words that Rocq reads

The proofs of the C are in Rocq, and Rocq reads this file as Lean exports it. The kernel of Rocq counts in unary and
unfolds no recursion that is not on a smaller part, so nothing here is what it cannot read: no long number, no
operation on bits, a `match` that names each case, tests that are Booleans.

The formulas are those that the code computes, with numbers modulo p. That they are the additions, the curve and the
encodings of `Curve.lean` and `Encoding.lean` is proved in `rust/P521SchnorrRust/ExportedPoints.lean` and
`rust/P521SchnorrRust/ExportedEncodings.lean`.
-/

@[expose] public section

namespace P521Schnorr.Export

/-! ## Modulo p -/

/-- The prime p. -/
def prime : Nat := 2 ^ 521 - 1

/-- `left - right`, below p. -/
def difference (left right : Nat) : Nat := (left + (prime - right % prime)) % prime

def isZero (number : Nat) : Bool := Nat.beq (number % prime) 0
def isOdd (number : Nat) : Bool := Nat.beq (number % prime % 2) 1
def isSame (left right : Nat) : Bool := Nat.beq (left % prime) (right % prime)

/-! ## The double, by `dbl-2001-b` -/

def doubledSlope (x z : Nat) : Nat := 3 * (difference x (z ^ 2) * (x + z ^ 2))
def doubledX (x y z : Nat) : Nat := difference (doubledSlope x z ^ 2) (8 * (x * y ^ 2))
def doubledY (x y z : Nat) : Nat :=
  difference (doubledSlope x z * difference (4 * (x * y ^ 2)) (doubledX x y z)) (8 * (y ^ 2) ^ 2)
def doubledZ (y z : Nat) : Nat := difference (difference ((y + z) ^ 2) (y ^ 2)) (z ^ 2)

def doubled (x y z : Nat) : Nat × Nat × Nat := (doubledX x y z, doubledY x y z, doubledZ y z)

/-! ## The sums, by `add-2007-bl` and `madd-2007-bl` -/

/-- The numerators of a point, brought to the denominator that it shares with another one. -/
def commonX (x otherZ : Nat) : Nat := x * otherZ ^ 2
def commonY (y otherZ : Nat) : Nat := y * (otherZ * otherZ ^ 2)

def finishedX (firstX xGap twiceYGap fourGapSquared : Nat) : Nat :=
  difference (difference (twiceYGap ^ 2) (xGap * fourGapSquared)) (2 * (firstX * fourGapSquared))
def finishedY (firstX firstY xGap twiceYGap fourGapSquared : Nat) : Nat :=
  difference (twiceYGap * difference (firstX * fourGapSquared) (finishedX firstX xGap twiceYGap fourGapSquared))
    (2 * (firstY * (xGap * fourGapSquared)))

def finished (firstX firstY xGap twiceYGap fourGapSquared sumZ : Nat) : Nat × Nat × Nat :=
  (finishedX firstX xGap twiceYGap fourGapSquared, finishedY firstX firstY xGap twiceYGap fourGapSquared, sumZ)

def sumXGap (x1 z1 x2 z2 : Nat) : Nat := difference (commonX x2 z1) (commonX x1 z2)
def sumTwiceYGap (y1 z1 y2 z2 : Nat) : Nat := 2 * difference (commonY y2 z1) (commonY y1 z2)
def sumZ (z1 z2 xGap : Nat) : Nat := difference (difference ((z1 + z2) ^ 2) (z1 ^ 2)) (z2 ^ 2) * xGap

def uncheckedSum (x1 y1 z1 x2 y2 z2 : Nat) : Nat × Nat × Nat :=
  finished (commonX x1 z2) (commonY y1 z2) (sumXGap x1 z1 x2 z2) (sumTwiceYGap y1 z1 y2 z2)
    ((2 * sumXGap x1 z1 x2 z2) ^ 2) (sumZ z1 z2 (sumXGap x1 z1 x2 z2))

def affineXGap (x1 z1 x2 : Nat) : Nat := difference (commonX x2 z1) x1
def affineTwiceYGap (y1 z1 y2 : Nat) : Nat := 2 * difference (commonY y2 z1) y1
def affineSumZ (z1 xGap : Nat) : Nat := difference (difference ((z1 + xGap) ^ 2) (z1 ^ 2)) (xGap ^ 2)

def uncheckedSumWithAffine (x1 y1 z1 x2 y2 : Nat) : Nat × Nat × Nat :=
  finished x1 y1 (affineXGap x1 z1 x2) (affineTwiceYGap y1 z1 y2) (4 * affineXGap x1 z1 x2 ^ 2)
    (affineSumZ z1 (affineXGap x1 z1 x2))

/-- The sum of any two points. -/
def checkedSum (x1 y1 z1 x2 y2 z2 : Nat) : Nat × Nat × Nat :=
  bif isZero z1 then (x2, y2, z2)
  else bif isZero z2 then (x1, y1, z1)
  else bif isSame (commonX x1 z2) (commonX x2 z1) then
    bif isSame (commonY y1 z2) (commonY y2 z1) then doubled x1 y1 z1 else (1, 1, 0)
  else uncheckedSum x1 y1 z1 x2 y2 z2

/-- The opposite, whose z does not change. -/
def oppositeY (y : Nat) : Nat := difference 0 y

/-! ## Questions on points -/

def isAffinePoint (x y z affineX affineY : Nat) : Bool :=
  !isZero z && isSame x (commonX affineX z) && isSame y (commonY affineY z)

def isSamePoint (x1 y1 z1 x2 y2 z2 : Nat) : Bool :=
  !isZero z1 && !isZero z2 && isSame (commonX x1 z2) (commonX x2 z1) && isSame (commonY y1 z2) (commonY y2 z1)

/-! ## The curve -/

/-- The number of some bytes, the first one weighing the most. -/
def numberOf (bytes : List Nat) : Nat := bytes.foldl (fun value byte => 256 * value + byte) 0

def curveB : Nat := numberOf [
  0x00, 0x51, 0x95, 0x3e, 0xb9, 0x61, 0x8e, 0x1c, 0x9a, 0x1f, 0x92, 0x9a, 0x21, 0xa0, 0xb6, 0x85, 0x40, 0xee,
  0xa2, 0xda, 0x72, 0x5b, 0x99, 0xb3, 0x15, 0xf3, 0xb8, 0xb4, 0x89, 0x91, 0x8e, 0xf1, 0x09, 0xe1, 0x56, 0x19,
  0x39, 0x51, 0xec, 0x7e, 0x93, 0x7b, 0x16, 0x52, 0xc0, 0xbd, 0x3b, 0xb1, 0xbf, 0x07, 0x35, 0x73, 0xdf, 0x88,
  0x3d, 0x2c, 0x34, 0xf1, 0xef, 0x45, 0x1f, 0xd4, 0x6b, 0x50, 0x3f, 0x00]

def generatorX : Nat := numberOf [
  0x00, 0xc6, 0x85, 0x8e, 0x06, 0xb7, 0x04, 0x04, 0xe9, 0xcd, 0x9e, 0x3e, 0xcb, 0x66, 0x23, 0x95, 0xb4, 0x42,
  0x9c, 0x64, 0x81, 0x39, 0x05, 0x3f, 0xb5, 0x21, 0xf8, 0x28, 0xaf, 0x60, 0x6b, 0x4d, 0x3d, 0xba, 0xa1, 0x4b,
  0x5e, 0x77, 0xef, 0xe7, 0x59, 0x28, 0xfe, 0x1d, 0xc1, 0x27, 0xa2, 0xff, 0xa8, 0xde, 0x33, 0x48, 0xb3, 0xc1,
  0x85, 0x6a, 0x42, 0x9b, 0xf9, 0x7e, 0x7e, 0x31, 0xc2, 0xe5, 0xbd, 0x66]

def generatorY : Nat := numberOf [
  0x01, 0x18, 0x39, 0x29, 0x6a, 0x78, 0x9a, 0x3b, 0xc0, 0x04, 0x5c, 0x8a, 0x5f, 0xb4, 0x2c, 0x7d, 0x1b, 0xd9,
  0x98, 0xf5, 0x44, 0x49, 0x57, 0x9b, 0x44, 0x68, 0x17, 0xaf, 0xbd, 0x17, 0x27, 0x3e, 0x66, 0x2c, 0x97, 0xee,
  0x72, 0x99, 0x5e, 0xf4, 0x26, 0x40, 0xc5, 0x50, 0xb9, 0x01, 0x3f, 0xad, 0x07, 0x61, 0x35, 0x3c, 0x70, 0x86,
  0xa2, 0x72, 0xc2, 0x40, 0x88, 0xbe, 0x94, 0x76, 0x9f, 0xd1, 0x66, 0x50]

/-- `x^3 - 3x + b`. -/
def rightSide (x : Nat) : Nat := difference (x ^ 2 * x) (3 * x) + curveB

def isOnCurve (x y : Nat) : Bool := isSame (y ^ 2) (rightSide x)

/-- The root of the right side that the power `(p + 1) / 4` gives, when there is one. -/
def rootCandidate (x : Nat) : Nat := rightSide x ^ ((prime + 1) / 4)

/-- Whether two answers are not the same. -/
def differ (left right : Bool) : Bool := bif left then !right else right

/-- The root, or its opposite when the parity asked for is not its own. -/
def yCandidate (x : Nat) (yIsOdd : Bool) : Nat :=
  bif differ (isOdd (rootCandidate x)) yIsOdd then difference 0 (rootCandidate x) else rootCandidate x

/-- The y of this parity for this x. -/
def yOfParity (x : Nat) (yIsOdd : Bool) : Option Nat :=
  bif isSame (rootCandidate x ^ 2) (rightSide x) then
    bif differ (isOdd (yCandidate x yIsOdd)) yIsOdd then none else some (yCandidate x yIsOdd)
  else none

/-! ## The bytes -/

/-- The bytes of a number, the first one weighing the most. -/
def bigEndianBytes (count value : Nat) : List Nat :=
  match count with
  | 0 => []
  | lower + 1 => value / 256 ^ lower % 256 :: bigEndianBytes lower value

def firstByte (bytes : List Nat) : Nat :=
  match bytes with
  | [] => 0
  | first :: _others => first

/-- `C(P)` for the point of these coordinates. -/
def pointEncoding (x y : Nat) : List Nat := bigEndianBytes 66 (x % prime + 2 ^ 527 * (y % prime % 2))

/-- Whether one of the bits 6 to 1 of the first byte is set. -/
def hasReservedBits (bytes : List Nat) : Bool := !Nat.beq (firstByte bytes % 128 / 2) 0

/-- The number of the bytes once the parity bit is cleared, and that bit. -/
def pointCoordinate (bytes : List Nat) : Nat := numberOf (firstByte bytes % 128 :: (bytes.drop 1).take 65)
def pointParity (bytes : List Nat) : Bool := Nat.beq (firstByte bytes / 128) 1

/-- What a reader answers to 66 bytes. -/
inductive PointAnswer where
  | reservedBitsSet
  | coordinateNotBelowPrime
  | notOnCurve
  | point (x y : Nat)

def answerOfRoot (x : Nat) (root : Option Nat) : PointAnswer :=
  match root with
  | none => .notOnCurve
  | some y => .point x y

def pointAnswer (bytes : List Nat) : PointAnswer :=
  bif hasReservedBits bytes then .reservedBitsSet
  else bif Nat.ble prime (pointCoordinate bytes) then .coordinateNotBelowPrime
  else answerOfRoot (pointCoordinate bytes) (yOfParity (pointCoordinate bytes) (pointParity bytes))

/-- The bytes of `C(R)` and of `S(s)` in a signature whose reserved bits are zero, and the signature of both. -/
def noncePointBytes (wire : List Nat) : List Nat :=
  (128 * (firstByte wire / 128) + firstByte wire % 2) :: (wire.drop 1).take 65
def responseBytes (wire : List Nat) : List Nat := firstByte wire / 2 % 2 :: (wire.drop 66).take 65
def joinedBytes (noncePoint response : List Nat) : List Nat :=
  (firstByte noncePoint + 2 * firstByte response) :: ((noncePoint.drop 1).take 65 ++ (response.drop 1).take 65)

end P521Schnorr.Export
