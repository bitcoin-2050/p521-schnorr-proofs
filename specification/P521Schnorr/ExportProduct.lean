/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Export

/-!
# The multiplication of a verification, in words that Rocq reads

`s G - e P` as the C computes it: Strauss's method (Hankerson, Menezes and Vanstone, Guide to Elliptic Curve
Cryptography, 2004, Algorithm 3.48), with signed digits, one run of doublings, and precomputed odd multiples of `G`,
`2^256 G` and `2^512 G`. The tables are not written here: `areTables` says what they must be, and it is a test that any
table can be put to.

That the result is `s G - e P` for the points of `Curve.lean`, with every table that passes the test, is proved in
`rust/P521SchnorrRust/ExportedProduct.lean`. The rules of `Export.lean` on how to write hold here too.
-/

@[expose] public section

namespace P521Schnorr.Export

/-! ## Points as three numbers, or two -/

abbrev Jacobian := Nat × Nat × Nat
abbrev Affine := Nat × Nat

def twice : Jacobian → Jacobian
  | (x, y, z) => doubled x y z
def shortSum : Jacobian → Jacobian → Jacobian
  | (x1, y1, z1), (x2, y2, z2) => uncheckedSum x1 y1 z1 x2 y2 z2
def shortSumWithAffine : Jacobian → Affine → Jacobian
  | (x1, y1, z1), (x2, y2) => uncheckedSumWithAffine x1 y1 z1 x2 y2
def wholeSum : Jacobian → Jacobian → Jacobian
  | (x1, y1, z1), (x2, y2, z2) => checkedSum x1 y1 z1 x2 y2 z2
def opposite : Jacobian → Jacobian
  | (x, y, z) => (x, oppositeY y, z)
def affineOpposite : Affine → Affine
  | (x, y) => (x, oppositeY y)
def withDenominator : Affine → Jacobian
  | (x, y) => (x, y, 1)
def isInfinity : Jacobian → Bool
  | (_, _, z) => isZero z
def isPoint : Jacobian → Affine → Bool
  | (x, y, z), (affineX, affineY) => isAffinePoint x y z affineX affineY

/-! ## Signed digits -/

/-- A digit is zero, or an odd number `2 index + 1` or its opposite: `index` is its place in a table of odd multiples. -/
inductive Digit where
  | zero
  | positive (index : Nat)
  | negative (index : Nat)

/-- The bits of a number that a digit takes, and what the digit before it left. -/
def windowAt (window number place carry : Nat) : Nat := number / 2 ^ place % 2 ^ window + carry

/-- The digits of a number from `place` up, the lowest first. `skipped` counts the places that the last digit covers and
that are still to come. -/
def digitsFrom (window number : Nat) : Nat → Nat → Nat → Nat → List Digit
  | 0, _, _, _ => []
  | count + 1, place, skipped + 1, carry => .zero :: digitsFrom window number count (place + 1) skipped carry
  | count + 1, place, 0, carry =>
    bif Nat.beq (number / 2 ^ place % 2) carry then .zero :: digitsFrom window number count (place + 1) 0 carry
    else bif Nat.ble (2 ^ (window - 1)) (windowAt window number place carry) then
      .negative ((2 ^ window - windowAt window number place carry) / 2) ::
        digitsFrom window number count (place + 1) (window - 1) 1
    else .positive (windowAt window number place carry / 2) :: digitsFrom window number count (place + 1) (window - 1) 0

/-- The digits of a number of 256 bits: one more than its bits. -/
def digitsOf (window number : Nat) : List Digit := digitsFrom window number 257 0 0 0

def digitAt : List Digit → Nat → Digit
  | [], _ => .zero
  | digit :: _, 0 => digit
  | _ :: others, place + 1 => digitAt others place

/-! ## Tables of odd multiples -/

def entryAt : List Affine → Nat → Affine
  | [], _ => (0, 0)
  | entry :: _, 0 => entry
  | _ :: others, index + 1 => entryAt others index

def multipleAt : List Jacobian → Nat → Jacobian
  | [], _ => (0, 0, 0)
  | entry :: _, 0 => entry
  | _ :: others, index + 1 => multipleAt others index

/-- `count` points, each one the point before it and `step`. -/
def multiplesFrom : Nat → Jacobian → Jacobian → List Jacobian
  | 0, _, _ => []
  | count + 1, multiple, step => multiple :: multiplesFrom count (shortSum multiple step) step

/-- `P, 3P, 5P, ..., 15P`. -/
def oddMultiples (point : Affine) : List Jacobian :=
  multiplesFrom 8 (withDenominator point) (twice (withDenominator point))

/-- The precomputed tables, for the chunks of 256, 256 and 9 bits of s. -/
structure Tables where
  lowest : List Affine
  middle : List Affine
  top : List Affine

/-- Each point is the one before it and `step`. -/
def areSpaced (step : Jacobian) : Affine → List Affine → Bool
  | _, [] => true
  | before, next :: others => isPoint (shortSum (withDenominator before) step) next && areSpaced step next others

/-- `count` points, the odd multiples of the first one. -/
def areOddMultiples (count : Nat) : List Affine → Bool
  | [] => false
  | first :: others =>
    Nat.beq (others.length + 1) count && areSpaced (twice (withDenominator first)) first others

def doubledTimes : Nat → Jacobian → Jacobian
  | 0, point => point
  | count + 1, point => twice (doubledTimes count point)

/-- The base of a table is `2^256` times the base of the one before. -/
def isNextBase (table next : List Affine) : Bool :=
  isPoint (doubledTimes 256 (withDenominator (entryAt table 0))) (entryAt next 0)

/-- What the tables must be: the odd multiples of `G`, `2^256 G` and `2^512 G`. -/
def areTables : Tables → Bool
  | ⟨lowest, middle, top⟩ =>
    isPoint (withDenominator (generatorX, generatorY)) (entryAt lowest 0) && isNextBase lowest middle &&
      isNextBase middle top && areOddMultiples 256 lowest && areOddMultiples 256 middle && areOddMultiples 8 top

/-! ## The sum in progress -/

/-- The sum and one more term: with the formulas that have every case, or with the short ones. There is no sum before
the first term, so that the short formulas never meet infinity by themselves. -/
def sumWith (hasEveryCase : Bool) : Option Jacobian → Jacobian → Option Jacobian
  | none, term => some term
  | some sum, term => some (bif hasEveryCase then wholeSum sum term else shortSum sum term)
def sumWithAffine (hasEveryCase : Bool) : Option Jacobian → Affine → Option Jacobian
  | none, term => some (withDenominator term)
  | some sum, term => some (bif hasEveryCase then wholeSum sum (withDenominator term) else shortSumWithAffine sum term)

def twiceSum : Option Jacobian → Option Jacobian
  | none => none
  | some sum => some (twice sum)

/-- The term that a digit asks for, from the odd multiples of its point. -/
def sumWithMultiple (hasEveryCase : Bool) (multiples : List Jacobian) (sum : Option Jacobian) : Digit → Option Jacobian
  | .zero => sum
  | .positive index => sumWith hasEveryCase sum (multipleAt multiples index)
  | .negative index => sumWith hasEveryCase sum (opposite (multipleAt multiples index))
def sumWithEntry (hasEveryCase : Bool) (table : List Affine) (sum : Option Jacobian) : Digit → Option Jacobian
  | .zero => sum
  | .positive index => sumWithAffine hasEveryCase sum (entryAt table index)
  | .negative index => sumWithAffine hasEveryCase sum (affineOpposite (entryAt table index))

/-! ## The run of doublings -/

/-- What a run reads: the odd multiples of `-P`, the digits of e, the tables, and the digits of the three chunks of s. -/
structure Plan where
  multiples : List Jacobian
  digits : List Digit
  tables : Tables
  lowestDigits : List Digit
  middleDigits : List Digit
  topDigits : List Digit

/-- One place: the sum is doubled, then each number adds the term of its digit. -/
def sumAtPlace (hasEveryCase : Bool) (place : Nat) (sum : Option Jacobian) : Plan → Option Jacobian
  | ⟨multiples, digits, ⟨lowest, middle, top⟩, lowestDigits, middleDigits, topDigits⟩ =>
    sumWithEntry hasEveryCase top
      (sumWithEntry hasEveryCase middle
        (sumWithEntry hasEveryCase lowest
          (sumWithMultiple hasEveryCase multiples (twiceSum sum) (digitAt digits place)) (digitAt lowestDigits place))
        (digitAt middleDigits place))
      (digitAt topDigits place)

/-- The sum once the `steps` highest of the 257 places are done. -/
def sumAfter (hasEveryCase : Bool) (plan : Plan) : Nat → Option Jacobian
  | 0 => none
  | steps + 1 => sumAtPlace hasEveryCase (257 - (steps + 1)) (sumAfter hasEveryCase plan steps) plan

def pointOfSum : Option Jacobian → Jacobian
  | none => (1, 1, 0)
  | some sum => sum

def run (hasEveryCase : Bool) (plan : Plan) : Jacobian := pointOfSum (sumAfter hasEveryCase plan 257)

/-! ## `s G - e P` -/

/-- 256 bits of a number, from a multiple of 256 up. -/
def chunkOf (number chunk : Nat) : Nat := number / 2 ^ (256 * chunk) % 2 ^ 256

def planOf (tables : Tables) (generatorScalar pointScalar : Nat) (point : Affine) : Plan where
  multiples := oddMultiples (affineOpposite point)
  digits := digitsOf 5 pointScalar
  tables := tables
  lowestDigits := digitsOf 10 (chunkOf generatorScalar 0)
  middleDigits := digitsOf 10 (chunkOf generatorScalar 1)
  topDigits := digitsOf 5 (chunkOf generatorScalar 2)

/-- A result with z = 0 is infinity, or a sum that the short formulas cannot do: the run is made again with the
formulas that have every case. -/
def resultOf (plan : Plan) : Jacobian := bif isInfinity (run false plan) then run true plan else run false plan

/-- `s G - e P`, as three numbers. -/
def generatorMinusPoint (tables : Tables) (generatorScalar pointScalar : Nat) (point : Affine) : Jacobian :=
  resultOf (planOf tables generatorScalar pointScalar point)

end P521Schnorr.Export
