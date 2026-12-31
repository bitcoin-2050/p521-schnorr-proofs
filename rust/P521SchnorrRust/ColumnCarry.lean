/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import P521SchnorrRust.CarryPass

/-!
# The carry of the columns of a product

Nine columns, each below 2^123, become nine tight limbs of the same number modulo p. The carry goes up from
the lowest column to the top one; what the top one has above bit 57 goes back to the two lowest limbs.
This file speaks of whole numbers only; the code comes in `FieldMul.lean`.
-/

@[expose] public section

namespace P521Schnorr

set_option exponentiation.threshold 600

/-- What the columns below `place` carry into it. -/
def columnCarry (columns : List Nat) : Nat → Nat
  | 0 => 0
  | place + 1 => (columns[place]! + columnCarry columns place) / 2 ^ limbBits

/-- The low bits that a column keeps, once it has received its carry. -/
def columnRest (columns : List Nat) (place : Nat) : Nat :=
  (columns[place]! + columnCarry columns place) % 2 ^ limbBits

/-- The top column with its carry: its bits from 57 on weigh 2^521 and more. -/
def topColumn (columns : List Nat) : Nat := columns[8]! + columnCarry columns 8

/-- What goes back to the lowest limb, with this limb. -/
def wrappedColumn (columns : List Nat) : Nat :=
  topColumn columns / 2 ^ topLimbBits + columnRest columns 0

/-- The nine limbs that the carry of the columns writes. -/
def reducedColumns (columns : List Nat) : List Nat :=
  [ wrappedColumn columns % 2 ^ limbBits,
    columnRest columns 1 + wrappedColumn columns / 2 ^ limbBits,
    columnRest columns 2, columnRest columns 3, columnRest columns 4, columnRest columns 5,
    columnRest columns 6, columnRest columns 7, topColumn columns % 2 ^ topLimbBits ]

/-- 2^521 is p + 1, written with the weights of the limbs. -/
theorem weight_of_bit_521 :
    2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits * (2 ^ limbBits *
      (2 ^ limbBits * (2 ^ limbBits * 2 ^ topLimbBits))))))) = fieldPrime + 1 := by
  decide

/-- A column with its carry is the carry of the next one and what it keeps. -/
theorem column_split (columns : List Nat) (place : Nat) :
    columns[place]! + columnCarry columns place
      = 2 ^ limbBits * columnCarry columns (place + 1) + columnRest columns place := by
  rw [columnCarry, columnRest, Nat.div_add_mod]

/-- The carry of the columns takes away a multiple of p, and nothing else. -/
theorem limbsValue_reducedColumns {columns : List Nat} (hasNine : columns.length = limbCount) :
    limbsValue (reducedColumns columns) + topColumn columns / 2 ^ topLimbBits * fieldPrime
      = limbsValue columns := by
  have split0 := column_split columns 0
  have split1 := column_split columns 1
  have split2 := column_split columns 2
  have split3 := column_split columns 3
  have split4 := column_split columns 4
  have split5 := column_split columns 5
  have split6 := column_split columns 6
  have split7 := column_split columns 7
  have splitTop : columns[8]! + columnCarry columns 8
      = 2 ^ topLimbBits * (topColumn columns / 2 ^ topLimbBits) + topColumn columns % 2 ^ topLimbBits :=
    (Nat.div_add_mod _ _).symm
  have splitWrapped : topColumn columns / 2 ^ topLimbBits + columnRest columns 0
      = 2 ^ limbBits * (wrappedColumn columns / 2 ^ limbBits) + wrappedColumn columns % 2 ^ limbBits :=
    (Nat.div_add_mod _ _).symm
  have noCarryBelow : columnCarry columns 0 = 0 := rfl
  have topWeight := weight_of_bit_521
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, isNine⟩ := exists_nine_of_length hasNine
  have value : limbsValue columns = limbsValue [columns[0]!, columns[1]!, columns[2]!, columns[3]!,
      columns[4]!, columns[5]!, columns[6]!, columns[7]!, columns[8]!] := by
    simp [isNine]
  rw [value]
  simp only [reducedColumns, limbsValue]
  rw [noCarryBelow] at split0
  generalize 2 ^ limbBits = radix at *
  generalize 2 ^ topLimbBits = topRadix at *
  generalize fieldPrime = prime at *
  linear_combination split0.symm + radix * (split1.symm + radix * (split2.symm + radix * (split3.symm
    + radix * (split4.symm + radix * (split5.symm + radix * (split6.symm + radix * (split7.symm
    + radix * splitTop.symm))))))) + topColumn columns / topRadix * topWeight.symm + splitWrapped.symm

/-- The number is the same modulo p. -/
theorem reducedColumns_congruent {columns : List Nat} (hasNine : columns.length = limbCount) :
    IsCongruent fieldPrime (limbsValue (reducedColumns columns)) (limbsValue columns) := by
  rw [IsCongruent, ← limbsValue_reducedColumns hasNine, Nat.add_mul_mod_self_right]

/-- The bound of a column of a product of tight elements. -/
def columnBound : Nat := 2 ^ 123

/-- A carry stays far below a 128-bit word. -/
theorem columnCarry_lt {columns : List Nat} (columnsFit : ∀ place : Nat, columns[place]! < columnBound)
    (place : Nat) : columnCarry columns place < 2 ^ 66 := by
  induction place with
  | zero => simp [columnCarry]
  | succ below carryFits =>
    have columnFits := columnsFit below
    simp only [columnCarry, columnBound, limbBits] at *
    omega

/-- What comes back to the lowest limb. -/
theorem wrappedColumn_lt {columns : List Nat} (columnsFit : ∀ place : Nat, columns[place]! < columnBound) :
    wrappedColumn columns < 2 ^ 67 := by
  have columnFits := columnsFit 8
  have carryFits := columnCarry_lt columnsFit 8
  have restFits : columnRest columns 0 < 2 ^ limbBits := Nat.mod_lt _ (by decide)
  simp only [wrappedColumn, topColumn, columnBound, topLimbBits, limbBits] at *
  omega

/-- 58 bits are tight at every place. -/
theorem le_tightBound (place : Nat) : 2 ^ limbBits ≤ tightBound place := by
  unfold tightBound
  split <;> decide

/-- The limbs are tight. -/
theorem reducedColumns_tight {columns : List Nat}
    (columnsFit : ∀ place : Nat, columns[place]! < columnBound) : IsTight (reducedColumns columns) := by
  have wrappedFits := wrappedColumn_lt columnsFit
  have restFits (place : Nat) : columnRest columns place < 2 ^ limbBits := Nat.mod_lt _ (by decide)
  refine ⟨rfl, fun place isPlace => ?_⟩
  have secondFits : columnRest columns 1 + wrappedColumn columns / 2 ^ limbBits < 2 ^ 59 := by
    have secondRestFits := restFits 1
    simp only [limbBits] at *
    omega
  match place, isPlace with
  | 0, _ => exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (le_tightBound 0)
  | 1, _ => exact secondFits
  | 2, _ => exact Nat.lt_of_lt_of_le (restFits 2) (le_tightBound 2)
  | 3, _ => exact Nat.lt_of_lt_of_le (restFits 3) (le_tightBound 3)
  | 4, _ => exact Nat.lt_of_lt_of_le (restFits 4) (le_tightBound 4)
  | 5, _ => exact Nat.lt_of_lt_of_le (restFits 5) (le_tightBound 5)
  | 6, _ => exact Nat.lt_of_lt_of_le (restFits 6) (le_tightBound 6)
  | 7, _ => exact Nat.lt_of_lt_of_le (restFits 7) (le_tightBound 7)
  | 8, _ => exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ topLimbBits ≤ 2 ^ 58)

end P521Schnorr
