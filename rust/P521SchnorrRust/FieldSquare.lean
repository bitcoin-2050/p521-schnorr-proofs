/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.FieldMul

/-!
# The square of the field in Rust

`FieldElement::square` and `square_repeatedly` of src/field.rs, as Aeneas translated them. The square adds
45 products where the product adds 81: its columns are those of the product of an element by itself.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## Steps of the columns -/

/-- A left shift by two bits multiplies by four a word that has room for it. -/
theorem fourTimes_then {β : Type} {word : U64} {rest : U64 → Result β} {post : β → Prop}
    (hasRoom : word.val < 2 ^ 59)
    (restHolds : ∀ four : U64, four.val = 4 * word.val → rest four ⦃ post ⦄) :
    (do let four ← word <<< 2#i32; rest four) ⦃ post ⦄ := by
  step as ⟨four, isShifted⟩
  apply restHolds
  rw [isShifted]
  simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  omega

/-- The product of a limb, doubled or multiplied by four at most, and a limb. -/
theorem wideProductOfMultiple_spec (left right : U64) (leftFits : left.val < 2 ^ 61)
    (rightFits : right.val < 2 ^ 59) :
    limb_layout.wide_product left right
      ⦃ product => product.val = left.val * right.val ∧ product.val < 2 ^ 120 ⦄ := by
  apply wideProduct_below
  calc left.val * right.val < 2 ^ 61 * 2 ^ 59 := Nat.mul_lt_mul'' leftFits rightFits
    _ = 2 ^ 120 := by norm_num

/-- One column of a square: five products, whose left words may be multiples of limbs, and four sums. -/
theorem squareColumn_then {β : Type} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64}
    {rest : U128 → Result β} {post : β → Prop}
    (leftFits : ∀ word ∈ [a0, a1, a2, a3, a4], word.val < 2 ^ 61)
    (rightFits : ∀ word ∈ [b0, b1, b2, b3, b4], word.val < 2 ^ 59)
    (restHolds : ∀ column : U128,
      column.val = a0.val * b0.val + a1.val * b1.val + a2.val * b2.val + a3.val * b3.val + a4.val * b4.val →
      column.val < columnBound → rest column ⦃ post ⦄) :
    (do
      let product0 ← limb_layout.wide_product a0 b0
      let product1 ← limb_layout.wide_product a1 b1
      let sum1 ← product0 + product1
      let product2 ← limb_layout.wide_product a2 b2
      let sum2 ← sum1 + product2
      let product3 ← limb_layout.wide_product a3 b3
      let sum3 ← sum2 + product3
      let product4 ← limb_layout.wide_product a4 b4
      let column ← sum3 + product4
      rest column) ⦃ post ⦄ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at leftFits rightFits
  step with wideProductOfMultiple_spec as ⟨product0, isProduct0, fits0⟩
  step with wideProductOfMultiple_spec as ⟨product1, isProduct1, fits1⟩
  step as ⟨sum1, isSum1⟩
  step with wideProductOfMultiple_spec as ⟨product2, isProduct2, fits2⟩
  step as ⟨sum2, isSum2⟩
  step with wideProductOfMultiple_spec as ⟨product3, isProduct3, fits3⟩
  step as ⟨sum3, isSum3⟩
  step with wideProductOfMultiple_spec as ⟨product4, isProduct4, fits4⟩
  step as ⟨column, isColumn⟩
  apply restHolds
  · simp only [isColumn, isSum3, isSum2, isSum1, isProduct0, isProduct1, isProduct2, isProduct3, isProduct4]
  · unfold columnBound
    omega

/-- Closes the bounds of five words from the bounds that the context holds. -/
local macro "five_words_fit" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega))

/-! ## The square -/

-- 45 products in one function: more steps than Lean allows a proof by default.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- `square_inlined` never panics on a tight element, and gives its square modulo p, tight. -/
@[step]
theorem squareInlined_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.square_inlined element ⦃ result => IsFieldPower 2 (limbsOf element) (limbsOf result) ⦄ := by
  unfold field.FieldElement.square_inlined
  simp (disch := decide) only [index_usize_eq, bind_ok, UScalar.ofNatCore_val_eq]
  have limb0Fits := tightWord_fits isTight 0 (by decide)
  have limb1Fits := tightWord_fits isTight 1 (by decide)
  have limb2Fits := tightWord_fits isTight 2 (by decide)
  have limb3Fits := tightWord_fits isTight 3 (by decide)
  have limb4Fits := tightWord_fits isTight 4 (by decide)
  have limb5Fits := tightWord_fits isTight 5 (by decide)
  have limb6Fits := tightWord_fits isTight 6 (by decide)
  have limb7Fits := tightWord_fits isTight 7 (by decide)
  have limb8Fits := tightWord_fits isTight 8 (by decide)
  apply double_then limb0Fits; intro twice0 isTwice0
  apply double_then limb1Fits; intro twice1 isTwice1
  apply double_then limb2Fits; intro twice2 isTwice2
  apply double_then limb3Fits; intro twice3 isTwice3
  apply double_then limb5Fits; intro twice5 isTwice5
  apply double_then limb6Fits; intro twice6 isTwice6
  apply double_then limb7Fits; intro twice7 isTwice7
  apply double_then limb8Fits; intro twice8 isTwice8
  apply fourTimes_then limb1Fits; intro four1 isFour1
  apply fourTimes_then limb2Fits; intro four2 isFour2
  apply fourTimes_then limb3Fits; intro four3 isFour3
  apply fourTimes_then limb4Fits; intro four4 isFour4
  apply fourTimes_then limb5Fits; intro four5 isFour5
  apply fourTimes_then limb6Fits; intro four6 isFour6
  apply fourTimes_then limb7Fits; intro four7 isFour7
  obtain ⟨columns, areColumns⟩ :
    ∃ columns, columns = productColumns (numbersOf element.limbs) (numbersOf element.limbs) := ⟨_, rfl⟩
  have areNine := areColumns
  rw [numbersOf_eq_nine element.limbs, productColumns] at areNine
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column0 isColumn0 column0Fits
  have at0 : column0.val = columns[0]! := by
    simp only [areNine, isColumn0, isFour1, isFour2, isFour3, isFour4, List.getElem!_cons_zero]
    ring
  apply takeColumn_then at0 column0Fits rfl (by decide)
  intro limb0 carry1 isLimb0 isCarry1 carry1Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column1 isColumn1 column1Fits
  have at1 : column1.val = columns[1]! := by
    simp only [areNine, isColumn1, isTwice0, isFour2, isFour3, isFour4, isTwice5, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  apply takeColumn_then at1 column1Fits isCarry1 carry1Fits
  intro limb1 carry2 isLimb1 isCarry2 carry2Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column2 isColumn2 column2Fits
  have at2 : column2.val = columns[2]! := by
    simp only [areNine, isColumn2, isTwice0, isFour3, isFour4, isFour5, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  apply takeColumn_then at2 column2Fits isCarry2 carry2Fits
  intro limb2 carry3 isLimb2 isCarry3 carry3Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column3 isColumn3 column3Fits
  have at3 : column3.val = columns[3]! := by
    simp only [areNine, isColumn3, isTwice0, isTwice1, isFour4, isFour5, isTwice6, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  apply takeColumn_then at3 column3Fits isCarry3 carry3Fits
  intro limb3 carry4 isLimb3 isCarry4 carry4Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column4 isColumn4 column4Fits
  have at4 : column4.val = columns[4]! := by
    simp only [areNine, isColumn4, isTwice0, isTwice1, isFour5, isFour6, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  apply takeColumn_then at4 column4Fits isCarry4 carry4Fits
  intro limb4 carry5 isLimb4 isCarry5 carry5Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column5 isColumn5 column5Fits
  have at5 : column5.val = columns[5]! := by
    simp only [areNine, isColumn5, isTwice0, isTwice1, isTwice2, isFour6, isTwice7, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  apply takeColumn_then at5 column5Fits isCarry5 carry5Fits
  intro limb5 carry6 isLimb5 isCarry6 carry6Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column6 isColumn6 column6Fits
  have at6 : column6.val = columns[6]! := by
    simp only [areNine, isColumn6, isTwice0, isTwice1, isTwice2, isFour7, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  apply takeColumn_then at6 column6Fits isCarry6 carry6Fits
  intro limb6 carry7 isLimb6 isCarry7 carry7Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column7 isColumn7 column7Fits
  have at7 : column7.val = columns[7]! := by
    simp only [areNine, isColumn7, isTwice0, isTwice1, isTwice2, isTwice3, isTwice8, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  apply takeColumn_then at7 column7Fits isCarry7 carry7Fits
  intro limb7 carry8 isLimb7 isCarry8 carry8Fits
  apply squareColumn_then (by five_words_fit) (by five_words_fit); intro column8 isColumn8 column8Fits
  have at8 : column8.val = columns[8]! := by
    simp only [areNine, isColumn8, isTwice0, isTwice1, isTwice2, isTwice3, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring
  -- The top column, and the end of the carry.
  unfold columnBound at column8Fits
  have topSumFits : carry8.val + column8.val ≤ U128.max := by scalar_tac
  step as ⟨top, isTopSum⟩
  have isTop : top.val = topColumn columns := by rw [isTopSum, at8, isCarry8, topColumn, Nat.add_comm]
  have areRests : ∀ place : Nat, place < 8 →
      ((Array.make 9#usize [limb0, limb1, limb2, limb3, limb4, limb5, limb6, limb7, 0#u64]).val[place]!).val
        = columnRest columns place := by
    intro place isPlace
    match place with
    | 0 => exact isLimb0
    | 1 => exact isLimb1
    | 2 => exact isLimb2
    | 3 => exact isLimb3
    | 4 => exact isLimb4
    | 5 => exact isLimb5
    | 6 => exact isLimb6
    | 7 => exact isLimb7
  step with finishCarry_spec isTop (by omega) areRests as ⟨result, isResult⟩
  have hasNine : columns.length = limbCount := by rw [areNine]; rfl
  have columnsFit := nineColumns_fit hasNine (at0 ▸ column0Fits) (at1 ▸ column1Fits) (at2 ▸ column2Fits)
    (at3 ▸ column3Fits) (at4 ▸ column4Fits) (at5 ▸ column5Fits) (at6 ▸ column6Fits) (at7 ▸ column7Fits)
    (at8 ▸ column8Fits)
  have valueIsSquare : IsCongruent fieldPrime (limbsValue columns) (limbsValue (limbsOf element) ^ 2) := by
    rw [areColumns, limbsOf, numbersOf_eq_nine element.limbs, Nat.pow_two, ← limbsValue_productColumns,
      IsCongruent, Nat.add_mul_mod_self_right]
  rw [IsFieldPower, isResult]
  exact ⟨reducedColumns_tight columnsFit, (reducedColumns_congruent hasNine).trans valueIsSquare⟩

/-- `square` is this function, called and not copied in place. -/
@[step]
theorem square_spec (element : field.FieldElement) (isTight : IsTight (limbsOf element)) :
    field.FieldElement.square element ⦃ result => IsFieldPower 2 (limbsOf element) (limbsOf result) ⦄ := by
  unfold field.FieldElement.square
  exact squareInlined_spec element isTight

end P521Schnorr.Rust
