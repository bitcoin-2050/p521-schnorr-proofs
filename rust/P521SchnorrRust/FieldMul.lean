/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.ColumnCarry
public import P521SchnorrRust.ProductColumns
public import P521SchnorrRust.FieldAdd

/-!
# The product of the field in Rust

`FieldElement::mul` of src/field.rs, as Aeneas translated it, against the statement `IsFieldProduct`: 81
products on 128 bits in nine columns, then one carry. A result `ok` also says that the function does not
panic: no sum goes past 128 bits.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## Steps of the columns -/

/-- A read inside the array is the word at this place. -/
theorem index_usize_eq (words : Array U64 9#usize) (place : Usize) (isPlace : place.val < 9) :
    words.index_usize place = ok (words.val[place.val]!) := by
  have hasNine : words.val.length = 9 := by scalar_tac
  simp [Array.index_usize, hasNine, isPlace]

/-- A left shift by one bit doubles a word that has room for it. -/
theorem double_then {β : Type} {word : U64} {rest : U64 → Result β} {post : β → Prop}
    (hasRoom : word.val < 2 ^ 59)
    (restHolds : ∀ twice : U64, twice.val = 2 * word.val → rest twice ⦃ post ⦄) :
    (do let twice ← word <<< 1#i32; rest twice) ⦃ post ⦄ := by
  step as ⟨twice, isShifted⟩
  apply restHolds
  rw [isShifted]
  simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  omega

/-- A 64-bit word widened to 128 bits keeps its value. -/
@[local step]
theorem widen_spec (word : U64) :
    lift (core.convert.num.FromU128U64.from word) ⦃ wide => wide.val = word.val ⦄ := by
  rw [lift, WP.spec_ok]
  exact core.convert.num.FromU128U64.from_val_eq word

/-- The product of two words, whole, with a bound that is known of it. -/
theorem wideProduct_below {bound : Nat} (left right : U64) (productFits : left.val * right.val < bound) :
    limb_layout.wide_product left right
      ⦃ product => product.val = left.val * right.val ∧ product.val < bound ⦄ := by
  have leftIsKept := core.convert.num.FromU128U64.from_val_eq left
  have rightIsKept := core.convert.num.FromU128U64.from_val_eq right
  simp only [limb_layout.wide_product, lift]
  step as ⟨product, isProduct⟩
  rw [isProduct, leftIsKept, rightIsKept]
  exact ⟨rfl, productFits⟩

/-- The product of a limb and a doubled limb. -/
theorem wideProduct_spec (left right : U64) (leftFits : left.val < 2 ^ 59) (rightFits : right.val < 2 ^ 60) :
    limb_layout.wide_product left right
      ⦃ product => product.val = left.val * right.val ∧ product.val < 2 ^ 119 ⦄ := by
  apply wideProduct_below
  calc left.val * right.val < 2 ^ 59 * 2 ^ 60 := Nat.mul_lt_mul'' leftFits rightFits
    _ = 2 ^ 119 := by norm_num

/-- One column: nine products and eight sums. -/
theorem column_then {β : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : U64}
    {rest : U128 → Result β} {post : β → Prop}
    (leftFits : ∀ word ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8], word.val < 2 ^ 59)
    (rightFits : ∀ word ∈ [b0, b1, b2, b3, b4, b5, b6, b7, b8], word.val < 2 ^ 60)
    (restHolds : ∀ column : U128,
      column.val = a0.val * b0.val + a1.val * b1.val + a2.val * b2.val + a3.val * b3.val
        + a4.val * b4.val + a5.val * b5.val + a6.val * b6.val + a7.val * b7.val + a8.val * b8.val →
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
      let sum4 ← sum3 + product4
      let product5 ← limb_layout.wide_product a5 b5
      let sum5 ← sum4 + product5
      let product6 ← limb_layout.wide_product a6 b6
      let sum6 ← sum5 + product6
      let product7 ← limb_layout.wide_product a7 b7
      let sum7 ← sum6 + product7
      let product8 ← limb_layout.wide_product a8 b8
      let column ← sum7 + product8
      rest column) ⦃ post ⦄ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at leftFits rightFits
  step with wideProduct_spec as ⟨product0, isProduct0, fits0⟩
  step with wideProduct_spec as ⟨product1, isProduct1, fits1⟩
  step as ⟨sum1, isSum1⟩
  step with wideProduct_spec as ⟨product2, isProduct2, fits2⟩
  step as ⟨sum2, isSum2⟩
  step with wideProduct_spec as ⟨product3, isProduct3, fits3⟩
  step as ⟨sum3, isSum3⟩
  step with wideProduct_spec as ⟨product4, isProduct4, fits4⟩
  step as ⟨sum4, isSum4⟩
  step with wideProduct_spec as ⟨product5, isProduct5, fits5⟩
  step as ⟨sum5, isSum5⟩
  step with wideProduct_spec as ⟨product6, isProduct6, fits6⟩
  step as ⟨sum6, isSum6⟩
  step with wideProduct_spec as ⟨product7, isProduct7, fits7⟩
  step as ⟨sum7, isSum7⟩
  step with wideProduct_spec as ⟨product8, isProduct8, fits8⟩
  step as ⟨column, isColumn⟩
  apply restHolds
  · simp only [isColumn, isSum7, isSum6, isSum5, isSum4, isSum3, isSum2, isSum1, isProduct0, isProduct1,
      isProduct2, isProduct3, isProduct4, isProduct5, isProduct6, isProduct7, isProduct8]
  · unfold columnBound
    omega

/-- Nine words as the list of their numbers. -/
theorem numbersOf_eq_nine {kind : UScalarTy} (words : Array (UScalar kind) 9#usize) :
    numbersOf words = [(words.val[0]!).val, (words.val[1]!).val, (words.val[2]!).val,
      (words.val[3]!).val, (words.val[4]!).val, (words.val[5]!).val, (words.val[6]!).val,
      (words.val[7]!).val, (words.val[8]!).val] :=
  numbersOf_eq_map (numberAt := fun place => (words.val[place]!).val) fun _ _ => rfl

/-- Closes the bounds of nine words from the bounds that the context holds. -/
local macro "nine_words_fit" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega))

/-! ## The carry of the columns -/

/-- The low 58 or 57 bits of a 128-bit word, taken through its low 64 bits. -/
theorem lowWord_and_mask_val {value : U128} {mask : U64} {bits : Nat} (isMask : mask.val = 2 ^ bits - 1)
    (isShort : bits ≤ 64) : (UScalar.cast .U64 value &&& mask).val = value.val % 2 ^ bits := by
  rw [and_mask_val isMask, UScalar.cast_val_eq]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 isShort)

/-- `take_limb` gives the low 58 bits of the carry, and keeps what is above them. -/
theorem takeLimb_spec (carry : U128) :
    field.FieldElement.take_limb carry
      ⦃ (limb : U64) (next : U128) =>
        limb.val = carry.val % 2 ^ limbBits ∧ next.val = carry.val / 2 ^ limbBits ⦄ := by
  unfold field.FieldElement.take_limb limb_layout.low_word limb_layout.LIMB_BITS
  step as ⟨mask, isMask⟩
  step as ⟨limb, isLimb, _⟩
  step as ⟨next, isNext, _⟩
  refine ⟨?_, ?_⟩
  · rw [isLimb, lowWord_and_mask_val isMask (by decide), limbBits]
  · rw [isNext, Nat.shiftRight_eq_div_pow, limbBits]

/-- A column that is summed goes into the carry of the columns below: a limb comes out, and what is left is the carry
of the next column. -/
theorem takeColumn_then {β : Type} {column carry : U128} {columns : List Nat} {place : Nat}
    {rest : U64 × U128 → Result β} {post : β → Prop}
    (isColumn : column.val = columns[place]!) (columnFits : column.val < columnBound)
    (isCarry : carry.val = columnCarry columns place) (carryFits : carry.val < 2 ^ 66)
    (restHolds : ∀ (limb : U64) (next : U128), limb.val = columnRest columns place →
      next.val = columnCarry columns (place + 1) → next.val < 2 ^ 66 → rest (limb, next) ⦃ post ⦄) :
    (do
      let full ← carry + column
      let taken ← field.FieldElement.take_limb full
      rest taken) ⦃ post ⦄ := by
  unfold columnBound at columnFits
  have fullFits : carry.val + column.val ≤ U128.max := by scalar_tac
  step as ⟨full, isFull⟩
  have fullValue : full.val = columns[place]! + columnCarry columns place := by
    rw [isFull, isColumn, isCarry, Nat.add_comm]
  step with takeLimb_spec as ⟨taken, isLimb, isNext⟩
  apply restHolds taken.1 taken.2
  · rw [isLimb, fullValue, columnRest]
  · rw [isNext, fullValue, columnCarry]
  · rw [isNext, limbBits]
    omega

/-- `finish_carry` puts back into the two lowest limbs what the top column has above its 57 bits. -/
theorem finishCarry_spec {columns : List Nat} {limbs : Array U64 9#usize} {carry : U128}
    (isTop : carry.val = topColumn columns) (topFits : carry.val < 2 ^ 124)
    (areRests : ∀ place : Nat, place < 8 → (limbs.val[place]!).val = columnRest columns place) :
    field.FieldElement.finish_carry limbs carry ⦃ element => limbsOf element = reducedColumns columns ⦄ := by
  have wrappedFits : wrappedColumn columns < 2 ^ 68 := by
    have restFits : columnRest columns 0 < 2 ^ limbBits := Nat.mod_lt _ (by decide)
    simp only [wrappedColumn, ← isTop, topLimbBits, limbBits] at *
    omega
  unfold field.FieldElement.finish_carry limb_layout.low_word limb_layout.LIMB_BITS limb_layout.TOP_LIMB_BITS
  -- What the top column keeps.
  step as ⟨top, isTopPlace⟩
  step as ⟨topMask, isTopMask⟩
  step as ⟨topRest, isTopRest, _⟩
  have topRestValue : topRest.val = topColumn columns % 2 ^ topLimbBits := by
    rw [isTopRest, lowWord_and_mask_val isTopMask (by decide), isTop, topLimbBits]
  step as ⟨limbs1, isLimbs1⟩
  -- What goes back to the lowest limb.
  step as ⟨excess, isExcess, _⟩
  step as ⟨lowest, isLowest⟩
  have lowestValue : lowest.val = columnRest columns 0 := by
    rw [isLowest, getElem_eq_getElem!, isLimbs1, set_getElem! _ _ _ _ (by scalar_tac),
      ite_eq_right (by scalar_tac), areRests 0 (by decide)]
  step as ⟨wideLowest, isWideLowest⟩
  have wrappedValue : excess.val + wideLowest.val = wrappedColumn columns := by
    rw [isExcess, isWideLowest, lowestValue, Nat.shiftRight_eq_div_pow, isTop, wrappedColumn, topLimbBits]
  have wrappedSumFits : excess.val + wideLowest.val ≤ U128.max := by scalar_tac
  step as ⟨wrapped, isWrapped⟩
  rw [wrappedValue] at isWrapped
  step as ⟨mask, isMask⟩
  step as ⟨wrappedRest, isWrappedRest, _⟩
  have wrappedRestValue : wrappedRest.val = wrappedColumn columns % 2 ^ limbBits := by
    rw [isWrappedRest, lowWord_and_mask_val isMask (by decide), isWrapped, limbBits]
  step as ⟨limbs2, isLimbs2⟩
  -- Its last carry, to the second limb.
  step as ⟨lastCarry, isLastCarry, _⟩
  have lastCarryValue : (UScalar.cast .U64 lastCarry).val = wrappedColumn columns / 2 ^ limbBits := by
    rw [UScalar.cast_val_eq, isLastCarry, Nat.shiftRight_eq_div_pow, isWrapped, limbBits]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.numBits]
    omega
  step as ⟨second, isSecond⟩
  have secondValue : second.val = columnRest columns 1 := by
    rw [isSecond, getElem_eq_getElem!, isLimbs2, set_getElem! _ _ _ _ (by decide),
      ite_eq_right (by decide), isLimbs1, set_getElem! _ _ _ _ (by scalar_tac),
      ite_eq_right (by scalar_tac), areRests 1 (by decide)]
  have secondFits : second.val + (UScalar.cast .U64 lastCarry).val ≤ U64.max := by
    have restFits : columnRest columns 1 < 2 ^ 58 := Nat.mod_lt _ (by decide)
    rw [secondValue, lastCarryValue, limbBits]
    scalar_tac
  step as ⟨secondSum, isSecondSum⟩
  step as ⟨limbs3, isLimbs3⟩
  -- The nine limbs, place by place.
  have limbAt (place : Nat) : limbs3.val[place]! = if place = 1 then secondSum else
      if place = 0 then wrappedRest else if place = 8 then topRest else limbs.val[place]! := by
    rw [isLimbs3, set_getElem! _ _ _ _ (by decide), isLimbs2, set_getElem! _ _ _ _ (by decide),
      isLimbs1, set_getElem! _ _ _ _ (by scalar_tac), isTopPlace]
    rfl
  change numbersOf limbs3 = _
  rw [numbersOf_eq_nine]
  simp only [limbAt, reducedColumns, Nat.reduceEqDiff, reduceIte, wrappedRestValue, isSecondSum,
    secondValue, lastCarryValue, topRestValue, areRests, Nat.reduceLT, one_ne_zero, zero_ne_one]

/-- Nine columns that are each below their bound: so is every place, for there is nothing past the ninth. -/
theorem nineColumns_fit {columns : List Nat} (hasNine : columns.length = limbCount)
    (fit0 : columns[0]! < columnBound) (fit1 : columns[1]! < columnBound) (fit2 : columns[2]! < columnBound)
    (fit3 : columns[3]! < columnBound) (fit4 : columns[4]! < columnBound) (fit5 : columns[5]! < columnBound)
    (fit6 : columns[6]! < columnBound) (fit7 : columns[7]! < columnBound) (fit8 : columns[8]! < columnBound)
    (place : Nat) : columns[place]! < columnBound := by
  match place with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => assumption
  | above + 9 =>
    rw [getElem!_neg columns (above + 9) (by rw [hasNine, limbCount]; omega)]
    exact Nat.two_pow_pos 123

/-! ## The product -/

-- 81 products in one function: more steps than Lean allows a proof by default.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- `mul` never panics on tight elements, and gives their product modulo p, tight. -/
@[step]
theorem mul_spec (left right : field.FieldElement) (leftIsTight : IsTight (limbsOf left))
    (rightIsTight : IsTight (limbsOf right)) :
    field.FieldElement.mul left right
      ⦃ result => IsFieldProduct (limbsOf left) (limbsOf right) (limbsOf result) ⦄ := by
  unfold field.FieldElement.mul
  simp (disch := decide) only [index_usize_eq, bind_ok, UScalar.ofNatCore_val_eq]
  have left0Fits := tightWord_fits leftIsTight 0 (by decide)
  have left1Fits := tightWord_fits leftIsTight 1 (by decide)
  have left2Fits := tightWord_fits leftIsTight 2 (by decide)
  have left3Fits := tightWord_fits leftIsTight 3 (by decide)
  have left4Fits := tightWord_fits leftIsTight 4 (by decide)
  have left5Fits := tightWord_fits leftIsTight 5 (by decide)
  have left6Fits := tightWord_fits leftIsTight 6 (by decide)
  have left7Fits := tightWord_fits leftIsTight 7 (by decide)
  have left8Fits := tightWord_fits leftIsTight 8 (by decide)
  have right0Fits := tightWord_fits rightIsTight 0 (by decide)
  have right1Fits := tightWord_fits rightIsTight 1 (by decide)
  have right2Fits := tightWord_fits rightIsTight 2 (by decide)
  have right3Fits := tightWord_fits rightIsTight 3 (by decide)
  have right4Fits := tightWord_fits rightIsTight 4 (by decide)
  have right5Fits := tightWord_fits rightIsTight 5 (by decide)
  have right6Fits := tightWord_fits rightIsTight 6 (by decide)
  have right7Fits := tightWord_fits rightIsTight 7 (by decide)
  have right8Fits := tightWord_fits rightIsTight 8 (by decide)
  apply double_then right1Fits; intro twice1 isTwice1
  apply double_then right2Fits; intro twice2 isTwice2
  apply double_then right3Fits; intro twice3 isTwice3
  apply double_then right4Fits; intro twice4 isTwice4
  apply double_then right5Fits; intro twice5 isTwice5
  apply double_then right6Fits; intro twice6 isTwice6
  apply double_then right7Fits; intro twice7 isTwice7
  apply double_then right8Fits; intro twice8 isTwice8
  obtain ⟨columns, areColumns⟩ :
    ∃ columns, columns = productColumns (numbersOf left.limbs) (numbersOf right.limbs) := ⟨_, rfl⟩
  have areNine := areColumns
  rw [numbersOf_eq_nine left.limbs, numbersOf_eq_nine right.limbs, productColumns] at areNine
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column0 isColumn0 column0Fits
  have at0 : column0.val = columns[0]! := by
    simp only [areNine, isColumn0, isTwice1, isTwice2, isTwice3, isTwice4, isTwice5, isTwice6, isTwice7,
      isTwice8]
    rfl
  apply takeColumn_then at0 column0Fits rfl (by decide)
  intro limb0 carry1 isLimb0 isCarry1 carry1Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column1 isColumn1 column1Fits
  have at1 : column1.val = columns[1]! := by
    simp only [areNine, isColumn1, isTwice2, isTwice3, isTwice4, isTwice5, isTwice6, isTwice7, isTwice8]
    rfl
  apply takeColumn_then at1 column1Fits isCarry1 carry1Fits
  intro limb1 carry2 isLimb1 isCarry2 carry2Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column2 isColumn2 column2Fits
  have at2 : column2.val = columns[2]! := by
    simp only [areNine, isColumn2, isTwice3, isTwice4, isTwice5, isTwice6, isTwice7, isTwice8]
    rfl
  apply takeColumn_then at2 column2Fits isCarry2 carry2Fits
  intro limb2 carry3 isLimb2 isCarry3 carry3Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column3 isColumn3 column3Fits
  have at3 : column3.val = columns[3]! := by
    simp only [areNine, isColumn3, isTwice4, isTwice5, isTwice6, isTwice7, isTwice8]
    rfl
  apply takeColumn_then at3 column3Fits isCarry3 carry3Fits
  intro limb3 carry4 isLimb3 isCarry4 carry4Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column4 isColumn4 column4Fits
  have at4 : column4.val = columns[4]! := by
    simp only [areNine, isColumn4, isTwice5, isTwice6, isTwice7, isTwice8]
    rfl
  apply takeColumn_then at4 column4Fits isCarry4 carry4Fits
  intro limb4 carry5 isLimb4 isCarry5 carry5Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column5 isColumn5 column5Fits
  have at5 : column5.val = columns[5]! := by
    simp only [areNine, isColumn5, isTwice6, isTwice7, isTwice8]
    rfl
  apply takeColumn_then at5 column5Fits isCarry5 carry5Fits
  intro limb5 carry6 isLimb5 isCarry6 carry6Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column6 isColumn6 column6Fits
  have at6 : column6.val = columns[6]! := by
    simp only [areNine, isColumn6, isTwice7, isTwice8]
    rfl
  apply takeColumn_then at6 column6Fits isCarry6 carry6Fits
  intro limb6 carry7 isLimb6 isCarry7 carry7Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column7 isColumn7 column7Fits
  have at7 : column7.val = columns[7]! := by
    simp only [areNine, isColumn7, isTwice8]
    rfl
  apply takeColumn_then at7 column7Fits isCarry7 carry7Fits
  intro limb7 carry8 isLimb7 isCarry8 carry8Fits
  apply column_then (by nine_words_fit) (by nine_words_fit); intro column8 isColumn8 column8Fits
  have at8 : column8.val = columns[8]! := by
    simp only [areNine, isColumn8]
    rfl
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
  have valueIsProduct : IsCongruent fieldPrime (limbsValue columns)
      (limbsValue (limbsOf left) * limbsValue (limbsOf right)) := by
    rw [areColumns, limbsOf, limbsOf, numbersOf_eq_nine left.limbs, numbersOf_eq_nine right.limbs,
      ← limbsValue_productColumns, IsCongruent, Nat.add_mul_mod_self_right]
  rw [IsFieldProduct, isResult]
  exact ⟨reducedColumns_tight columnsFit, (reducedColumns_congruent hasNine).trans valueIsProduct⟩

end P521Schnorr.Rust
