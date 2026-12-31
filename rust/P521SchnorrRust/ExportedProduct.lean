/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.ExportedDigits
public import P521SchnorrRust.ExportedTables
public import P521SchnorrRust.Product
public import P521SchnorrRust.Verify

/-!
# The multiplication that Rocq reads is `s G - e P`

`generatorMinusPoint` of `specification/P521Schnorr/ExportProduct.lean` is what the C computes. Here is what it gives,
for every table that passes the test `areTables`: the point `s G - e P` of the specification, in the group of Mathlib.
-/

@[expose] public section

namespace P521Schnorr.Exported

-- Three chunks of 256 bits: their powers of two are computed, not left as they are written.
set_option exponentiation.threshold 800

open Export (Jacobian Affine Digit)

variable {E : Type} [AddCommGroup E] {value : CurvePoint → E}

/-! ## The odd multiples of the point -/

/-- `P, 3P, 5P, ...`: the short formula cannot meet a case that it leaves out, because the order of P is n. -/
theorem multiplesFrom_entries (isGroup : IsCurveGroup value) {base : CurvePoint} (isOnCurve : IsOnCurve base)
    (isNotInfinity : base ≠ .infinity) {step : Jacobian} (stepGives : Gives value step (2 • value base)) :
    ∀ (count rank : Nat) (multiple : Jacobian), rank + count < 2 ^ 14 →
      Gives value multiple ((2 * rank + 1) • value base) → ∀ index < count,
        Gives value (Export.multipleAt (Export.multiplesFrom count multiple step) index)
          ((2 * (rank + index) + 1) • value base)
  | 0, _, _, _, _, index, isIndex => absurd isIndex (Nat.not_lt_zero _)
  | count + 1, rank, multiple, isSmall, multipleGives, index, isIndex => by
    rw [Export.multiplesFrom]
    match index with
    | 0 => rwa [Export.multipleAt]
    | index + 1 =>
      have isMultiple {times : Nat} (isPositive : 0 < times) (isBelow : times < 2 ^ 16) :=
        Rust.smallMultiple_ne_zero isGroup isOnCurve isNotInfinity isPositive isBelow
      have nextGives : Gives value (Export.shortSum multiple step) ((2 * (rank + 1) + 1) • value base) := by
        obtain ⟨firstPoint, firstStandFor, firstIsOnCurve, firstValue⟩ := multipleGives
        obtain ⟨secondPoint, secondStandFor, secondIsOnCurve, secondValue⟩ := stepGives
        obtain ⟨sum, isUnchecked, sumStandsFor⟩ :=
          uncheckedSum_standsFor firstStandFor secondStandFor firstIsOnCurve secondIsOnCurve
        have areDifferent : HaveDifferentX firstPoint secondPoint := by
          refine Rust.haveDifferentX_of_elements isGroup firstIsOnCurve secondIsOnCurve ?_ ?_ ?_ ?_
          · rw [firstValue]
            exact isMultiple (by omega) (by omega)
          · rw [secondValue]
            exact isMultiple (by omega) (by omega)
          · rw [firstValue, secondValue]
            intro areEqual
            rcases Nat.eq_zero_or_pos rank with isZero | isPositive
            · rw [isZero, Nat.mul_zero, Nat.zero_add, two_nsmul, one_nsmul] at areEqual
              exact isMultiple (times := 1) (by omega) (by omega) (by rw [one_nsmul]; exact left_eq_add.mp areEqual)
            · have isSplit : 2 * rank + 1 = (2 * rank - 1) + 2 := by omega
              rw [isSplit, add_nsmul] at areEqual
              exact isMultiple (times := 2 * rank - 1) (by omega) (by omega) (add_eq_right.mp areEqual)
          · rw [firstValue, secondValue, ← add_nsmul]
            exact isMultiple (by omega) (by omega)
        rw [isUnchecked.1 areDifferent] at sumStandsFor
        refine ⟨_, sumStandsFor, pointSum_isOnCurve firstIsOnCurve secondIsOnCurve, ?_⟩
        rw [isGroup.sum firstIsOnCurve secondIsOnCurve, firstValue, secondValue, ← add_nsmul]
        congr 1
      have isLater := multiplesFrom_entries isGroup isOnCurve isNotInfinity stepGives count (rank + 1) _ (by omega)
        nextGives index (Nat.lt_of_succ_lt_succ isIndex)
      rw [Export.multipleAt]
      have isSame : rank + 1 + index = rank + (index + 1) := by omega
      rwa [isSame] at isLater

theorem oddMultiples_entries (isGroup : IsCurveGroup value) {point : Affine} {element : E}
    (gives : AffineGives value point element) {index : Nat} (isIndex : index < 8) :
    Gives value (Export.multipleAt (Export.oddMultiples point) index) ((2 * index + 1) • element) := by
  have firstGives := withDenominator_gives gives
  have twiceGives := twice_gives isGroup firstGives
  obtain ⟨base, isBase, isOnCurve, rfl⟩ := gives
  have isNotInfinity : base ≠ .infinity := by
    rintro rfl
    exact isBase
  rw [← two_nsmul] at twiceGives
  have isMultiple := multiplesFrom_entries isGroup isOnCurve isNotInfinity twiceGives 8 0 _ (by decide)
    (by rwa [Nat.mul_zero, Nat.zero_add, one_nsmul]) index isIndex
  rwa [Nat.zero_add] at isMultiple

/-! ## The sum in progress -/

/-- A sum in progress is this element of the group. With the short formulas it can be infinity instead, and it stays
so: this is what shows that the run must be made again. -/
def IsSum (value : CurvePoint → E) (hasEveryCase : Bool) (element : E) : Option Jacobian → Prop
  | none => element = 0
  | some sum => ∃ point, NumbersStandFor sum point ∧ IsOnCurve point ∧
      (value point = element ∨ (hasEveryCase = false ∧ point = .infinity))

theorem isSum_of_gives {hasEveryCase : Bool} {sum : Jacobian} {element : E} (gives : Gives value sum element) :
    IsSum value hasEveryCase element (some sum) := by
  obtain ⟨point, standFor, isOnCurve, isElement⟩ := gives
  exact ⟨point, standFor, isOnCurve, Or.inl isElement⟩

theorem twiceSum_isSum (isGroup : IsCurveGroup value) {hasEveryCase : Bool} {sum : Option Jacobian} {element : E}
    (isSum : IsSum value hasEveryCase element sum) :
    IsSum value hasEveryCase (element + element) (Export.twiceSum sum) := by
  match sum with
  | none =>
    have isZero : element = 0 := isSum
    rw [Export.twiceSum, isZero, add_zero]
    exact rfl
  | some numbers =>
    obtain ⟨point, standFor, isOnCurve, isElement⟩ := isSum
    rw [Export.twiceSum]
    refine ⟨_, doubled_standsFor standFor isOnCurve, pointSum_isOnCurve isOnCurve isOnCurve, ?_⟩
    rcases isElement with isRight | ⟨isShort, isInfinity⟩
    · exact Or.inl (by rw [isGroup.sum isOnCurve isOnCurve, isRight])
    · exact Or.inr ⟨isShort, by rw [isInfinity]; rfl⟩

/-- What a short formula leaves in the sum. -/
theorem shortSum_isSum (isGroup : IsCurveGroup value) {first second sum : CurvePoint} {element term : E}
    {result : Jacobian} (firstIsOnCurve : IsOnCurve first) (secondIsOnCurve : IsOnCurve second)
    (isFirst : value first = element ∨ first = .infinity) (isSecond : value second = term)
    (isUnchecked : IsUncheckedSum first second sum) (standFor : NumbersStandFor result sum) :
    IsSum value false (element + term) (some result) := by
  by_cases areDifferent : HaveDifferentX first second
  · have isRight : value first = element := by
      rcases isFirst with isRight | isInfinity
      · exact isRight
      · rw [isInfinity] at areDifferent
        exact absurd areDifferent (by simp [HaveDifferentX])
    rw [isUnchecked.1 areDifferent] at standFor
    exact ⟨_, standFor, pointSum_isOnCurve firstIsOnCurve secondIsOnCurve,
      Or.inl (by rw [isGroup.sum firstIsOnCurve secondIsOnCurve, isRight, isSecond])⟩
  · rw [isUnchecked.2 areDifferent] at standFor
    exact ⟨_, standFor, trivial, Or.inr ⟨rfl, rfl⟩⟩

theorem sumWith_isSum (isGroup : IsCurveGroup value) {hasEveryCase : Bool} {sum : Option Jacobian} {term : Jacobian}
    {element added : E} (isSum : IsSum value hasEveryCase element sum) (termGives : Gives value term added) :
    IsSum value hasEveryCase (element + added) (Export.sumWith hasEveryCase sum term) := by
  match sum with
  | none =>
    have isZero : element = 0 := isSum
    rw [Export.sumWith, isZero, zero_add]
    exact isSum_of_gives termGives
  | some numbers =>
    obtain ⟨point, standFor, isOnCurve, isElement⟩ := isSum
    rw [Export.sumWith]
    match hasEveryCase with
    | true =>
      have isRight := isElement.resolve_right fun isStuck => absurd isStuck.1 nofun
      exact isSum_of_gives (wholeSum_gives isGroup ⟨point, standFor, isOnCurve, isRight⟩ termGives)
    | false =>
      obtain ⟨termPoint, termStandsFor, termIsOnCurve, isAdded⟩ := termGives
      obtain ⟨result, isUnchecked, resultStandsFor⟩ :=
        uncheckedSum_standsFor standFor termStandsFor isOnCurve termIsOnCurve
      exact shortSum_isSum isGroup isOnCurve termIsOnCurve (isElement.imp id fun isStuck => isStuck.2) isAdded
        isUnchecked resultStandsFor

theorem sumWithAffine_isSum (isGroup : IsCurveGroup value) {hasEveryCase : Bool} {sum : Option Jacobian}
    {term : Affine} {element added : E} (isSum : IsSum value hasEveryCase element sum)
    (termGives : AffineGives value term added) :
    IsSum value hasEveryCase (element + added) (Export.sumWithAffine hasEveryCase sum term) := by
  match sum with
  | none =>
    have isZero : element = 0 := isSum
    rw [Export.sumWithAffine, isZero, zero_add]
    exact isSum_of_gives (withDenominator_gives termGives)
  | some numbers =>
    obtain ⟨point, standFor, isOnCurve, isElement⟩ := isSum
    rw [Export.sumWithAffine]
    match hasEveryCase with
    | true =>
      have isRight := isElement.resolve_right fun isStuck => absurd isStuck.1 nofun
      exact isSum_of_gives
        (wholeSum_gives isGroup ⟨point, standFor, isOnCurve, isRight⟩ (withDenominator_gives termGives))
    | false =>
      obtain ⟨termPoint, isTerm, termIsOnCurve, isAdded⟩ := termGives
      obtain ⟨result, isUnchecked, resultStandsFor⟩ :=
        uncheckedSumWithAffine_standsFor standFor isTerm isOnCurve termIsOnCurve
      exact shortSum_isSum isGroup isOnCurve termIsOnCurve (isElement.imp id fun isStuck => isStuck.2) isAdded
        isUnchecked resultStandsFor

/-! ## The term of a digit -/

theorem digitValue_positive (index : Nat) (element : E) :
    digitValue (.positive index) • element = (2 * index + 1) • element := by
  rw [digitValue, ← natCast_zsmul]
  push_cast
  rfl

theorem digitValue_negative (index : Nat) (element : E) :
    digitValue (.negative index) • element = -((2 * index + 1) • element) := by
  rw [digitValue, neg_zsmul, ← natCast_zsmul]
  push_cast
  rfl

theorem sumWithMultiple_isSum (isGroup : IsCurveGroup value) {hasEveryCase : Bool} {multiples : List Jacobian}
    {base element : E} {limit : Nat}
    (areMultiples : ∀ index < limit, Gives value (Export.multipleAt multiples index) ((2 * index + 1) • base))
    {sum : Option Jacobian} (isSum : IsSum value hasEveryCase element sum) {digit : Digit} (isInTable : IsInTable limit digit) :
    IsSum value hasEveryCase (element + digitValue digit • base)
      (Export.sumWithMultiple hasEveryCase multiples sum digit) := by
  match digit with
  | .zero => rwa [Export.sumWithMultiple, digitValue, zero_zsmul, add_zero]
  | .positive index =>
    rw [Export.sumWithMultiple, digitValue_positive]
    exact sumWith_isSum isGroup isSum (areMultiples index isInTable)
  | .negative index =>
    rw [Export.sumWithMultiple, digitValue_negative]
    exact sumWith_isSum isGroup isSum (opposite_gives isGroup (areMultiples index isInTable))

theorem sumWithEntry_isSum (isGroup : IsCurveGroup value) {hasEveryCase : Bool} {table : List Affine}
    {base element : E} {limit : Nat}
    (areMultiples : ∀ index < limit, AffineGives value (Export.entryAt table index) ((2 * index + 1) • base))
    {sum : Option Jacobian} (isSum : IsSum value hasEveryCase element sum) {digit : Digit} (isInTable : IsInTable limit digit) :
    IsSum value hasEveryCase (element + digitValue digit • base) (Export.sumWithEntry hasEveryCase table sum digit) := by
  match digit with
  | .zero => rwa [Export.sumWithEntry, digitValue, zero_zsmul, add_zero]
  | .positive index =>
    rw [Export.sumWithEntry, digitValue_positive]
    exact sumWithAffine_isSum isGroup isSum (areMultiples index isInTable)
  | .negative index =>
    rw [Export.sumWithEntry, digitValue_negative]
    exact sumWithAffine_isSum isGroup isSum (affineOpposite_gives isGroup (areMultiples index isInTable))

/-! ## The run -/

/-- The digits of one chunk of s. -/
def chunkDigits (plan : Export.Plan) (chunk : Nat) : List Digit :=
  if chunk = 0 then plan.lowestDigits else if chunk = 1 then plan.middleDigits else plan.topDigits

/-- What a plan must hold for the run to be right. -/
structure IsPlan (value : CurvePoint → E) (base : E) (plan : Export.Plan) : Prop where
  multiples : ∀ index < 8, Gives value (Export.multipleAt plan.multiples index) ((2 * index + 1) • base)
  tables : HoldMultiples value plan.tables
  digits : ∀ place, IsInTable 8 (Export.digitAt plan.digits place)
  chunkDigits : ∀ chunk < 3, ∀ place,
    IsInTable (2 ^ (Rust.chunkWindow chunk - 2)) (Export.digitAt (chunkDigits plan chunk) place)

/-- What the digits from the place `start` up are worth in the group. -/
def sumFrom (value : CurvePoint → E) (base : E) (plan : Export.Plan) (start : Nat) : E :=
  Rust.partialProduct value base (fun place => digitValue (Export.digitAt plan.digits place))
    (fun chunk place => digitValue (Export.digitAt (chunkDigits plan chunk) place)) start

theorem sumAfter_isSum (isGroup : IsCurveGroup value) {base : E} {plan : Export.Plan} (isPlan : IsPlan value base plan)
    (hasEveryCase : Bool) :
    ∀ steps ≤ 257, IsSum value hasEveryCase (sumFrom value base plan (257 - steps)) (Export.sumAfter hasEveryCase plan steps)
  | 0, _ => by
    rw [Export.sumAfter]
    change sumFrom value base plan 257 = 0
    simp [sumFrom, Rust.partialProduct, Rust.digitsValue]
  | steps + 1, isStep => by
    have isBefore := sumAfter_isSum isGroup isPlan hasEveryCase steps (by omega)
    have isAbove : 257 - steps = 257 - (steps + 1) + 1 := by omega
    rw [Export.sumAfter]
    generalize Export.sumAfter hasEveryCase plan steps = sum at isBefore ⊢
    rw [isAbove] at isBefore
    generalize 257 - (steps + 1) = place at isBefore isAbove ⊢
    rw [sumFrom, Rust.partialProduct_step value base _ _ (by omega : place < 257)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    obtain ⟨multiples, digits, ⟨lowest, middle, top⟩, lowestDigits, middleDigits, topDigits⟩ := plan
    rw [Export.sumAtPlace, ← add_assoc, ← add_assoc]
    refine sumWithEntry_isSum isGroup (isPlan.tables 2 (by decide)) ?_ (isPlan.chunkDigits 2 (by decide) place)
    refine sumWithEntry_isSum isGroup (isPlan.tables 1 (by decide)) ?_ (isPlan.chunkDigits 1 (by decide) place)
    refine sumWithEntry_isSum isGroup (isPlan.tables 0 (by decide)) ?_ (isPlan.chunkDigits 0 (by decide) place)
    exact sumWithMultiple_isSum isGroup isPlan.multiples (twiceSum_isSum isGroup isBefore) (isPlan.digits place)

/-- A run gives the whole sum. With the short formulas it can give infinity instead. -/
theorem run_gives (isGroup : IsCurveGroup value) {base : E} {plan : Export.Plan} (isPlan : IsPlan value base plan)
    (hasEveryCase : Bool) :
    ∃ point, NumbersStandFor (Export.run hasEveryCase plan) point ∧ IsOnCurve point ∧
      (value point = sumFrom value base plan 0 ∨ (hasEveryCase = false ∧ point = .infinity)) := by
  have isSum := sumAfter_isSum isGroup isPlan hasEveryCase 257 (Nat.le_refl _)
  rw [Nat.sub_self] at isSum
  rw [Export.run]
  generalize Export.sumAfter hasEveryCase plan 257 = sum at isSum
  match sum with
  | none =>
    have isZero : sumFrom value base plan 0 = 0 := isSum
    exact ⟨.infinity, rfl, trivial, Or.inl (by rw [isZero, isGroup.infinity])⟩
  | some numbers => exact isSum

/-- The run made again when it must be gives the whole sum. -/
theorem resultOf_gives (isGroup : IsCurveGroup value) {base : E} {plan : Export.Plan} (isPlan : IsPlan value base plan) :
    Gives value (Export.resultOf plan) (sumFrom value base plan 0) := by
  obtain ⟨point, standFor, isOnCurve, isElement⟩ := run_gives isGroup isPlan false
  obtain ⟨wholePoint, wholeStandsFor, wholeIsOnCurve, isWhole⟩ := run_gives isGroup isPlan true
  have isAnswer : Export.isInfinity (Export.run false plan) = true ↔ point = .infinity := isZero_iff_infinity standFor
  rw [Export.resultOf, cond_eq_ite]
  split
  case isTrue _ =>
    exact ⟨wholePoint, wholeStandsFor, wholeIsOnCurve, isWhole.resolve_right fun isStuck => absurd isStuck.1 nofun⟩
  case isFalse isFinite =>
    exact ⟨point, standFor, isOnCurve, isElement.resolve_right fun isStuck => isFinite (isAnswer.mpr isStuck.2)⟩

/-! ## The product -/

theorem planOf_isPlan (isGroup : IsCurveGroup value) {tables : Export.Tables}
    (areTables : Export.areTables tables = true) {generatorScalar pointScalar : Nat} (isShort : pointScalar < 2 ^ 256)
    {point : Affine} {element : E} (gives : AffineGives value point element) :
    IsPlan value (-element) (Export.planOf tables generatorScalar pointScalar point) := by
  have isChunk (chunk : Nat) : Export.chunkOf generatorScalar chunk < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨fun index isIndex => oddMultiples_entries isGroup (affineOpposite_gives isGroup gives) isIndex,
    areTables_holdMultiples isGroup areTables, (digitsOf_areDigits (window := 5) (by decide) isShort).2, ?_⟩
  intro chunk isChunkIndex
  rcases (by omega : chunk = 0 ∨ chunk = 1 ∨ chunk = 2) with rfl | rfl | rfl
  · exact (digitsOf_areDigits (window := 10) (by decide) (isChunk 0)).2
  · exact (digitsOf_areDigits (window := 10) (by decide) (isChunk 1)).2
  · exact (digitsOf_areDigits (window := 5) (by decide) (isChunk 2)).2

/-- **The three numbers that the C computes stand for `s G - e P`**, for every table that passes the test, every s of 521
bits, every e of 256 bits and every finite point P of the curve: infinity, and every sum on the way to it, included. -/
theorem generatorMinusPoint_standsFor {tables : Export.Tables} (areTables : Export.areTables tables = true)
    {generatorScalar pointScalar x y : Nat} (generatorIsShort : generatorScalar < 2 ^ 521)
    (pointIsShort : pointScalar < 2 ^ 256) {point : CurvePoint} (isPoint : IsAffineForm x y point)
    (isOnCurve : IsOnCurve point) :
    NumbersStandFor (Export.generatorMinusPoint tables generatorScalar pointScalar (x, y))
      (pointSum (pointMultiple generatorScalar basePoint) (oppositePoint (pointMultiple pointScalar point))) := by
  obtain ⟨E, _, value, isGroup⟩ := exists_curveGroup
  have gives : AffineGives value (x, y) (value point) := ⟨point, isPoint, isOnCurve, rfl⟩
  obtain ⟨result, standFor, resultIsOnCurve, isElement⟩ := resultOf_gives isGroup
    (planOf_isPlan isGroup areTables (generatorScalar := generatorScalar) pointIsShort gives)
  have isChunk (chunk : Nat) : Export.chunkOf generatorScalar chunk < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have isWhole := Rust.partialProduct_whole value (-value point) generatorIsShort
    (digitsOf_areDigits (window := 5) (by decide) pointIsShort).1
    (chunkDigitOf := fun chunk place => digitValue (Export.digitAt (chunkDigits
      (Export.planOf tables generatorScalar pointScalar (x, y)) chunk) place)) fun chunk isChunkIndex => by
        rcases (by omega : chunk = 0 ∨ chunk = 1 ∨ chunk = 2) with rfl | rfl | rfl
        · exact (digitsOf_areDigits (window := 10) (by decide) (isChunk 0)).1
        · exact (digitsOf_areDigits (window := 10) (by decide) (isChunk 1)).1
        · exact (digitsOf_areDigits (window := 5) (by decide) (isChunk 2)).1
  have generatorIsOnCurve := pointMultiple_isOnCurve generatorScalar basePoint_isOnCurve
  have multipleIsOnCurve := pointMultiple_isOnCurve pointScalar isOnCurve
  have oppositeIsOnCurve := oppositePoint_isOnCurve multipleIsOnCurve
  have isSame : result = pointSum (pointMultiple generatorScalar basePoint)
      (oppositePoint (pointMultiple pointScalar point)) := by
    refine isGroup.injective resultIsOnCurve (pointSum_isOnCurve generatorIsOnCurve oppositeIsOnCurve) ?_
    rw [isElement]
    refine isWhole.trans ?_
    rw [isGroup.sum generatorIsOnCurve oppositeIsOnCurve, isGroup.opposite multipleIsOnCurve,
      isGroup.multiple _ basePoint_isOnCurve, isGroup.multiple _ isOnCurve, smul_neg]
  rwa [← isSame]

/-- **The question that ends a verification**: whether the three numbers are the point R says whether `s G = R + e P`. -/
theorem generatorMinusPoint_isPoint_iff {tables : Export.Tables} (areTables : Export.areTables tables = true)
    {response challenge x y nonceX nonceY : Nat} (responseIsShort : response < 2 ^ 521)
    (challengeIsShort : challenge < 2 ^ 256) {key nonce : CurvePoint} (isKey : IsAffineForm x y key)
    (keyIsOnCurve : IsOnCurve key) (isNonce : IsAffineForm nonceX nonceY nonce) (nonceIsOnCurve : IsOnCurve nonce) :
    Export.isPoint (Export.generatorMinusPoint tables response challenge (x, y)) (nonceX, nonceY) = true ↔
      EquationHolds key nonce response challenge := by
  have standFor := generatorMinusPoint_standsFor areTables responseIsShort challengeIsShort isKey keyIsOnCurve
  have resultIsOnCurve := pointSum_isOnCurve (pointMultiple_isOnCurve response basePoint_isOnCurve)
    (oppositePoint_isOnCurve (pointMultiple_isOnCurve challenge keyIsOnCurve))
  rw [← Rust.difference_eq_iff keyIsOnCurve nonceIsOnCurve]
  exact isAffinePoint_iff standFor isNonce resultIsOnCurve nonceIsOnCurve

end P521Schnorr.Exported
