/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.ExportProduct
public import P521SchnorrRust.ExportedPoints
public import P521SchnorrRust.PointsOrder
public import P521SchnorrRust.ProductRun

/-!
# What the test of the tables says

`areTables` of `specification/P521Schnorr/ExportProduct.lean` is a computation on numbers. A table that passes it holds
the odd multiples of `G`, `2^256 G` and `2^512 G`: proved here for every table, so that nothing needs to be computed.
-/

@[expose] public section

namespace P521Schnorr.Exported

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Export (Jacobian Affine)

variable {E : Type} {value : CurvePoint → E}

/-- Three numbers are this element of the group of the curve. -/
def Gives (value : CurvePoint → E) (numbers : Jacobian) (element : E) : Prop :=
  ∃ point, NumbersStandFor numbers point ∧ IsOnCurve point ∧ value point = element

/-- Two numbers are this element of the group of the curve, which is not infinity. -/
def AffineGives (value : CurvePoint → E) (numbers : Affine) (element : E) : Prop :=
  ∃ point, IsAffineForm numbers.1 numbers.2 point ∧ IsOnCurve point ∧ value point = element

theorem withDenominator_gives {numbers : Affine} {element : E} (gives : AffineGives value numbers element) :
    Gives value (Export.withDenominator numbers) element := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨point, isPoint, isOnCurve, isElement⟩ := gives
  refine ⟨point, ?_, isOnCurve, isElement⟩
  match point with
  | .infinity => exact False.elim isPoint
  | .finite x y =>
    rw [isAffineForm_finite_iff (F := F)] at isPoint
    refine (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mpr ?_
    simp [Export.withDenominator, isPoint.1, isPoint.2]

/-- The base point, as the numbers of the export. -/
theorem generator_gives : AffineGives value (Export.generatorX, Export.generatorY) (value basePoint) := by
  refine ⟨basePoint, ?_, basePoint_isOnCurve, rfl⟩
  rw [generatorX_eq, generatorY_eq]
  exact ⟨rfl, rfl⟩

/-! ## A test that passes -/

/-- The question of `isPoint`, asked about any two numbers: a yes tells which point they are. -/
theorem isAffineForm_of_isPoint {numbers : Jacobian} {affine : Affine} {point : CurvePoint}
    (standFor : NumbersStandFor numbers point) (isPoint : Export.isPoint numbers affine = true) :
    IsAffineForm affine.1 affine.2 point := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨x, y, z⟩ := numbers
  rw [Export.isPoint, Export.isAffinePoint, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    isZero_iff_infinity standFor, isSame_iff (F := F), isSame_iff (F := F)] at isPoint
  obtain ⟨⟨isNotInfinity, isX⟩, isY⟩ := isPoint
  match point with
  | .infinity => exact absurd rfl isNotInfinity
  | .finite pointX pointY =>
    obtain ⟨isNotZero, isNumeratorX, isNumeratorY⟩ := (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp standFor
    refine (isAffineForm_finite_iff (F := F) _ _ _ _).mpr ⟨?_, ?_⟩
    · refine mul_right_cancel₀ (pow_ne_zero 2 isNotZero) ?_
      rw [← isNumeratorX, isX]
      simp only [Export.commonX, Nat.cast_mul, Nat.cast_pow]
    · refine mul_right_cancel₀ (pow_ne_zero 3 isNotZero) ?_
      rw [← isNumeratorY, isY]
      simp only [Export.commonY, Nat.cast_mul, Nat.cast_pow]
      ring

theorem affineGives_of_isPoint {numbers : Jacobian} {affine : Affine} {element : E}
    (gives : Gives value numbers element) (isPoint : Export.isPoint numbers affine = true) :
    AffineGives value affine element := by
  obtain ⟨point, standFor, isOnCurve, isElement⟩ := gives
  exact ⟨point, isAffineForm_of_isPoint standFor isPoint, isOnCurve, isElement⟩

variable [AddCommGroup E]

/-! ## The additions, in the group -/

theorem twice_gives (isGroup : IsCurveGroup value) {numbers : Jacobian} {element : E}
    (gives : Gives value numbers element) : Gives value (Export.twice numbers) (element + element) := by
  obtain ⟨point, standFor, isOnCurve, isElement⟩ := gives
  exact ⟨_, doubled_standsFor standFor isOnCurve, pointSum_isOnCurve isOnCurve isOnCurve,
    by rw [isGroup.sum isOnCurve isOnCurve, isElement]⟩

theorem opposite_gives (isGroup : IsCurveGroup value) {numbers : Jacobian} {element : E}
    (gives : Gives value numbers element) : Gives value (Export.opposite numbers) (-element) := by
  obtain ⟨point, standFor, isOnCurve, isElement⟩ := gives
  exact ⟨_, oppositeY_standsFor standFor, oppositePoint_isOnCurve isOnCurve, by rw [isGroup.opposite isOnCurve, isElement]⟩

theorem affineOpposite_gives (isGroup : IsCurveGroup value) {numbers : Affine} {element : E}
    (gives : AffineGives value numbers element) : AffineGives value (Export.affineOpposite numbers) (-element) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨point, isPoint, isOnCurve, isElement⟩ := gives
  refine ⟨_, ?_, oppositePoint_isOnCurve isOnCurve, by rw [isGroup.opposite isOnCurve, isElement]⟩
  match point with
  | .infinity => exact False.elim isPoint
  | .finite x y =>
    rw [isAffineForm_finite_iff (F := F)] at isPoint
    refine (isAffineForm_finite_iff (F := F) _ _ _ _).mpr ⟨isPoint.1, ?_⟩
    simp only [Export.affineOpposite, Export.oppositeY, cast_difference, cast_differenceModulo, isPoint.2]

/-- The formulas that have every case give the sum. -/
theorem wholeSum_gives (isGroup : IsCurveGroup value) {first second : Jacobian} {element term : E}
    (firstGives : Gives value first element) (secondGives : Gives value second term) :
    Gives value (Export.wholeSum first second) (element + term) := by
  obtain ⟨firstPoint, firstStandFor, firstIsOnCurve, isElement⟩ := firstGives
  obtain ⟨secondPoint, secondStandFor, secondIsOnCurve, isTerm⟩ := secondGives
  exact ⟨_, checkedSum_standsFor firstStandFor secondStandFor firstIsOnCurve secondIsOnCurve,
    pointSum_isOnCurve firstIsOnCurve secondIsOnCurve,
    by rw [isGroup.sum firstIsOnCurve secondIsOnCurve, isElement, isTerm]⟩

/-- A short sum that the test finds to be a finite point is the sum. -/
theorem affineGives_of_shortSum (isGroup : IsCurveGroup value) {first second : Jacobian} {affine : Affine}
    {element term : E} (firstGives : Gives value first element) (secondGives : Gives value second term)
    (isPoint : Export.isPoint (Export.shortSum first second) affine = true) : AffineGives value affine (element + term) := by
  obtain ⟨firstPoint, firstStandFor, firstIsOnCurve, isElement⟩ := firstGives
  obtain ⟨secondPoint, secondStandFor, secondIsOnCurve, isTerm⟩ := secondGives
  obtain ⟨sum, isUnchecked, sumStandsFor⟩ :=
    uncheckedSum_standsFor firstStandFor secondStandFor firstIsOnCurve secondIsOnCurve
  have isSum := isAffineForm_of_isPoint sumStandsFor isPoint
  by_cases areDifferent : HaveDifferentX firstPoint secondPoint
  · rw [isUnchecked.1 areDifferent] at isSum
    exact ⟨_, isSum, pointSum_isOnCurve firstIsOnCurve secondIsOnCurve,
      by rw [isGroup.sum firstIsOnCurve secondIsOnCurve, isElement, isTerm]⟩
  · rw [isUnchecked.2 areDifferent] at isSum
    exact False.elim isSum

/-! ## The tables -/

theorem areSpaced_entries (isGroup : IsCurveGroup value) {step : Jacobian} {added : E}
    (stepGives : Gives value step added) :
    ∀ (others : List Affine) (before : Affine) (element : E), AffineGives value before element →
      Export.areSpaced step before others = true → ∀ index < others.length,
        AffineGives value (Export.entryAt others index) (element + (index + 1) • added)
  | [], _, _, _, _, index, isIndex => absurd isIndex (Nat.not_lt_zero _)
  | next :: others, before, element, beforeGives, areSpaced, index, isIndex => by
    rw [Export.areSpaced, Bool.and_eq_true] at areSpaced
    have nextGives := affineGives_of_shortSum isGroup (withDenominator_gives beforeGives) stepGives areSpaced.1
    match index with
    | 0 => rwa [Export.entryAt, Nat.zero_add, one_nsmul]
    | index + 1 =>
      have isMultiple := areSpaced_entries isGroup stepGives others next _ nextGives areSpaced.2 index
        (Nat.lt_of_succ_lt_succ isIndex)
      rw [Export.entryAt]
      rwa [add_assoc, ← succ_nsmul'] at isMultiple

/-- A table of odd multiples holds those of its first point. -/
theorem areOddMultiples_entries (isGroup : IsCurveGroup value) {count : Nat} {table : List Affine} {base : E}
    (baseGives : AffineGives value (Export.entryAt table 0) base) (areMultiples : Export.areOddMultiples count table = true)
    {index : Nat} (isIndex : index < count) :
    AffineGives value (Export.entryAt table index) ((2 * index + 1) • base) := by
  match table with
  | [] => rw [Export.areOddMultiples] at areMultiples; exact absurd areMultiples nofun
  | first :: others =>
    rw [Export.areOddMultiples, Bool.and_eq_true] at areMultiples
    rw [Export.entryAt] at baseGives
    have hasLength := Nat.eq_of_beq_eq_true areMultiples.1
    match index with
    | 0 => rwa [Export.entryAt, Nat.mul_zero, Nat.zero_add, one_nsmul]
    | index + 1 =>
      have isMultiple := areSpaced_entries isGroup (twice_gives isGroup (withDenominator_gives baseGives)) others first base
        baseGives areMultiples.2 index (by omega)
      rw [Export.entryAt]
      have isSplit : 2 * (index + 1) + 1 = 1 + (index + 1) * 2 := by omega
      rwa [← two_nsmul, ← mul_nsmul', ← one_nsmul base, ← mul_nsmul', Nat.mul_one, ← add_nsmul, ← isSplit] at isMultiple

theorem doubledTimes_gives (isGroup : IsCurveGroup value) {numbers : Jacobian} {element : E}
    (gives : Gives value numbers element) :
    ∀ count : Nat, Gives value (Export.doubledTimes count numbers) (2 ^ count • element)
  | 0 => by rwa [Export.doubledTimes, pow_zero, one_nsmul]
  | count + 1 => by
    rw [Export.doubledTimes, pow_succ, mul_nsmul, two_nsmul]
    exact twice_gives isGroup (doubledTimes_gives isGroup gives count)

theorem isNextBase_gives (isGroup : IsCurveGroup value) {table next : List Affine} {base : E}
    (baseGives : AffineGives value (Export.entryAt table 0) base) (isNext : Export.isNextBase table next = true) :
    AffineGives value (Export.entryAt next 0) (2 ^ 256 • base) :=
  affineGives_of_isPoint (doubledTimes_gives isGroup (withDenominator_gives baseGives) 256) isNext

/-- The table of one chunk of s. -/
def chunkTable (tables : Export.Tables) (chunk : Nat) : List Affine :=
  if chunk = 0 then tables.lowest else if chunk = 1 then tables.middle else tables.top

/-- Entry `index` of the table of a chunk is `(2 index + 1) 2^(256 chunk) G`. -/
def HoldMultiples (value : CurvePoint → E) (tables : Export.Tables) : Prop :=
  ∀ chunk < 3, ∀ index < 2 ^ (Rust.chunkWindow chunk - 2),
    AffineGives value (Export.entryAt (chunkTable tables chunk) index)
      ((2 * index + 1) • 2 ^ (256 * chunk) • value basePoint)

/-- **Tables that pass the test hold the multiples of G that the verification needs.** -/
theorem areTables_holdMultiples (isGroup : IsCurveGroup value) {tables : Export.Tables}
    (areTables : Export.areTables tables = true) : HoldMultiples value tables := by
  obtain ⟨lowest, middle, top⟩ := tables
  simp only [Export.areTables, Bool.and_eq_true] at areTables
  obtain ⟨⟨⟨⟨⟨isBase, isMiddleBase⟩, isTopBase⟩, areLowest⟩, areMiddle⟩, areTop⟩ := areTables
  have lowestGives : AffineGives value (Export.entryAt lowest 0) (value basePoint) :=
    affineGives_of_isPoint (withDenominator_gives generator_gives) isBase
  have middleGives := isNextBase_gives isGroup lowestGives isMiddleBase
  have topGives := isNextBase_gives isGroup middleGives isTopBase
  intro chunk isChunk index isIndex
  rcases (by omega : chunk = 0 ∨ chunk = 1 ∨ chunk = 2) with rfl | rfl | rfl
  · have isMultiple := areOddMultiples_entries isGroup lowestGives areLowest (index := index) isIndex
    rwa [Nat.mul_zero, pow_zero, one_nsmul]
  · exact areOddMultiples_entries isGroup middleGives areMiddle (index := index) isIndex
  · have isMultiple := areOddMultiples_entries isGroup topGives areTop (index := index) isIndex
    rwa [← mul_nsmul' _ (2 ^ 256), ← pow_add] at isMultiple

/-- The entries of the table of a chunk. -/
def chunkEntries (chunk : Nat) : Nat := if chunk = 2 then 8 else 256

/-- The same, in the words of the specification: entry `index` of the table of a chunk is the point
`(2 index + 1) 2^(256 chunk) G`. -/
theorem areTables_areMultiples {tables : Export.Tables} (areTables : Export.areTables tables = true) {chunk index : Nat}
    (isChunk : chunk < 3) (isIndex : index < chunkEntries chunk) :
    IsAffineForm (Export.entryAt (chunkTable tables chunk) index).1 (Export.entryAt (chunkTable tables chunk) index).2
      (pointMultiple ((2 * index + 1) * 2 ^ (256 * chunk)) basePoint) := by
  obtain ⟨E, _, value, isGroup⟩ := exists_curveGroup
  have isEntry : index < 2 ^ (Rust.chunkWindow chunk - 2) := by
    rcases (by omega : chunk = 0 ∨ chunk = 1 ∨ chunk = 2) with rfl | rfl | rfl <;> exact isIndex
  obtain ⟨point, isForm, isOnCurve, isElement⟩ := areTables_holdMultiples isGroup areTables chunk isChunk index isEntry
  rw [smul_smul, ← isGroup.multiple _ basePoint_isOnCurve] at isElement
  rwa [← isGroup.injective isOnCurve (pointMultiple_isOnCurve _ basePoint_isOnCurve) isElement]

end P521Schnorr.Exported
