/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsOrder
public import P521SchnorrRust.Translation.TableBytes

/-!
# The points of the table are the multiples of G

`Translation/TableBytes.lean` holds the points that the crate reads in `tables/verification_generator_tables.bin`.
The kernel computes here that they are the odd multiples of G, of `2^256 G` and of `2^512 G`: each one is the one
before plus twice the first.
-/

@[expose] public section

namespace P521Schnorr

open bitcoin2050_p521_schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-- Each point is the one before it plus the same point, `twice`. -/
def AreSuccessive (twice : PointNumbers) (previous : Nat × Nat) : List (Nat × Nat) → Prop
  | [] => True
  | next :: others => AreNumbersOf (addedNumbers twice previous.1 previous.2) next.1 next.2 ∧
      AreSuccessive twice next others

instance decidableAreSuccessive (twice : PointNumbers) (previous : Nat × Nat) (points : List (Nat × Nat)) :
    Decidable (AreSuccessive twice previous points) :=
  match points with
  | [] => .isTrue trivial
  | next :: others =>
    have := decidableAreSuccessive twice next others
    inferInstanceAs (Decidable (AreNumbersOf (addedNumbers twice previous.1 previous.2) next.1 next.2 ∧
      AreSuccessive twice next others))

/-- The point with these two coordinates. -/
def finitePoint (coordinates : Nat × Nat) : CurvePoint := .finite coordinates.1 coordinates.2

/-- Successive points are the odd multiples of a point, from the one that the first is. -/
theorem areSuccessive_multiples {base : CurvePoint} (baseIsOnCurve : IsOnCurve base) {twice : PointNumbers}
    (isTwice : NumbersStandFor twice (pointMultiple 2 base)) (points : List (Nat × Nat)) (previous : Nat × Nat)
    (rank : Nat) (isPrevious : finitePoint previous = pointMultiple (2 * rank + 1) base)
    (areSuccessive : AreSuccessive twice previous points) (place : Nat) (isPlace : place < points.length) :
    finitePoint points[place] = pointMultiple (2 * (rank + 1 + place) + 1) base := by
  induction points generalizing previous rank place with
  | nil => exact absurd isPlace (Nat.not_lt_zero _)
  | cons next others isInduction =>
    obtain ⟨areNumbers, othersAreSuccessive⟩ := areSuccessive
    have previousIsOnCurve : IsOnCurve (finitePoint previous) := isPrevious ▸ pointMultiple_isOnCurve _ baseIsOnCurve
    have twiceIsOnCurve := pointMultiple_isOnCurve 2 baseIsOnCurve
    have standFor := addedNumbers_standFor isTwice twiceIsOnCurve previousIsOnCurve
    have isNext := numbersOf_isUnique standFor (pointSum_isOnCurve twiceIsOnCurve previousIsOnCurve) areNumbers
    change pointSum _ (finitePoint previous) = finitePoint next at isNext
    rw [isPrevious, ← pointMultiple_add _ _ baseIsOnCurve] at isNext
    have isNextMultiple : finitePoint next = pointMultiple (2 * (rank + 1) + 1) base := by
      rw [← isNext]
      congr 1
      omega
    match place with
    | 0 => exact isNextMultiple
    | below + 1 =>
      have isBelow : below < others.length := Nat.lt_of_succ_lt_succ isPlace
      rw [List.getElem_cons_succ, isInduction next (rank + 1) isNextMultiple othersAreSuccessive below isBelow]
      congr 1
      omega

/-- The points of a chunk: the odd multiples of `2^shift G`. -/
def AreOddMultiples (shift : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | first :: others =>
      AreNumbersOf (multipleNumbers generatorX generatorY 513 (2 ^ shift)) first.1 first.2 ∧
        AreSuccessive (doubledNumbers (first.1, first.2, 1)) first others

instance (shift : Nat) (points : List (Nat × Nat)) : Decidable (AreOddMultiples shift points) := by
  unfold AreOddMultiples
  split <;> infer_instance

theorem areOddMultiples_multiples {shift : Nat} (isShort : shift ≤ 512) {points : List (Nat × Nat)}
    (areMultiples : AreOddMultiples shift points) (place : Nat) (isPlace : place < points.length) :
    finitePoint points[place] = pointMultiple ((2 * place + 1) * 2 ^ shift) basePoint := by
  match points with
  | [] => exact absurd isPlace (Nat.not_lt_zero _)
  | first :: others =>
    obtain ⟨isFirst, areSuccessive⟩ := areMultiples
    have shiftFits : 2 ^ shift < 2 ^ 513 := Nat.pow_lt_pow_right (by decide) (by omega)
    have standFor := multipleNumbers_standFor (x := generatorX) (y := generatorY) basePoint_isOnCurve 513 _ shiftFits
    have baseIsOnCurve := pointMultiple_isOnCurve (2 ^ shift) basePoint_isOnCurve
    have isBase : pointMultiple (2 ^ shift) basePoint = finitePoint first :=
      numbersOf_isUnique standFor baseIsOnCurve isFirst
    rw [isBase] at baseIsOnCurve
    have isScaled (count : Nat) : pointMultiple count (finitePoint first) = pointMultiple (count * 2 ^ shift) basePoint := by
      rw [← isBase, pointMultiple_mul _ _ basePoint_isOnCurve]
    obtain ⟨F, _, _⟩ := exists_fieldOfPrime
    have firstStandFor : NumbersStandFor (first.1, first.2, 1) (finitePoint first) := by
      refine (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mpr ?_
      simp
    have isTwice := doubledNumbers_standFor firstStandFor baseIsOnCurve
    have isDouble : pointSum (finitePoint first) (finitePoint first) = pointMultiple 2 (finitePoint first) := by
      rw [pointMultiple_add 1 1 baseIsOnCurve, pointMultiple_one]
    rw [isDouble] at isTwice
    match place with
    | 0 => rw [List.getElem_cons_zero, ← isScaled, pointMultiple_one]
    | below + 1 =>
      have isBelow : below < others.length := Nat.lt_of_succ_lt_succ isPlace
      rw [List.getElem_cons_succ, areSuccessive_multiples baseIsOnCurve isTwice others first 0
        (pointMultiple_one _).symm areSuccessive below isBelow, isScaled]
      congr 2
      omega

/-- The three parts of the table are 256 odd multiples of G, 256 of `2^256 G` and 8 of `2^512 G`. -/
def IsMultiplesTable (points : List (Nat × Nat)) : Prop :=
  AreOddMultiples 0 (points.take 256) ∧ AreOddMultiples 256 ((points.drop 256).take 256) ∧
    AreOddMultiples 512 (points.drop 512) ∧ points.length = 520

instance (points : List (Nat × Nat)) : Decidable (IsMultiplesTable points) := by
  unfold IsMultiplesTable
  infer_instance

/-- Point `place` of chunk `chunk` of such a table is `(2 place + 1) 2^(256 chunk) G`. -/
theorem multiplesTable_point {points : List (Nat × Nat)} (isTable : IsMultiplesTable points) (chunk place : Nat)
    (isChunk : chunk < 3) (isPlace : place < 256) (isInside : 256 * chunk + place < points.length) :
    finitePoint points[256 * chunk + place] = pointMultiple ((2 * place + 1) * 2 ^ (256 * chunk)) basePoint := by
  obtain ⟨areFirst, areSecond, areThird, hasLength⟩ := isTable
  rcases (by omega : chunk = 0 ∨ chunk = 1 ∨ chunk = 2) with rfl | rfl | rfl
  · rw [← areOddMultiples_multiples (shift := 256 * 0) (by decide) areFirst place (by rw [List.length_take]; omega),
      List.getElem_take]
    congr 2
    omega
  · rw [← areOddMultiples_multiples (shift := 256 * 1) (by decide) areSecond place
      (by rw [List.length_take, List.length_drop]; omega), List.getElem_take, List.getElem_drop]
  · rw [← areOddMultiples_multiples (shift := 256 * 2) (by decide) areThird place (by rw [List.length_drop]; omega),
      List.getElem_drop]

/-! ## The table of the crate -/

/-- The points that the crate reads in its file are such a table: the kernel computes them all. -/
theorem verificationPoints_areMultiples : IsMultiplesTable tables.verificationPoints := by decide +kernel

end P521Schnorr
