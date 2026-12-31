/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Export
public import P521SchnorrRust.PointsConversions
public import P521SchnorrRust.PointsNumbers

/-!
# The formulas that Rocq reads are the additions of the specification

`specification/P521Schnorr/Export.lean` says in plain words what the C computes on three numbers. Here is what those
numbers are for the points they stand for: the double, the sums, the opposite, the questions and the curve.
-/

@[expose] public section

namespace P521Schnorr.Exported

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

variable {F : Type} [Field F] [CharP F fieldPrime]

theorem prime_eq : Export.prime = fieldPrime := rfl

theorem difference_eq (left right : Nat) : Export.difference left right = differenceModulo left right := rfl

theorem cast_difference (left right : Nat) : (Export.difference left right : F) = left - right :=
  cast_differenceModulo left right

/-! ## The questions on numbers -/

theorem isZero_iff (number : Nat) : Export.isZero number = true ↔ (number : F) = 0 := by
  rw [cast_eq_zero, Export.isZero, Nat.beq_eq]
  rfl

theorem isSame_iff (left right : Nat) : Export.isSame left right = true ↔ (left : F) = right := by
  rw [cast_eq_iff, Export.isSame, Nat.beq_eq]
  rfl

/-! ## The double -/

/-- The three numbers of the double stand for `P + P`, for every point of the curve. -/
theorem doubled_standsFor {x y z : Nat} {point : CurvePoint} (standFor : NumbersStandFor (x, y, z) point)
    (isOnCurve : IsOnCurve point) : NumbersStandFor (Export.doubled x y z) (pointSum point point) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  refine double_isJacobianForm (F := F) standFor isOnCurve rfl ?_ ?_ ?_ <;>
    simp only [Export.doubled, Export.doubledX, Export.doubledY, Export.doubledZ, Export.doubledSlope,
      cast_difference, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]

/-! ## The short sums -/

/-- The last steps, in the field. -/
theorem cast_finished (firstX firstY xGap twiceYGap fourGapSquared sumZ : Nat) :
    ((Export.finished firstX firstY xGap twiceYGap fourGapSquared sumZ).1 : F) =
        twiceYGap ^ 2 - xGap * fourGapSquared - 2 * (firstX * fourGapSquared) ∧
      ((Export.finished firstX firstY xGap twiceYGap fourGapSquared sumZ).2.1 : F) =
        twiceYGap * (firstX * fourGapSquared -
          (Export.finished firstX firstY xGap twiceYGap fourGapSquared sumZ).1) -
          2 * (firstY * (xGap * fourGapSquared)) := by
  constructor <;>
    simp only [Export.finished, Export.finishedX, Export.finishedY, cast_difference, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]

/-- What the short formula gives for two points: their sum when it can add them, and infinity in every other case. -/
theorem uncheckedSum_standsFor {x1 y1 z1 x2 y2 z2 : Nat} {first second : CurvePoint}
    (firstStandFor : NumbersStandFor (x1, y1, z1) first) (secondStandFor : NumbersStandFor (x2, y2, z2) second)
    (firstIsOnCurve : IsOnCurve first) (secondIsOnCurve : IsOnCurve second) :
    ∃ sum, IsUncheckedSum first second sum ∧ NumbersStandFor (Export.uncheckedSum x1 y1 z1 x2 y2 z2) sum := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have isSumZ : ((Export.uncheckedSum x1 y1 z1 x2 y2 z2).2.2 : F) =
      2 * z1 * z2 * (x2 * z1 ^ 2 - x1 * z2 ^ 2) := by
    simp only [Export.uncheckedSum, Export.finished, Export.sumZ, Export.sumXGap, Export.commonX, cast_difference,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
    ring
  match first, second with
  | .infinity, second =>
    have isZero : (z1 : F) = 0 := (isJacobianForm_infinity_iff (F := F) _ _ _).mp firstStandFor
    refine ⟨.infinity, ⟨by simp [HaveDifferentX], fun _ => rfl⟩, ?_⟩
    refine (isJacobianForm_infinity_iff (F := F) _ _ _).mpr ?_
    rw [isSumZ, isZero]
    ring
  | .finite firstX firstY, .infinity =>
    have isZero : (z2 : F) = 0 := (isJacobianForm_infinity_iff (F := F) _ _ _).mp secondStandFor
    refine ⟨.infinity, ⟨by simp [HaveDifferentX], fun _ => rfl⟩, ?_⟩
    refine (isJacobianForm_infinity_iff (F := F) _ _ _).mpr ?_
    rw [isSumZ, isZero]
    ring
  | .finite firstX firstY, .finite secondX secondY =>
    obtain ⟨firstIsNotInfinity, isFirstX, isFirstY⟩ :=
      (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp firstStandFor
    obtain ⟨secondIsNotInfinity, isSecondX, isSecondY⟩ :=
      (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp secondStandFor
    obtain ⟨isSumX, isSumY⟩ := cast_finished (F := F) (Export.commonX x1 z2) (Export.commonY y1 z2)
      (Export.sumXGap x1 z1 x2 z2) (Export.sumTwiceYGap y1 z1 y2 z2) ((2 * Export.sumXGap x1 z1 x2 z2) ^ 2)
      (Export.sumZ z1 z2 (Export.sumXGap x1 z1 x2 z2))
    obtain ⟨whenDifferent, whenSame⟩ := sum_isJacobianForm (F := F) firstIsOnCurve secondIsOnCurve
      (scale := (z1 : F) * z2) (mul_ne_zero firstIsNotInfinity secondIsNotInfinity)
      (by simp only [Export.commonX, Nat.cast_mul, Nat.cast_pow, isFirstX]; ring)
      (by simp only [Export.commonY, Nat.cast_mul, Nat.cast_pow, isFirstY]; ring)
      (by simp only [Export.sumXGap, Export.commonX, cast_difference, Nat.cast_mul, Nat.cast_pow, isFirstX, isSecondX]
          ring)
      (by simp only [Export.sumTwiceYGap, Export.commonY, cast_difference, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            isFirstY, isSecondY]
          ring)
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring) isSumX isSumY
      (sumZ := (Export.uncheckedSum x1 y1 z1 x2 y2 z2).2.2)
      (by rw [isSumZ]
          simp only [Export.sumXGap, Export.commonX, cast_difference, Nat.cast_mul, Nat.cast_pow]
          ring)
    by_cases isSameX : firstX = secondX
    · exact ⟨.infinity, ⟨fun areDifferent => absurd isSameX areDifferent, fun _ => rfl⟩, whenSame isSameX⟩
    · exact ⟨_, ⟨fun _ => rfl, fun areNotDifferent => absurd isSameX areNotDifferent⟩, whenDifferent isSameX⟩

/-- The same when the second point has two coordinates. -/
theorem uncheckedSumWithAffine_standsFor {x1 y1 z1 x2 y2 : Nat} {first second : CurvePoint}
    (firstStandFor : NumbersStandFor (x1, y1, z1) first) (isSecond : IsAffineForm x2 y2 second)
    (firstIsOnCurve : IsOnCurve first) (secondIsOnCurve : IsOnCurve second) :
    ∃ sum, IsUncheckedSum first second sum ∧
      NumbersStandFor (Export.uncheckedSumWithAffine x1 y1 z1 x2 y2) sum := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have isSumZ : ((Export.uncheckedSumWithAffine x1 y1 z1 x2 y2).2.2 : F) = 2 * z1 * (x2 * z1 ^ 2 - x1) := by
    simp only [Export.uncheckedSumWithAffine, Export.finished, Export.affineSumZ, Export.affineXGap, Export.commonX,
      cast_difference, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
    ring
  match first, second with
  | .infinity, second =>
    have isZero : (z1 : F) = 0 := (isJacobianForm_infinity_iff (F := F) _ _ _).mp firstStandFor
    refine ⟨.infinity, ⟨by simp [HaveDifferentX], fun _ => rfl⟩, ?_⟩
    refine (isJacobianForm_infinity_iff (F := F) _ _ _).mpr ?_
    rw [isSumZ, isZero]
    ring
  | .finite firstX firstY, .infinity => exact False.elim isSecond
  | .finite firstX firstY, .finite secondX secondY =>
    obtain ⟨firstIsNotInfinity, isFirstX, isFirstY⟩ :=
      (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp firstStandFor
    rw [isAffineForm_finite_iff (F := F)] at isSecond
    obtain ⟨isSumX, isSumY⟩ := cast_finished (F := F) x1 y1 (Export.affineXGap x1 z1 x2)
      (Export.affineTwiceYGap y1 z1 y2) (4 * Export.affineXGap x1 z1 x2 ^ 2)
      (Export.affineSumZ z1 (Export.affineXGap x1 z1 x2))
    obtain ⟨whenDifferent, whenSame⟩ := sum_isJacobianForm (F := F) firstIsOnCurve secondIsOnCurve
      (scale := (z1 : F)) firstIsNotInfinity isFirstX isFirstY
      (by simp only [Export.affineXGap, Export.commonX, cast_difference, Nat.cast_mul, Nat.cast_pow, isFirstX,
            isSecond.1]
          ring)
      (by simp only [Export.affineTwiceYGap, Export.commonY, cast_difference, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat, isFirstY, isSecond.2]
          ring)
      (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]) isSumX isSumY
      (sumZ := (Export.uncheckedSumWithAffine x1 y1 z1 x2 y2).2.2)
      (by rw [isSumZ]
          simp only [Export.affineXGap, Export.commonX, cast_difference, Nat.cast_mul, Nat.cast_pow])
    by_cases isSameX : firstX = secondX
    · exact ⟨.infinity, ⟨fun areDifferent => absurd isSameX areDifferent, fun _ => rfl⟩, whenSame isSameX⟩
    · exact ⟨_, ⟨fun _ => rfl, fun areNotDifferent => absurd isSameX areNotDifferent⟩, whenDifferent isSameX⟩

/-! ## The sum of any two points, and equality -/

/-- z is zero for infinity, and for infinity only. -/
theorem isZero_iff_infinity {x y z : Nat} {point : CurvePoint} (standFor : NumbersStandFor (x, y, z) point) :
    Export.isZero z = true ↔ point = .infinity := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  rw [isZero_iff (F := F)]
  match point with
  | .infinity => exact iff_of_true ((isJacobianForm_infinity_iff (F := F) _ _ _).mp standFor) rfl
  | .finite _ _ => exact iff_of_false ((isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp standFor).1 nofun

/-- Two finite points brought to one denominator have the same x, or the same y, exactly when they do. -/
theorem isSame_common_iff {x1 y1 z1 x2 y2 z2 firstX firstY secondX secondY : Nat}
    (firstStandFor : NumbersStandFor (x1, y1, z1) (.finite firstX firstY))
    (secondStandFor : NumbersStandFor (x2, y2, z2) (.finite secondX secondY))
    (firstIsOnCurve : IsOnCurve (.finite firstX firstY)) (secondIsOnCurve : IsOnCurve (.finite secondX secondY)) :
    (Export.isSame (Export.commonX x1 z2) (Export.commonX x2 z1) = true ↔ firstX = secondX) ∧
      (Export.isSame (Export.commonY y1 z2) (Export.commonY y2 z1) = true ↔ firstY = secondY) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨firstIsNotInfinity, isFirstX, isFirstY⟩ := (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp firstStandFor
  obtain ⟨secondIsNotInfinity, isSecondX, isSecondY⟩ :=
    (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp secondStandFor
  have scaleIsNotZero := mul_ne_zero firstIsNotInfinity secondIsNotInfinity
  constructor
  · rw [isSame_iff (F := F), ← cast_injective (F := F) firstIsOnCurve.1 secondIsOnCurve.1]
    simp only [Export.commonX, Nat.cast_mul, Nat.cast_pow]
    exact Rust.scaled_eq_iff (pow_ne_zero 2 scaleIsNotZero) (by rw [isFirstX]; ring) (by rw [isSecondX]; ring)
  · rw [isSame_iff (F := F), ← cast_injective (F := F) firstIsOnCurve.2.1 secondIsOnCurve.2.1]
    simp only [Export.commonY, Nat.cast_mul, Nat.cast_pow]
    exact Rust.scaled_eq_iff (pow_ne_zero 3 scaleIsNotZero) (by rw [isFirstY]; ring) (by rw [isSecondY]; ring)

/-- The checked formula gives `P + Q` for any two points of the curve: equal, opposite and infinity included. -/
theorem checkedSum_standsFor {x1 y1 z1 x2 y2 z2 : Nat} {first second : CurvePoint}
    (firstStandFor : NumbersStandFor (x1, y1, z1) first) (secondStandFor : NumbersStandFor (x2, y2, z2) second)
    (firstIsOnCurve : IsOnCurve first) (secondIsOnCurve : IsOnCurve second) :
    NumbersStandFor (Export.checkedSum x1 y1 z1 x2 y2 z2) (pointSum first second) := by
  have firstAnswer := isZero_iff_infinity firstStandFor
  have secondAnswer := isZero_iff_infinity secondStandFor
  unfold Export.checkedSum
  rw [cond_eq_ite, cond_eq_ite, cond_eq_ite, cond_eq_ite]
  match first, second with
  | .infinity, _ =>
    rw [ite_eq_left (firstAnswer.mpr rfl)]
    exact secondStandFor
  | .finite firstX firstY, .infinity =>
    rw [ite_eq_right (mt firstAnswer.mp nofun), ite_eq_left (secondAnswer.mpr rfl)]
    exact firstStandFor
  | .finite firstX firstY, .finite secondX secondY =>
    obtain ⟨sameX, sameY⟩ := isSame_common_iff firstStandFor secondStandFor firstIsOnCurve secondIsOnCurve
    rw [ite_eq_right (mt firstAnswer.mp nofun), ite_eq_right (mt secondAnswer.mp nofun)]
    split
    case isTrue holds =>
      have isX := sameX.mp holds
      subst isX
      split
      case isTrue holdsToo =>
        have isY := sameY.mp holdsToo
        subst isY
        exact doubled_standsFor firstStandFor firstIsOnCurve
      case isFalse failsToo =>
        rw [pointSum_of_sameX firstIsOnCurve secondIsOnCurve (mt sameY.mpr failsToo)]
        exact rfl
    case isFalse fails =>
      obtain ⟨sum, isSum, standsFor⟩ :=
        uncheckedSum_standsFor firstStandFor secondStandFor firstIsOnCurve secondIsOnCurve
      rwa [isSum.1 (mt sameX.mpr fails)] at standsFor

/-- The question of `equals`: the same point, and not infinity. -/
theorem isSamePoint_iff {x1 y1 z1 x2 y2 z2 : Nat} {first second : CurvePoint}
    (firstStandFor : NumbersStandFor (x1, y1, z1) first) (secondStandFor : NumbersStandFor (x2, y2, z2) second)
    (firstIsOnCurve : IsOnCurve first) (secondIsOnCurve : IsOnCurve second) :
    Export.isSamePoint x1 y1 z1 x2 y2 z2 = true ↔ first = second ∧ first ≠ .infinity := by
  have firstAnswer := isZero_iff_infinity firstStandFor
  have secondAnswer := isZero_iff_infinity secondStandFor
  rw [Export.isSamePoint, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    ← Bool.not_eq_true, ← Bool.not_eq_true, firstAnswer, secondAnswer]
  match first, second with
  | .infinity, _ => simp
  | .finite firstX firstY, .infinity => simp
  | .finite firstX firstY, .finite secondX secondY =>
    obtain ⟨sameX, sameY⟩ := isSame_common_iff firstStandFor secondStandFor firstIsOnCurve secondIsOnCurve
    simp [sameX, sameY]

/-- The question of `equals_affine`: the same point. -/
theorem isAffinePoint_iff {x y z affineX affineY : Nat} {left right : CurvePoint}
    (standFor : NumbersStandFor (x, y, z) left) (isRight : IsAffineForm affineX affineY right)
    (leftIsOnCurve : IsOnCurve left) (rightIsOnCurve : IsOnCurve right) :
    Export.isAffinePoint x y z affineX affineY = true ↔ left = right := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have answer := isZero_iff_infinity standFor
  rw [Export.isAffinePoint, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, answer]
  match left, right with
  | _, .infinity => exact False.elim isRight
  | .infinity, .finite _ _ => simp
  | .finite leftX leftY, .finite rightX rightY =>
    obtain ⟨isNotInfinity, isX, isY⟩ := (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp standFor
    rw [isAffineForm_finite_iff (F := F)] at isRight
    have sameX : Export.isSame x (Export.commonX affineX z) = true ↔ leftX = rightX := by
      rw [isSame_iff (F := F), ← cast_injective (F := F) leftIsOnCurve.1 rightIsOnCurve.1]
      simp only [Export.commonX, Nat.cast_mul, Nat.cast_pow]
      exact Rust.scaled_eq_iff (pow_ne_zero 2 isNotInfinity) isX (by rw [isRight.1])
    have sameY : Export.isSame y (Export.commonY affineY z) = true ↔ leftY = rightY := by
      rw [isSame_iff (F := F), ← cast_injective (F := F) leftIsOnCurve.2.1 rightIsOnCurve.2.1]
      simp only [Export.commonY, Nat.cast_mul, Nat.cast_pow]
      exact Rust.scaled_eq_iff (pow_ne_zero 3 isNotInfinity) isY (by rw [isRight.2]; ring)
    simp [sameX, sameY]

/-- The opposite: the same x and the same z, and this y. -/
theorem oppositeY_standsFor {x y z : Nat} {point : CurvePoint} (standFor : NumbersStandFor (x, y, z) point) :
    NumbersStandFor (x, Export.oppositeY y, z) (oppositePoint point) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  match point with
  | .infinity => exact standFor
  | .finite _ _ =>
    obtain ⟨isNotInfinity, isX, isY⟩ := (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mp standFor
    refine (isJacobianForm_finite_iff (F := F) _ _ _ _ _).mpr ⟨isNotInfinity, isX, ?_⟩
    simp only [Export.oppositeY, cast_difference, cast_differenceModulo, isY, Nat.cast_zero]
    ring

/-! ## The curve and its base point -/

theorem curveB_eq : Export.curveB = curveCoefficient := by decide +kernel
theorem generatorX_eq : Export.generatorX = generatorX := by decide +kernel
theorem generatorY_eq : Export.generatorY = generatorY := by decide +kernel

theorem cast_rightSide (x : Nat) : (Export.rightSide x : F) = x ^ 3 - 3 * x + curveCoefficient := by
  simp only [Export.rightSide, curveB_eq, cast_difference, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The two numbers satisfy the equation exactly when they are, modulo p, a point of the curve. -/
theorem isOnCurve_iff (x y : Nat) :
    Export.isOnCurve x y = true ↔ IsOnCurve (.finite (x % fieldPrime) (y % fieldPrime)) := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  rw [Export.isOnCurve, isSame_iff (F := F), cast_rightSide, Nat.cast_pow, Rust.isOnCurve_modulo_iff (F := F)]

end P521Schnorr.Exported
