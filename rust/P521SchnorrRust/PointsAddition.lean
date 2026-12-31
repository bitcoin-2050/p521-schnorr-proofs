/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsValues

/-!
# The additions of the points in Rust

`double`, `add_unchecked`, `add_affine_unchecked` and `add_checked` of src/point.rs, and the functions they
share, as Aeneas translated them, against the addition of specification/P521Schnorr/Curve.lean.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- `double` never panics, and gives `P + P` for every point of the curve, infinity included. -/
@[step]
theorem jacobianDouble_spec (jacobian : point.JacobianPoint) (curvePoint : CurvePoint)
    (standsFor : StandsFor jacobian curvePoint) :
    point.JacobianPoint.double jacobian ⦃ result => StandsFor result (pointSum curvePoint curvePoint) ⦄ := by
  obtain ⟨xIsTight, yIsTight, zIsTight, isOnCurve, isForm⟩ := standsFor
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have isX := holds_self (F := F) xIsTight
  have isY := holds_self (F := F) yIsTight
  have isZ := holds_self (F := F) zIsTight
  unfold point.JacobianPoint.double
  step with square_holds isZ as ⟨zSquared, isZSquared⟩
  step with square_holds isY as ⟨ySquared, isYSquared⟩
  step with mul_holds isX isYSquared as ⟨xYSquared, isXYSquared⟩
  step with sub_holds isX isZSquared as ⟨xMinus, isXMinus⟩
  step with add_holds isX isZSquared as ⟨xPlus, isXPlus⟩
  step with mul_holds isXMinus isXPlus as ⟨third, isThird⟩
  step with mulSmall_holds 3#u64 3 isThird (by decide) Nat.cast_ofNat as ⟨slope, isSlope⟩
  step with square_holds isSlope as ⟨slopeSquared, isSlopeSquared⟩
  step with mulSmall_holds 8#u64 8 isXYSquared (by decide) Nat.cast_ofNat as ⟨eightBeta, isEightBeta⟩
  step with sub_holds isSlopeSquared isEightBeta as ⟨doubledX, isDoubledX⟩
  step with add_holds isY isZ as ⟨ySum, isYSum⟩
  step with square_holds isYSum as ⟨ySumSquared, isYSumSquared⟩
  step with sub_holds isYSumSquared isYSquared as ⟨withoutY, isWithoutY⟩
  step with sub_holds isWithoutY isZSquared as ⟨doubledZ, isDoubledZ⟩
  step with mulSmall_holds 4#u64 4 isXYSquared (by decide) Nat.cast_ofNat as ⟨fourBeta, isFourBeta⟩
  step with sub_holds isFourBeta isDoubledX as ⟨fourBetaMinusX, isFourBetaMinusX⟩
  step with mul_holds isSlope isFourBetaMinusX as ⟨risen, isRisen⟩
  step with square_holds isYSquared as ⟨yFourth, isYFourth⟩
  step with mulSmall_holds 8#u64 8 isYFourth (by decide) Nat.cast_ofNat as ⟨eightGammaSquared, isEightGammaSquared⟩
  step with sub_holds isRisen isEightGammaSquared as ⟨doubledY, isDoubledY⟩
  refine ⟨isDoubledX.1, isDoubledY.1, isDoubledZ.1, pointSum_isOnCurve isOnCurve isOnCurve, ?_⟩
  refine double_isJacobianForm (F := F) isForm isOnCurve rfl ?_ ?_ ?_
  · rw [isDoubledX.2]
  · rw [isDoubledY.2, isDoubledX.2]
  · rw [isDoubledZ.2]

/-! ## What the additions share -/

/-- The answer of `is_infinity`, never a panic. -/
@[step]
theorem isInfinity_spec (jacobian : point.JacobianPoint) (curvePoint : CurvePoint)
    (standsFor : StandsFor jacobian curvePoint) :
    point.JacobianPoint.is_infinity jacobian ⦃ answer => answer = true ↔ curvePoint = .infinity ⦄ := by
  unfold point.JacobianPoint.is_infinity
  apply WP.spec_mono (isZero_spec _ standsFor.2.2.1)
  intro answer isAnswer
  have isForm := standsFor.2.2.2.2
  match curvePoint with
  | .infinity => exact iff_of_true (isAnswer.mpr isForm) rfl
  | .finite x y => exact iff_of_false (fun isZero => isForm.1 (isAnswer.mp isZero)) nofun

section
variable {F : Type} [Field F] [CharP F fieldPrime]

/-- Two points brought to the same denominator. -/
theorem fromPoints_holds {first second : point.JacobianPoint}
    {firstX firstY firstZ secondX secondY secondZ : F}
    (isFirstX : Holds first.x_numerator firstX) (isFirstY : Holds first.y_numerator firstY)
    (isFirstZ : Holds first.z_denominator firstZ) (isSecondX : Holds second.x_numerator secondX)
    (isSecondY : Holds second.y_numerator secondY) (isSecondZ : Holds second.z_denominator secondZ) :
    point.CommonDenominator.from_points first second ⦃ common =>
      Holds common.first_z_squared (firstZ ^ 2) ∧ Holds common.second_z_squared (secondZ ^ 2) ∧
      Holds common.first_x (firstX * secondZ ^ 2) ∧ Holds common.second_x (secondX * firstZ ^ 2) ∧
      Holds common.first_y (firstY * (secondZ * secondZ ^ 2)) ∧
      Holds common.second_y (secondY * (firstZ * firstZ ^ 2)) ⦄ := by
  unfold point.CommonDenominator.from_points
  step with square_holds isFirstZ as ⟨firstZSquared, isFirstZSquared⟩
  step with square_holds isSecondZ as ⟨secondZSquared, isSecondZSquared⟩
  step with mul_holds isFirstZ isFirstZSquared as ⟨firstZCubed, isFirstZCubed⟩
  step with mul_holds isSecondZ isSecondZSquared as ⟨secondZCubed, isSecondZCubed⟩
  step with mul_holds isFirstX isSecondZSquared as ⟨commonFirstX, isCommonFirstX⟩
  step with mul_holds isSecondX isFirstZSquared as ⟨commonSecondX, isCommonSecondX⟩
  step with mul_holds isFirstY isSecondZCubed as ⟨commonFirstY, isCommonFirstY⟩
  step with mul_holds isSecondY isFirstZCubed as ⟨commonSecondY, isCommonSecondY⟩
  exact ⟨isFirstZSquared, isSecondZSquared, isCommonFirstX, isCommonSecondX, isCommonFirstY, isCommonSecondY⟩

/-- The last steps that the two short additions share. -/
theorem finish_holds {terms : point.AdditionTerms} {firstX firstY xGap twiceYGap fourGapSquared sumZ : F}
    (isFirstX : Holds terms.first_x firstX) (isFirstY : Holds terms.first_y firstY)
    (isXGap : Holds terms.x_gap xGap) (isTwiceYGap : Holds terms.twice_y_gap twiceYGap)
    (isFour : Holds terms.four_gap_squared fourGapSquared) (isSumZ : Holds terms.sum_z sumZ) :
    point.AdditionTerms.finish terms ⦃ result => ∃ sumX : F,
      sumX = twiceYGap ^ 2 - xGap * fourGapSquared - 2 * (firstX * fourGapSquared) ∧
      Holds result.x_numerator sumX ∧
      Holds result.y_numerator
        (twiceYGap * (firstX * fourGapSquared - sumX) - 2 * (firstY * (xGap * fourGapSquared))) ∧
      Holds result.z_denominator sumZ ⦄ := by
  unfold point.AdditionTerms.finish
  step with mul_holds isXGap isFour as ⟨gapCubed, isGapCubed⟩
  step with mul_holds isFirstX isFour as ⟨scaledX, isScaledX⟩
  step with square_holds isTwiceYGap as ⟨gapSquared, isGapSquared⟩
  step with sub_holds isGapSquared isGapCubed as ⟨withoutCube, isWithoutCube⟩
  step with double_holds isScaledX as ⟨twiceScaledX, isTwiceScaledX⟩
  step with sub_holds isWithoutCube isTwiceScaledX as ⟨sumX, isSumX⟩
  step with mul_holds isFirstY isGapCubed as ⟨yCube, isYCube⟩
  step with double_holds isYCube as ⟨twiceYCube, isTwiceYCube⟩
  step with sub_holds isScaledX isSumX as ⟨run, isRun⟩
  step with mul_holds isTwiceYGap isRun as ⟨rise, isRise⟩
  step with sub_holds isRise isTwiceYCube as ⟨sumY, isSumY⟩
  exact ⟨isSumX, isSumY, isSumZ⟩

end

/-! ## The short additions -/

/-- `add_unchecked` never panics. It gives `P + Q` when P and Q are neither infinity, nor equal, nor opposite,
and infinity in every other case. -/
theorem addUnchecked_spec (first second : point.JacobianPoint) (firstPoint secondPoint : CurvePoint)
    (firstStandsFor : StandsFor first firstPoint) (secondStandsFor : StandsFor second secondPoint) :
    point.JacobianPoint.add_unchecked first second ⦃ result =>
      ∃ sum, IsUncheckedSum firstPoint secondPoint sum ∧ StandsFor result sum ⦄ := by
  obtain ⟨firstXIsTight, firstYIsTight, firstZIsTight, firstIsOnCurve, isFirst⟩ := firstStandsFor
  obtain ⟨secondXIsTight, secondYIsTight, secondZIsTight, secondIsOnCurve, isSecond⟩ := secondStandsFor
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have isFirstZ := holds_self (F := F) firstZIsTight
  have isSecondZ := holds_self (F := F) secondZIsTight
  unfold point.JacobianPoint.add_unchecked
  step with fromPoints_holds (holds_self (F := F) firstXIsTight) (holds_self firstYIsTight) isFirstZ
    (holds_self secondXIsTight) (holds_self secondYIsTight) isSecondZ
    as ⟨common, isFirstZSquared, isSecondZSquared, isFirstX, isSecondX, isFirstY, isSecondY⟩
  step with sub_holds isSecondX isFirstX as ⟨xGap, isXGap⟩
  step with add_holds isFirstZ isSecondZ as ⟨zSum, isZSum⟩
  step with square_holds isZSum as ⟨zSumSquared, isZSumSquared⟩
  step with sub_holds isZSumSquared isFirstZSquared as ⟨withoutFirst, isWithoutFirst⟩
  step with sub_holds isWithoutFirst isSecondZSquared as ⟨twiceZ, isTwiceZ⟩
  step with mul_holds isTwiceZ isXGap as ⟨sumZ, isSumZ⟩
  step with sub_holds isSecondY isFirstY as ⟨yGap, isYGap⟩
  step with double_holds isYGap as ⟨twiceYGap, isTwiceYGap⟩
  step with double_holds isXGap as ⟨twiceXGap, isTwiceXGap⟩
  step with square_holds isTwiceXGap as ⟨fourGapSquared, isFour⟩
  apply WP.spec_mono (finish_holds (terms := ⟨common.first_x, common.first_y, xGap, twiceYGap, fourGapSquared, sumZ⟩)
    isFirstX isFirstY isXGap isTwiceYGap isFour isSumZ)
  rintro result ⟨_, rfl, isResultX, isResultY, isResultZ⟩
  have givesInfinity (isZero : (limbsValue (limbsOf result.z_denominator) : F) = 0) :
      StandsFor result .infinity :=
    ⟨isResultX.1, isResultY.1, isResultZ.1, trivial, (isJacobianForm_infinity_iff (F := F) _ _ _).mpr isZero⟩
  match firstPoint, secondPoint with
  | .infinity, secondPoint =>
    rw [isJacobianForm_infinity_iff (F := F)] at isFirst
    refine ⟨.infinity, ⟨by simp [HaveDifferentX], fun _ => rfl⟩, givesInfinity ?_⟩
    rw [isResultZ.2, isFirst]
    ring
  | .finite firstX firstY, .infinity =>
    rw [isJacobianForm_infinity_iff (F := F)] at isSecond
    refine ⟨.infinity, ⟨by simp [HaveDifferentX], fun _ => rfl⟩, givesInfinity ?_⟩
    rw [isResultZ.2, isSecond]
    ring
  | .finite firstX firstY, .finite secondX secondY =>
    rw [isJacobianForm_finite_iff (F := F)] at isFirst isSecond
    obtain ⟨firstIsNotInfinity, isFirstXValue, isFirstYValue⟩ := isFirst
    obtain ⟨secondIsNotInfinity, isSecondXValue, isSecondYValue⟩ := isSecond
    obtain ⟨whenDifferent, whenSame⟩ := sum_isJacobianForm (F := F) firstIsOnCurve secondIsOnCurve
      (scale := limbsValue (limbsOf first.z_denominator) * limbsValue (limbsOf second.z_denominator))
      (commonY := limbsValue (limbsOf first.y_numerator) * (limbsValue (limbsOf second.z_denominator) *
        limbsValue (limbsOf second.z_denominator) ^ 2))
      (mul_ne_zero firstIsNotInfinity secondIsNotInfinity) (by rw [isFirstXValue]; ring)
      (by rw [isFirstYValue]; ring) (by rw [isFirstXValue, isSecondXValue]; ring)
      (by rw [isFirstYValue, isSecondYValue]; ring) (by ring) isResultX.2
      (by rw [isResultY.2, isResultX.2]) (by rw [isResultZ.2]; ring)
    by_cases isSameX : firstX = secondX
    · exact ⟨.infinity, ⟨fun areDifferent => absurd isSameX areDifferent, fun _ => rfl⟩,
        isResultX.1, isResultY.1, isResultZ.1, trivial, whenSame isSameX⟩
    · exact ⟨_, ⟨fun _ => rfl, fun areNotDifferent => absurd isSameX areNotDifferent⟩,
        isResultX.1, isResultY.1, isResultZ.1, pointSum_isOnCurve firstIsOnCurve secondIsOnCurve,
        whenDifferent isSameX⟩

/-- `add_affine_unchecked` never panics. It gives `P + Q` when P is neither infinity, nor Q, nor its opposite,
and infinity in every other case. -/
theorem addAffineUnchecked_spec (first : point.JacobianPoint) (second : point.AffinePoint)
    (firstPoint secondPoint : CurvePoint) (firstStandsFor : StandsFor first firstPoint)
    (secondIsPoint : IsPoint second secondPoint) :
    point.JacobianPoint.add_affine_unchecked first second ⦃ result =>
      ∃ sum, IsUncheckedSum firstPoint secondPoint sum ∧ StandsFor result sum ⦄ := by
  obtain ⟨firstXIsTight, firstYIsTight, firstZIsTight, firstIsOnCurve, isFirst⟩ := firstStandsFor
  obtain ⟨secondXIsTight, secondYIsTight, secondIsOnCurve, isSecond⟩ := secondIsPoint
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  have isFirstX := holds_self (F := F) firstXIsTight
  have isFirstY := holds_self (F := F) firstYIsTight
  have isFirstZ := holds_self (F := F) firstZIsTight
  unfold point.JacobianPoint.add_affine_unchecked
  step with square_holds isFirstZ as ⟨zSquared, isZSquared⟩
  step with mul_holds isFirstZ isZSquared as ⟨zCubed, isZCubed⟩
  step with mul_holds (holds_self (F := F) secondXIsTight) isZSquared as ⟨commonX, isCommonX⟩
  step with sub_holds isCommonX isFirstX as ⟨xGap, isXGap⟩
  step with mul_holds (holds_self (F := F) secondYIsTight) isZCubed as ⟨commonY, isCommonY⟩
  step with sub_holds isCommonY isFirstY as ⟨yGap, isYGap⟩
  step with square_holds isXGap as ⟨gapSquared, isGapSquared⟩
  step with add_holds isFirstZ isXGap as ⟨zSum, isZSum⟩
  step with square_holds isZSum as ⟨zSumSquared, isZSumSquared⟩
  step with sub_holds isZSumSquared isZSquared as ⟨withoutZ, isWithoutZ⟩
  step with sub_holds isWithoutZ isGapSquared as ⟨sumZ, isSumZ⟩
  step with double_holds isYGap as ⟨twiceYGap, isTwiceYGap⟩
  step with mulSmall_holds 4#u64 4 isGapSquared (by decide) Nat.cast_ofNat as ⟨fourGapSquared, isFour⟩
  apply WP.spec_mono (finish_holds
    (terms := ⟨first.x_numerator, first.y_numerator, xGap, twiceYGap, fourGapSquared, sumZ⟩)
    isFirstX isFirstY isXGap isTwiceYGap isFour isSumZ)
  rintro result ⟨_, rfl, isResultX, isResultY, isResultZ⟩
  match firstPoint, secondPoint with
  | .infinity, secondPoint =>
    rw [isJacobianForm_infinity_iff (F := F)] at isFirst
    refine ⟨.infinity, ⟨by simp [HaveDifferentX], fun _ => rfl⟩, isResultX.1, isResultY.1, isResultZ.1, trivial, ?_⟩
    rw [isJacobianForm_infinity_iff (F := F), isResultZ.2, isFirst]
    ring
  | .finite firstX firstY, .infinity => exact False.elim isSecond
  | .finite firstX firstY, .finite secondX secondY =>
    rw [isJacobianForm_finite_iff (F := F)] at isFirst
    rw [isAffineForm_finite_iff (F := F)] at isSecond
    obtain ⟨firstIsNotInfinity, isFirstXValue, isFirstYValue⟩ := isFirst
    obtain ⟨whenDifferent, whenSame⟩ := sum_isJacobianForm (F := F) firstIsOnCurve secondIsOnCurve
      (scale := limbsValue (limbsOf first.z_denominator)) firstIsNotInfinity isFirstXValue isFirstYValue
      (by rw [isFirstXValue, isSecond.1]; ring) (by rw [isFirstYValue, isSecond.2]; ring)
      rfl isResultX.2 (by rw [isResultY.2, isResultX.2]) (by rw [isResultZ.2]; ring)
    by_cases isSameX : firstX = secondX
    · exact ⟨.infinity, ⟨fun areDifferent => absurd isSameX areDifferent, fun _ => rfl⟩,
        isResultX.1, isResultY.1, isResultZ.1, trivial, whenSame isSameX⟩
    · exact ⟨_, ⟨fun _ => rfl, fun areNotDifferent => absurd isSameX areNotDifferent⟩,
        isResultX.1, isResultY.1, isResultZ.1, pointSum_isOnCurve firstIsOnCurve secondIsOnCurve,
        whenDifferent isSameX⟩

/-! ## The addition of any two points -/

/-- The constant `INFINITY`. -/
@[step]
theorem infinity_spec : point.JacobianPoint.INFINITY ⦃ result => StandsFor result .infinity ⦄ := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  unfold point.JacobianPoint.INFINITY
  step with one_holds (F := F) as ⟨one, isOne⟩
  exact ⟨isOne.1, isOne.1, (zero_holds (F := F)).1, trivial,
    (isJacobianForm_infinity_iff (F := F) _ _ _).mpr zero_holds.2⟩

/-- Two values multiplied by the same scale are equal when the values are. -/
theorem scaled_eq_iff {F : Type} [Field F] {left right scale scaledLeft scaledRight : F} (isNotZero : scale ≠ 0)
    (isLeft : scaledLeft = left * scale) (isRight : scaledRight = right * scale) :
    scaledLeft = scaledRight ↔ left = right := by
  rw [isLeft, isRight, mul_left_inj' isNotZero]

/-- `add_checked` never panics, and gives `P + Q` for any two points of the curve: equal, opposite and infinity
included. -/
@[step]
theorem addChecked_spec (first second : point.JacobianPoint) (firstPoint secondPoint : CurvePoint)
    (firstStandsFor : StandsFor first firstPoint) (secondStandsFor : StandsFor second secondPoint) :
    point.JacobianPoint.add_checked first second
      ⦃ result => StandsFor result (pointSum firstPoint secondPoint) ⦄ := by
  unfold point.JacobianPoint.add_checked
  step with isInfinity_spec first firstPoint firstStandsFor as ⟨isFirstInfinity, firstAnswer⟩
  split
  case isTrue holds =>
    rw [WP.spec_ok, firstAnswer.mp holds]
    exact secondStandsFor
  case isFalse firstFails =>
  step with isInfinity_spec second secondPoint secondStandsFor as ⟨isSecondInfinity, secondAnswer⟩
  split
  case isTrue holds =>
    rw [WP.spec_ok, secondAnswer.mp holds]
    match firstPoint with
    | .infinity => exact firstStandsFor
    | .finite _ _ => exact firstStandsFor
  case isFalse secondFails =>
  match firstPoint, secondPoint with
  | .infinity, _ => exact absurd (firstAnswer.mpr rfl) firstFails
  | .finite _ _, .infinity => exact absurd (secondAnswer.mpr rfl) secondFails
  | .finite firstX firstY, .finite secondX secondY =>
    obtain ⟨F, _, _⟩ := exists_fieldOfPrime
    have ⟨firstXIsTight, firstYIsTight, firstZIsTight, firstIsOnCurve, isFirst⟩ := firstStandsFor
    have ⟨secondXIsTight, secondYIsTight, secondZIsTight, secondIsOnCurve, isSecond⟩ := secondStandsFor
    rw [isJacobianForm_finite_iff (F := F)] at isFirst isSecond
    obtain ⟨firstIsNotInfinity, isFirstXValue, isFirstYValue⟩ := isFirst
    obtain ⟨secondIsNotInfinity, isSecondXValue, isSecondYValue⟩ := isSecond
    have scaleIsNotZero := mul_ne_zero firstIsNotInfinity secondIsNotInfinity
    step with fromPoints_holds (holds_self (F := F) firstXIsTight) (holds_self firstYIsTight)
      (holds_self firstZIsTight) (holds_self secondXIsTight) (holds_self secondYIsTight) (holds_self secondZIsTight)
      as ⟨common, _, _, isCommonFirstX, isCommonSecondX, isCommonFirstY, isCommonSecondY⟩
    step with equals_holds isCommonFirstX isCommonSecondX as ⟨isSameX, sameXAnswer⟩
    have sameX : isSameX = true ↔ firstX = secondX := by
      rw [sameXAnswer, ← cast_injective (F := F) firstIsOnCurve.1 secondIsOnCurve.1]
      exact scaled_eq_iff (pow_ne_zero 2 scaleIsNotZero) (by rw [isFirstXValue]; ring) (by rw [isSecondXValue]; ring)
    split
    case isTrue holds =>
      have isX := sameX.mp holds
      subst isX
      step with equals_holds isCommonFirstY isCommonSecondY as ⟨isSameY, sameYAnswer⟩
      have sameY : isSameY = true ↔ firstY = secondY := by
        rw [sameYAnswer, ← cast_injective (F := F) firstIsOnCurve.2.1 secondIsOnCurve.2.1]
        exact scaled_eq_iff (pow_ne_zero 3 scaleIsNotZero) (by rw [isFirstYValue]; ring)
          (by rw [isSecondYValue]; ring)
      split
      case isTrue holdsToo =>
        have isY := sameY.mp holdsToo
        subst isY
        exact jacobianDouble_spec first _ firstStandsFor
      case isFalse failsToo =>
        rw [pointSum_of_sameX firstIsOnCurve secondIsOnCurve (mt sameY.mpr failsToo)]
        exact infinity_spec
    case isFalse fails =>
      apply WP.spec_mono (addUnchecked_spec first second _ _ firstStandsFor secondStandsFor)
      rintro result ⟨sum, isSum, standsFor⟩
      rwa [isSum.1 (mt sameX.mpr fails)] at standsFor

end P521Schnorr.Rust
