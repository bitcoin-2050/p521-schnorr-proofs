/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.PointsAddition

/-!
# The other functions of the points in Rust

The constants, the opposites, the comparisons and the changes of coordinates of src/point.rs, and
`curve_right_side` of src/curve.rs, as Aeneas translated them, against specification/P521Schnorr/Curve.lean.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The constants -/

/-- An element made of the bytes of a number below p. -/
theorem publishedBytes_spec (bytes : Array U8 66#usize) (number : Nat)
    (isNumber : bigEndianValue (numbersOf bytes) = number) (isBelow : number < fieldPrime) :
    field.FieldElement.from_trusted_bytes (Array.to_slice bytes)
      ⦃ element => IsTight (limbsOf element) ∧ limbsValue (limbsOf element) = number ⦄ := by
  have isShort : bigEndianValue (numbersOf bytes) < 2 ^ 521 := by
    rw [isNumber]
    exact Nat.lt_trans isBelow (by decide)
  apply WP.spec_mono (fromTrustedBytes_spec bytes isShort)
  intro element areDigits
  rw [areDigits]
  exact ⟨digitsOf_isTight isShort, (limbsValue_digitsOf isShort).trans isNumber⟩

theorem curveB_spec : curve.CURVE_B
    ⦃ element => IsTight (limbsOf element) ∧ limbsValue (limbsOf element) = curveCoefficient ⦄ := by
  unfold curve.CURVE_B
  simp only [lift, bind_ok]
  exact publishedBytes_spec _ _ (by unfold curve.CURVE_B_BYTES; decide) (by decide)

theorem generatorX_spec : curve.GENERATOR_X
    ⦃ element => IsTight (limbsOf element) ∧ limbsValue (limbsOf element) = generatorX ⦄ := by
  unfold curve.GENERATOR_X
  simp only [lift, bind_ok]
  exact publishedBytes_spec _ _ (by unfold curve.GENERATOR_X_BYTES; decide) (by decide)

theorem generatorY_spec : curve.GENERATOR_Y
    ⦃ element => IsTight (limbsOf element) ∧ limbsValue (limbsOf element) = generatorY ⦄ := by
  unfold curve.GENERATOR_Y
  simp only [lift, bind_ok]
  exact publishedBytes_spec _ _ (by unfold curve.GENERATOR_Y_BYTES; decide) (by decide)

/-- The constant `GENERATOR` is the base point G of the curve. -/
@[step]
theorem generator_spec : point.AffinePoint.GENERATOR ⦃ result => IsPoint result basePoint ⦄ := by
  unfold point.AffinePoint.GENERATOR
  step with generatorX_spec as ⟨x, xIsTight, isX⟩
  step with generatorY_spec as ⟨y, yIsTight, isY⟩
  exact ⟨xIsTight, yIsTight, basePoint_isOnCurve, congrArg (· % fieldPrime) isX, congrArg (· % fieldPrime) isY⟩

/-- `curve_right_side` never panics, and gives `x^3 - 3x + b`. -/
theorem curveRightSide_holds {F : Type} [Field F] [CharP F fieldPrime] {element : field.FieldElement} {value : F}
    (isElement : Holds element value) :
    curve.curve_right_side element ⦃ result => Holds result (value ^ 3 - 3 * value + curveCoefficient) ⦄ := by
  unfold curve.curve_right_side
  step with square_holds isElement as ⟨square, isSquare⟩
  step with mul_holds isSquare isElement as ⟨cube, isCube⟩
  step with mulSmall_holds 3#u64 3 isElement (by decide) Nat.cast_ofNat as ⟨triple, isTriple⟩
  step with sub_holds isCube isTriple as ⟨withoutB, isWithoutB⟩
  step with curveB_spec as ⟨coefficient, coefficientIsTight, isCoefficient⟩
  have isB : Holds coefficient (curveCoefficient : F) := ⟨coefficientIsTight, by rw [isCoefficient]⟩
  apply WP.spec_mono (add_holds isWithoutB isB)
  intro result isResult
  have isValue : value ^ 3 - 3 * value + curveCoefficient = value ^ 2 * value - 3 * value + curveCoefficient := by ring
  rwa [isValue]

/-! ## The points with two coordinates -/

/-- A point of the crate with two coordinates stands for a finite point of the curve, with the numbers of its
coordinates modulo p. -/
theorem isPoint_iff (affine : point.AffinePoint) (curvePoint : CurvePoint) : IsPoint affine curvePoint ↔
    IsTight (limbsOf affine.x_coordinate) ∧ IsTight (limbsOf affine.y_coordinate) ∧ IsOnCurve curvePoint ∧
      curvePoint = .finite (limbsValue (limbsOf affine.x_coordinate) % fieldPrime)
        (limbsValue (limbsOf affine.y_coordinate) % fieldPrime) := by
  match curvePoint with
  | .infinity => exact iff_of_false (fun isPoint => isPoint.2.2.2) (fun isPoint => nomatch isPoint.2.2.2)
  | .finite x y =>
    rw [IsPoint, IsAffineForm, IsCongruent, IsCongruent, CurvePoint.finite.injEq]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun isOnCurve => ?_
    rw [Nat.mod_eq_of_lt isOnCurve.1, Nat.mod_eq_of_lt isOnCurve.2.1, eq_comm (a := x), eq_comm (a := y)]

/-- The equation of the curve, in a field. -/
theorem isOnCurve_modulo_iff {F : Type} [Field F] [CharP F fieldPrime] (x y : Nat) :
    IsOnCurve (.finite (x % fieldPrime) (y % fieldPrime)) ↔ (y : F) ^ 2 = x ^ 3 - 3 * x + curveCoefficient := by
  rw [IsOnCurve, ← cast_eq_iff (F := F)]
  push_cast
  rw [cast_modulo, cast_modulo]
  constructor
  · rintro ⟨_, _, isEquation⟩
    linear_combination isEquation
  · intro isEquation
    exact ⟨Nat.mod_lt _ fieldPrime_isPrime.pos, Nat.mod_lt _ fieldPrime_isPrime.pos, by linear_combination isEquation⟩

/-- `is_on_curve` never panics on tight coordinates, and says whether they are those of a point of the curve. -/
@[step]
theorem isOnCurve_spec (affine : point.AffinePoint) (xIsTight : IsTight (limbsOf affine.x_coordinate))
    (yIsTight : IsTight (limbsOf affine.y_coordinate)) :
    point.AffinePoint.is_on_curve affine ⦃ answer => answer = true ↔ ∃ curvePoint, IsPoint affine curvePoint ⦄ := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  unfold point.AffinePoint.is_on_curve
  step with curveRightSide_holds (holds_self (F := F) xIsTight) as ⟨rightSide, isRightSide⟩
  step with square_holds (holds_self (F := F) yIsTight) as ⟨square, isSquare⟩
  apply WP.spec_mono (equals_holds isSquare isRightSide)
  intro answer isAnswer
  rw [isAnswer, ← isOnCurve_modulo_iff]
  simp only [isPoint_iff]
  constructor
  · intro isOnCurve
    exact ⟨_, xIsTight, yIsTight, isOnCurve, rfl⟩
  · rintro ⟨_, _, _, isOnCurve, rfl⟩
    exact isOnCurve

/-- `from_coordinates` never panics on tight coordinates, and gives the point exactly when it is on the curve. -/
theorem fromCoordinates_spec (x y : field.FieldElement) (xIsTight : IsTight (limbsOf x))
    (yIsTight : IsTight (limbsOf y)) :
    point.AffinePoint.from_coordinates x y ⦃ result => match result with
      | some affine => affine = ⟨x, y⟩ ∧ ∃ curvePoint, IsPoint affine curvePoint
      | none => ∀ curvePoint, ¬IsPoint ⟨x, y⟩ curvePoint ⦄ := by
  unfold point.AffinePoint.from_coordinates
  step with isOnCurve_spec ⟨x, y⟩ xIsTight yIsTight as ⟨answer, isAnswer⟩
  split
  case isTrue holds =>
    rw [WP.spec_ok]
    exact ⟨rfl, isAnswer.mp holds⟩
  case isFalse fails =>
    rw [WP.spec_ok]
    exact fun curvePoint isPoint => fails (isAnswer.mpr ⟨curvePoint, isPoint⟩)

/-- `x_coordinate` gives the coordinate as it is. -/
theorem xCoordinate_spec (affine : point.AffinePoint) :
    point.AffinePoint.impl.x_coordinate affine ⦃ x => x = affine.x_coordinate ⦄ := by
  unfold point.AffinePoint.impl.x_coordinate
  rw [WP.spec_ok]

/-- `y_coordinate` gives the coordinate as it is. -/
theorem yCoordinate_spec (affine : point.AffinePoint) :
    point.AffinePoint.impl.y_coordinate affine ⦃ y => y = affine.y_coordinate ⦄ := by
  unfold point.AffinePoint.impl.y_coordinate
  rw [WP.spec_ok]

/-- `equals` never panics, and says whether two finite points are the same. -/
theorem affineEquals_spec (left right : point.AffinePoint) (leftPoint rightPoint : CurvePoint)
    (isLeft : IsPoint left leftPoint) (isRight : IsPoint right rightPoint) :
    point.AffinePoint.equals left right ⦃ answer => answer = true ↔ leftPoint = rightPoint ⦄ := by
  rw [isPoint_iff] at isLeft isRight
  obtain ⟨leftXIsTight, leftYIsTight, _, rfl⟩ := isLeft
  obtain ⟨rightXIsTight, rightYIsTight, _, rfl⟩ := isRight
  unfold point.AffinePoint.equals
  step with equals_spec _ _ leftXIsTight rightXIsTight as ⟨isSameX, sameX⟩
  split
  case isTrue holds =>
    apply WP.spec_mono (equals_spec _ _ leftYIsTight rightYIsTight)
    intro answer isAnswer
    rw [isAnswer, CurvePoint.finite.injEq]
    exact (and_iff_right (sameX.mp holds)).symm
  case isFalse fails =>
    rw [WP.spec_ok, CurvePoint.finite.injEq]
    exact iff_of_false Bool.false_ne_true fun areSame => fails (sameX.mpr areSame.1)

/-- The same x and the opposite y are the opposite point. -/
theorem oppositeY_isPoint {affine : point.AffinePoint} {curvePoint : CurvePoint} (isPoint : IsPoint affine curvePoint) :
    field.FieldElement.negate affine.y_coordinate
      ⦃ opposite => IsPoint ⟨affine.x_coordinate, opposite⟩ (oppositePoint curvePoint) ⦄ := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨xIsTight, yIsTight, isOnCurve, isForm⟩ := isPoint
  apply WP.spec_mono (negate_holds (holds_self (F := F) yIsTight))
  intro opposite isOpposite
  refine ⟨xIsTight, isOpposite.1, oppositePoint_isOnCurve isOnCurve, ?_⟩
  match curvePoint with
  | .infinity => exact False.elim isForm
  | .finite x y =>
    simp only [oppositePoint]
    rw [isAffineForm_finite_iff (F := F)] at isForm ⊢
    refine ⟨isForm.1, ?_⟩
    rw [isOpposite.2, cast_differenceModulo, isForm.2, Nat.cast_zero, zero_sub]

/-- `negate` never panics, and gives the opposite of a finite point. -/
@[step]
theorem affineNegate_spec (affine : point.AffinePoint) (curvePoint : CurvePoint)
    (isPoint : IsPoint affine curvePoint) :
    point.AffinePoint.negate affine ⦃ result => IsPoint result (oppositePoint curvePoint) ⦄ := by
  unfold point.AffinePoint.negate
  step with oppositeY_isPoint isPoint as ⟨opposite, isOpposite⟩
  exact isOpposite

/-- `to_jacobian` never panics, and gives the same point. -/
@[step]
theorem toJacobian_spec (affine : point.AffinePoint) (curvePoint : CurvePoint)
    (isPoint : IsPoint affine curvePoint) :
    point.AffinePoint.to_jacobian affine ⦃ result => StandsFor result curvePoint ⦄ := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨xIsTight, yIsTight, isOnCurve, isForm⟩ := isPoint
  unfold point.AffinePoint.to_jacobian
  step with one_holds (F := F) as ⟨one, isOne⟩
  refine ⟨xIsTight, yIsTight, isOne.1, isOnCurve, ?_⟩
  match curvePoint with
  | .infinity => exact False.elim isForm
  | .finite x y =>
    rw [isAffineForm_finite_iff (F := F)] at isForm
    rw [isJacobianForm_finite_iff (F := F), isOne.2, one_pow, one_pow, mul_one, mul_one]
    exact ⟨one_ne_zero, isForm⟩

/-! ## The points with three coordinates -/

/-- `negate` never panics, and gives the opposite point. -/
@[step]
theorem jacobianNegate_spec (jacobian : point.JacobianPoint) (curvePoint : CurvePoint)
    (standsFor : StandsFor jacobian curvePoint) :
    point.JacobianPoint.negate jacobian ⦃ result => StandsFor result (oppositePoint curvePoint) ⦄ := by
  obtain ⟨F, _, _⟩ := exists_fieldOfPrime
  obtain ⟨xIsTight, yIsTight, zIsTight, isOnCurve, isForm⟩ := standsFor
  unfold point.JacobianPoint.negate
  step with negate_holds (holds_self (F := F) yIsTight) as ⟨opposite, isOpposite⟩
  refine ⟨xIsTight, isOpposite.1, zIsTight, oppositePoint_isOnCurve isOnCurve, ?_⟩
  match curvePoint with
  | .infinity => exact isForm
  | .finite x y =>
    simp only [oppositePoint]
    rw [isJacobianForm_finite_iff (F := F)] at isForm ⊢
    refine ⟨isForm.1, isForm.2.1, ?_⟩
    rw [isOpposite.2, cast_differenceModulo, isForm.2.2, Nat.cast_zero]
    ring

/-- `equals_affine` never panics, and says whether the two points are the same. -/
@[step]
theorem equalsAffine_spec (jacobian : point.JacobianPoint) (affine : point.AffinePoint)
    (leftPoint rightPoint : CurvePoint) (standsFor : StandsFor jacobian leftPoint)
    (isPoint : IsPoint affine rightPoint) :
    point.JacobianPoint.equals_affine jacobian affine ⦃ answer => answer = true ↔ leftPoint = rightPoint ⦄ := by
  unfold point.JacobianPoint.equals_affine
  step with isInfinity_spec jacobian leftPoint standsFor as ⟨isInfinity, infinityAnswer⟩
  obtain ⟨xIsTight, yIsTight, zIsTight, leftIsOnCurve, isLeft⟩ := standsFor
  obtain ⟨affineXIsTight, affineYIsTight, rightIsOnCurve, isRight⟩ := isPoint
  match rightPoint with
  | .infinity => exact False.elim isRight
  | .finite rightX rightY =>
  split
  case isTrue holds =>
    rw [WP.spec_ok, infinityAnswer.mp holds]
    exact iff_of_false Bool.false_ne_true nofun
  case isFalse fails =>
  match leftPoint with
  | .infinity => exact absurd (infinityAnswer.mpr rfl) fails
  | .finite leftX leftY =>
    obtain ⟨F, _, _⟩ := exists_fieldOfPrime
    rw [isJacobianForm_finite_iff (F := F)] at isLeft
    rw [isAffineForm_finite_iff (F := F)] at isRight
    step with square_holds (holds_self (F := F) zIsTight) as ⟨zSquared, isZSquared⟩
    step with mul_holds isZSquared (holds_self zIsTight) as ⟨zCubed, isZCubed⟩
    step with mul_holds (holds_self affineXIsTight) isZSquared as ⟨scaledX, isScaledX⟩
    step with equals_holds (holds_self xIsTight) isScaledX as ⟨isSameX, sameXAnswer⟩
    have sameX : isSameX = true ↔ leftX = rightX := by
      rw [sameXAnswer, ← cast_injective (F := F) leftIsOnCurve.1 rightIsOnCurve.1]
      exact scaled_eq_iff (pow_ne_zero 2 isLeft.1) isLeft.2.1 (by rw [isRight.1])
    rw [CurvePoint.finite.injEq]
    split
    case isTrue holds =>
      step with mul_holds (holds_self affineYIsTight) isZCubed as ⟨scaledY, isScaledY⟩
      apply WP.spec_mono (equals_holds (holds_self yIsTight) isScaledY)
      intro answer isAnswer
      rw [isAnswer, and_iff_right (sameX.mp holds), ← cast_injective (F := F) leftIsOnCurve.2.1 rightIsOnCurve.2.1]
      exact scaled_eq_iff (pow_ne_zero 3 isLeft.1) isLeft.2.2 (by rw [isRight.2]; ring)
    case isFalse failsX =>
      rw [WP.spec_ok]
      exact iff_of_false Bool.false_ne_true fun areSame => failsX (sameX.mpr areSame.1)

/-- `equals` never panics, and says whether two points are the same and not infinity. -/
theorem jacobianEquals_spec (left right : point.JacobianPoint) (leftPoint rightPoint : CurvePoint)
    (leftStandsFor : StandsFor left leftPoint) (rightStandsFor : StandsFor right rightPoint) :
    point.JacobianPoint.equals left right
      ⦃ answer => answer = true ↔ leftPoint = rightPoint ∧ leftPoint ≠ .infinity ⦄ := by
  unfold point.JacobianPoint.equals
  step with isInfinity_spec left leftPoint leftStandsFor as ⟨isLeftInfinity, leftAnswer⟩
  split
  case isTrue holds =>
    rw [WP.spec_ok]
    exact iff_of_false Bool.false_ne_true fun areSame => areSame.2 (leftAnswer.mp holds)
  case isFalse leftFails =>
  step with isInfinity_spec right rightPoint rightStandsFor as ⟨isRightInfinity, rightAnswer⟩
  split
  case isTrue holds =>
    rw [WP.spec_ok]
    exact iff_of_false Bool.false_ne_true fun areSame => areSame.2 (areSame.1.trans (rightAnswer.mp holds))
  case isFalse rightFails =>
  match leftPoint, rightPoint with
  | .infinity, _ => exact absurd (leftAnswer.mpr rfl) leftFails
  | .finite _ _, .infinity => exact absurd (rightAnswer.mpr rfl) rightFails
  | .finite leftX leftY, .finite rightX rightY =>
    obtain ⟨F, _, _⟩ := exists_fieldOfPrime
    obtain ⟨leftXIsTight, leftYIsTight, leftZIsTight, leftIsOnCurve, isLeft⟩ := leftStandsFor
    obtain ⟨rightXIsTight, rightYIsTight, rightZIsTight, rightIsOnCurve, isRight⟩ := rightStandsFor
    rw [isJacobianForm_finite_iff (F := F)] at isLeft isRight
    have scaleIsNotZero := mul_ne_zero isLeft.1 isRight.1
    step with fromPoints_holds (holds_self (F := F) leftXIsTight) (holds_self leftYIsTight)
      (holds_self leftZIsTight) (holds_self rightXIsTight) (holds_self rightYIsTight) (holds_self rightZIsTight)
      as ⟨common, _, _, isCommonFirstX, isCommonSecondX, isCommonFirstY, isCommonSecondY⟩
    step with equals_holds isCommonFirstX isCommonSecondX as ⟨isSameX, sameXAnswer⟩
    have sameX : isSameX = true ↔ leftX = rightX := by
      rw [sameXAnswer, ← cast_injective (F := F) leftIsOnCurve.1 rightIsOnCurve.1]
      exact scaled_eq_iff (pow_ne_zero 2 scaleIsNotZero) (by rw [isLeft.2.1]; ring) (by rw [isRight.2.1]; ring)
    rw [CurvePoint.finite.injEq, and_iff_left (nofun : CurvePoint.finite leftX leftY ≠ .infinity)]
    split
    case isTrue holds =>
      apply WP.spec_mono (equals_holds isCommonFirstY isCommonSecondY)
      intro answer isAnswer
      rw [isAnswer, and_iff_right (sameX.mp holds), ← cast_injective (F := F) leftIsOnCurve.2.1 rightIsOnCurve.2.1]
      exact scaled_eq_iff (pow_ne_zero 3 scaleIsNotZero) (by rw [isLeft.2.2]; ring) (by rw [isRight.2.2]; ring)
    case isFalse failsX =>
      rw [WP.spec_ok]
      exact iff_of_false Bool.false_ne_true fun areSame => failsX (sameX.mpr areSame.1)

/-- `to_affine` never panics. It gives the two coordinates of a finite point, and nothing for infinity. -/
theorem toAffine_spec (jacobian : point.JacobianPoint) (curvePoint : CurvePoint)
    (standsFor : StandsFor jacobian curvePoint) :
    point.JacobianPoint.to_affine jacobian ⦃ result => match result with
      | some affine => IsPoint affine curvePoint
      | none => curvePoint = .infinity ⦄ := by
  unfold point.JacobianPoint.to_affine
  step with isInfinity_spec jacobian curvePoint standsFor as ⟨isInfinity, infinityAnswer⟩
  split
  case isTrue holds =>
    rw [WP.spec_ok]
    exact infinityAnswer.mp holds
  case isFalse fails =>
  match curvePoint with
  | .infinity => exact absurd (infinityAnswer.mpr rfl) fails
  | .finite x y =>
    obtain ⟨F, _, _⟩ := exists_fieldOfPrime
    obtain ⟨xIsTight, yIsTight, zIsTight, isOnCurve, isForm⟩ := standsFor
    rw [isJacobianForm_finite_iff (F := F)] at isForm
    obtain ⟨isNotInfinity, isX, isY⟩ := isForm
    step with invert_holds (holds_self (F := F) zIsTight) as ⟨inverse, isInverse⟩
    step with square_holds isInverse as ⟨inverseSquared, isInverseSquared⟩
    step with mul_holds isInverseSquared isInverse as ⟨inverseCubed, isInverseCubed⟩
    step with mul_holds (holds_self (F := F) xIsTight) isInverseSquared as ⟨affineX, isAffineX⟩
    step with mul_holds (holds_self (F := F) yIsTight) isInverseCubed as ⟨affineY, isAffineY⟩
    refine ⟨isAffineX.1, isAffineY.1, isOnCurve, (isAffineForm_finite_iff (F := F) _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [isAffineX.2, isX]
      field_simp
    · rw [isAffineY.2, isY]
      field_simp

end P521Schnorr.Rust
