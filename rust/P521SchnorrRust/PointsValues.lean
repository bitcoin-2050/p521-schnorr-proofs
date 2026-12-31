/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Field
public import P521SchnorrRust.PointsFormulas

/-!
# The functions of the field in Rust, said in a field of characteristic p

A formula of points chains ten or twenty functions of the field. Here each of them takes and gives tight
elements that hold a value of the field, so that a chain of them holds the formula itself.
-/

@[expose] public section

namespace P521Schnorr.Rust

variable {F : Type} [Field F] [CharP F fieldPrime]

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The element is tight, and the number of its limbs is this value modulo p. -/
def Holds (element : field.FieldElement) (value : F) : Prop :=
  IsTight (limbsOf element) ∧ (limbsValue (limbsOf element) : F) = value

omit [CharP F fieldPrime] in
theorem holds_self {element : field.FieldElement} (isTight : IsTight (limbsOf element)) :
    Holds element (limbsValue (limbsOf element) : F) := ⟨isTight, rfl⟩

theorem add_holds {left right : field.FieldElement} {leftValue rightValue : F}
    (isLeft : Holds left leftValue) (isRight : Holds right rightValue) :
    field.FieldElement.add left right ⦃ result => Holds result (leftValue + rightValue) ⦄ := by
  apply WP.spec_mono (add_spec left right isLeft.1 isRight.1)
  intro result isSum
  refine ⟨isSum.1, ?_⟩
  rw [(cast_eq_iff (F := F) _ _).mpr isSum.2, Nat.cast_add, isLeft.2, isRight.2]

theorem sub_holds {left right : field.FieldElement} {leftValue rightValue : F}
    (isLeft : Holds left leftValue) (isRight : Holds right rightValue) :
    field.FieldElement.sub left right ⦃ result => Holds result (leftValue - rightValue) ⦄ := by
  apply WP.spec_mono (sub_spec left right isLeft.1 isRight.1)
  intro result isDifference
  refine ⟨isDifference.1, ?_⟩
  have isSum := (cast_eq_iff (F := F) _ _).mpr isDifference.2
  rw [Nat.cast_add, isLeft.2, isRight.2] at isSum
  exact eq_sub_of_add_eq isSum

theorem negate_holds {element : field.FieldElement} {value : F} (isElement : Holds element value) :
    field.FieldElement.negate element ⦃ result => Holds result (-value) ⦄ := by
  apply WP.spec_mono (negate_spec element isElement.1)
  intro result isDifference
  refine ⟨isDifference.1, ?_⟩
  have isSum := (cast_eq_iff (F := F) _ _).mpr isDifference.2
  have isZero : limbsValue (List.replicate 9 0) = 0 := by decide
  rw [Nat.cast_add, isElement.2, isZero, Nat.cast_zero] at isSum
  exact eq_neg_of_add_eq_zero_left isSum

theorem double_holds {element : field.FieldElement} {value : F} (isElement : Holds element value) :
    field.FieldElement.double element ⦃ result => Holds result (2 * value) ⦄ := by
  apply WP.spec_mono (double_spec element isElement.1)
  intro result isMultiple
  refine ⟨isMultiple.1, ?_⟩
  rw [(cast_eq_iff (F := F) _ _).mpr isMultiple.2, Nat.cast_mul, isElement.2, Nat.cast_ofNat]

theorem mulSmall_holds {element : field.FieldElement} {value : F} (factor : U64) (factorValue : F)
    (isElement : Holds element value) (isSmall : factor.val ≤ 16) (isFactor : (factor.val : F) = factorValue) :
    field.FieldElement.mul_small element factor ⦃ result => Holds result (factorValue * value) ⦄ := by
  apply WP.spec_mono (mulSmall_spec element factor isElement.1 isSmall)
  intro result isMultiple
  refine ⟨isMultiple.1, ?_⟩
  rw [(cast_eq_iff (F := F) _ _).mpr isMultiple.2, Nat.cast_mul, isElement.2, isFactor]

theorem mul_holds {left right : field.FieldElement} {leftValue rightValue : F}
    (isLeft : Holds left leftValue) (isRight : Holds right rightValue) :
    field.FieldElement.mul left right ⦃ result => Holds result (leftValue * rightValue) ⦄ := by
  apply WP.spec_mono (mul_spec left right isLeft.1 isRight.1)
  intro result isProduct
  refine ⟨isProduct.1, ?_⟩
  rw [(cast_eq_iff (F := F) _ _).mpr isProduct.2, Nat.cast_mul, isLeft.2, isRight.2]

theorem square_holds {element : field.FieldElement} {value : F} (isElement : Holds element value) :
    field.FieldElement.square element ⦃ result => Holds result (value ^ 2) ⦄ := by
  apply WP.spec_mono (square_spec element isElement.1)
  intro result isPower
  refine ⟨isPower.1, ?_⟩
  rw [(cast_eq_iff (F := F) _ _).mpr isPower.2, Nat.cast_pow, isElement.2]

theorem invert_holds {element : field.FieldElement} {value : F} (isElement : Holds element value) :
    field.FieldElement.invert element ⦃ result => Holds result value⁻¹ ⦄ := by
  apply WP.spec_mono (invert_spec element isElement.1)
  intro result isInverse
  refine ⟨isInverse.1.1, ?_⟩
  rw [(cast_eq_iff (F := F) _ _).mpr isInverse.1.2, Nat.cast_pow, ← isElement.2, cast_power_eq_inverse]

theorem isZero_holds {element : field.FieldElement} {value : F} (isElement : Holds element value) :
    field.FieldElement.is_zero element ⦃ answer => answer = true ↔ value = 0 ⦄ := by
  apply WP.spec_mono (isZero_spec element isElement.1)
  intro answer isAnswer
  rw [isAnswer, ← cast_eq_iff (F := F), isElement.2, Nat.cast_zero]

theorem equals_holds {left right : field.FieldElement} {leftValue rightValue : F}
    (isLeft : Holds left leftValue) (isRight : Holds right rightValue) :
    field.FieldElement.equals left right ⦃ answer => answer = true ↔ leftValue = rightValue ⦄ := by
  apply WP.spec_mono (equals_spec left right isLeft.1 isRight.1)
  intro answer isAnswer
  rw [isAnswer, ← cast_eq_iff (F := F), isLeft.2, isRight.2]

omit [CharP F fieldPrime] in
theorem one_holds : field.FieldElement.ONE ⦃ element => Holds element (1 : F) ⦄ := by
  apply WP.spec_mono one_spec
  intro element ⟨isTight, isOne⟩
  exact ⟨isTight, by rw [isOne, Nat.cast_one]⟩

omit [CharP F fieldPrime] in
theorem zero_holds : Holds field.FieldElement.ZERO (0 : F) := by
  rw [Holds, limbsOf_zero]
  exact ⟨by rw [IsTight]; decide, by rw [(by decide : limbsValue (List.replicate 9 0) = 0), Nat.cast_zero]⟩

/-! ## The points of the crate, and the points of the curve -/

/-- The three coordinates are tight, and stand for a point of the curve. -/
def StandsFor (jacobian : point.JacobianPoint) (curvePoint : CurvePoint) : Prop :=
  IsTight (limbsOf jacobian.x_numerator) ∧ IsTight (limbsOf jacobian.y_numerator) ∧
    IsTight (limbsOf jacobian.z_denominator) ∧ IsOnCurve curvePoint ∧
    IsJacobianForm (limbsValue (limbsOf jacobian.x_numerator)) (limbsValue (limbsOf jacobian.y_numerator))
      (limbsValue (limbsOf jacobian.z_denominator)) curvePoint

/-- The two coordinates are tight, and are those of a point of the curve. -/
def IsPoint (affine : point.AffinePoint) (curvePoint : CurvePoint) : Prop :=
  IsTight (limbsOf affine.x_coordinate) ∧ IsTight (limbsOf affine.y_coordinate) ∧ IsOnCurve curvePoint ∧
    IsAffineForm (limbsValue (limbsOf affine.x_coordinate)) (limbsValue (limbsOf affine.y_coordinate)) curvePoint

end P521Schnorr.Rust
