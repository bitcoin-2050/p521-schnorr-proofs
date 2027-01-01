# 3. Points of the curve

A public key is a point, and so is half of a signature. A point is two numbers x and y with y² = x³ - 3x + b modulo p, or the point at infinity, which is the zero of the addition. Adding points has special cases: two equal points, two opposite points, infinity. A formula can be right everywhere else and wrong there, and a forger would look for such a case.

The code keeps three numbers X, Y, Z instead of two, so that an addition needs no inverse. These are the Jacobian coordinates: x = X / Z², y = Y / Z³, and Z = 0 is infinity.

## The mathematics

The addition is written in [Curve.lean](../specification/P521Schnorr/Curve.lean) with whole numbers. Lean proves that it is the one of Mathlib, its library of mathematics, for the same curve.

| What is proved | In Lean |
| --- | --- |
| Two different points are different in Mathlib too | `CurvePoint`<br>[groupPoint_injective](../rust/P521SchnorrRust/PointsGroup.lean#L24) |
| Every point of Mathlib is one of them | `CurvePoint`<br>[groupPoint_surjective](../rust/P521SchnorrRust/PointsGroup.lean#L36) |
| The sum of two points is the sum of the group, in every case | `pointSum`<br>[groupPoint_pointSum](../rust/P521SchnorrRust/PointsGroup.lean#L145) |
| The opposite is the opposite of the group | `oppositePoint`<br>[groupPoint_oppositePoint](../rust/P521SchnorrRust/PointsGroup.lean#L62) |
| The multiple is the multiple of the group | `pointMultiple`<br>[groupPoint_pointMultiple](../rust/P521SchnorrRust/PointsGroup.lean#L160) |
| The base point G has the order n | `basePoint`<br>[addOrderOf_basePoint](../rust/P521SchnorrRust/PointsOrder.lean#L222) |
| The curve has n points, neither more nor less | `CurvePoint`<br>[card_points](../rust/P521SchnorrRust/PointsOrder.lean#L256) |

## The code

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| P + P, for every point | `JacobianPoint::double`<br>[jacobianDouble_spec](../rust/P521SchnorrRust/PointsAddition.lean#L23) | `p521_jacobian_double`<br>[body_jacobian_double](../c/proofs/PointDouble.v#L15) |
| P + Q, for any two points | `JacobianPoint::add_checked`<br>[addChecked_spec](../rust/P521SchnorrRust/PointsAddition.lean#L261) | `p521_jacobian_add_checked`<br>[body_jacobian_add_checked](../c/proofs/PointAddition.v#L228) |
| The same, when Q is given by x and y alone | | `p521_jacobian_add_affine_checked`<br>[body_jacobian_add_affine_checked](../c/proofs/PointAddition.v#L334) |
| P + Q, the fast way | `JacobianPoint::add_unchecked`<br>[addUnchecked_spec](../rust/P521SchnorrRust/PointsAddition.lean#L129) | `p521_jacobian_add_unchecked`<br>[body_jacobian_add_unchecked](../c/proofs/PointAddition.v#L158) |
| The same, when Q is given by x and y alone | `JacobianPoint::add_affine_unchecked`<br>[addAffineUnchecked_spec](../rust/P521SchnorrRust/PointsAddition.lean#L190) | `p521_jacobian_add_affine_unchecked`<br>[body_jacobian_add_affine_unchecked](../c/proofs/PointAddition.v#L103) |
| The first and the last steps of these sums | | `p521_bring_to_common_denominator`<br>[body_bring_to_common_denominator](../c/proofs/PointAddition.v#L34)<br>`p521_finish_addition`<br>[body_finish_addition](../c/proofs/PointAddition.v#L66) |
| The opposite point | `JacobianPoint::negate`<br>[jacobianNegate_spec](../rust/P521SchnorrRust/PointsConversions.lean#L221)<br>`AffinePoint::negate`<br>[affineNegate_spec](../rust/P521SchnorrRust/PointsConversions.lean#L193) | `p521_jacobian_negate`<br>[body_jacobian_negate](../c/proofs/PointCopies.v#L105)<br>`p521_affine_negate`<br>[body_affine_negate](../c/proofs/PointCopies.v#L85) |
| Is it infinity? | `JacobianPoint::is_infinity`<br>[isInfinity_spec](../rust/P521SchnorrRust/PointsAddition.lean#L62) | `p521_jacobian_is_infinity`<br>[body_jacobian_is_infinity](../c/proofs/PointQuestions.v#L29) |
| Are two points the same? | `JacobianPoint::equals_affine`<br>[equalsAffine_spec](../rust/P521SchnorrRust/PointsConversions.lean#L240)<br>`AffinePoint::equals`<br>[affineEquals_spec](../rust/P521SchnorrRust/PointsConversions.lean#L156) | `p521_jacobian_equals_affine`<br>[body_jacobian_equals_affine](../c/proofs/PointQuestions.v#L57) |
| Are they the same, and not infinity? | `JacobianPoint::equals`<br>[jacobianEquals_spec](../rust/P521SchnorrRust/PointsConversions.lean#L282) | `p521_jacobian_equals`<br>[body_jacobian_equals](../c/proofs/PointAddition.v#L299) |
| The same point with three numbers | `AffinePoint::to_jacobian`<br>[toJacobian_spec](../rust/P521SchnorrRust/PointsConversions.lean#L202) | `p521_affine_to_jacobian`<br>[body_affine_to_jacobian](../c/proofs/PointCopies.v#L72) |
| The same point with two numbers, and nothing for infinity | `JacobianPoint::to_affine`<br>[toAffine_spec](../rust/P521SchnorrRust/PointsConversions.lean#L327) | |
| The point with this x and this parity of y, or nothing when there is none | `AffinePoint::from_x_and_parity`<br>[fromXAndParity_spec](../rust/P521SchnorrRust/PointsReading.lean#L29) | `p521_affine_from_x_and_parity`<br>[body_affine_from_x_and_parity](../c/proofs/PointQuestions.v#L155) |
| Are two numbers a point of the curve? | `AffinePoint::is_on_curve`<br>[isOnCurve_spec](../rust/P521SchnorrRust/PointsConversions.lean#L110) | `p521_affine_is_on_curve`<br>[body_affine_is_on_curve](../c/proofs/PointQuestions.v#L42) |
| x³ - 3x + b | | `p521_curve_right_side`<br>[body_curve_right_side](../c/proofs/PointQuestions.v#L15) |
| The point of two numbers, or nothing if it is not on the curve | `AffinePoint::from_coordinates`<br>[fromCoordinates_spec](../rust/P521SchnorrRust/PointsConversions.lean#L128) | |
| x and y as they are | `AffinePoint::x_coordinate`<br>[xCoordinate_spec](../rust/P521SchnorrRust/PointsConversions.lean#L144)<br>`AffinePoint::y_coordinate`<br>[yCoordinate_spec](../rust/P521SchnorrRust/PointsConversions.lean#L150) | |
| The base point G, and infinity | `AffinePoint::GENERATOR`<br>[generator_spec](../rust/P521SchnorrRust/PointsConversions.lean#L59)<br>`JacobianPoint::INFINITY`<br>[infinity_spec](../rust/P521SchnorrRust/PointsAddition.lean#L245) | `p521_affine_generator`<br>[body_affine_generator](../c/proofs/PointCopies.v#L50)<br>`p521_jacobian_infinity`<br>[body_jacobian_infinity](../c/proofs/PointCopies.v#L61) |
| The same point, copied | | `p521_affine_copy`<br>[body_affine_copy](../c/proofs/PointCopies.v#L15)<br>`p521_jacobian_copy`<br>[body_jacobian_copy](../c/proofs/PointCopies.v#L31) |
| The constants written in the C source are 1, b and G | | [curve_constants_hold_what_the_specification_says](../c/proofs/PointConstants.v#L26) |
| These constants are variables of the library, declared read-only | | [curve_constants_are_variables_of_the_program](../c/proofs/PointConstants.v#L17) |

## Exactly what they say

- **Every point.** The theorems hold for any points of the curve, in the form that the code keeps. They cover every function of `src/point.rs` and of `src/point.h`.
- **The fast additions** are right when both points are finite and have a different x. In every other case they answer infinity. So a caller that ends on a finite point knows that the sum is right.
- **In Rust**, the functions never panic.
- **In C**, each function computes a formula, and [the last page](8-one-specification.md) proves that this formula is the addition above. The result may be written over an operand, and one operand may be given twice: `p521_jacobian_add_checked` even copies a point onto itself, when it adds infinity to it. The functions read and write only the memory they were given, and do nothing undefined.
- **n points.** The kernel computes that n times G is infinity, and that no point has y = 0. Since n is prime, every point but infinity has the order n.

---

[← Numbers modulo n](2-numbers-modulo-n.md) · [All the blocks](../README.md#what-is-proved) · [Reading a key and a signature →](4-reading.md)
