/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Arithmetic

/-!
# The points of secp521r1 and their addition

What the points of the two libraries must compute, with whole numbers only: a point is infinity, or two
numbers x and y below p with `y^2 = x^3 - 3x + b` modulo p. The addition is the one of SEC 1 v2.0 (Certicom
Research, 2009), section 2.2.1, and the numbers are those of SEC 2 v2.0 (Certicom Research, 2010), section
2.6.1.

It imports nothing but the arithmetic modulo p, so that another prover can read these statements without a
library. That this addition is a group law is proved apart, in `rust/P521SchnorrRust/PointsGroup.lean`.
-/

@[expose] public section

namespace P521Schnorr

/-- The coefficient b of the curve `y^2 = x^3 - 3x + b`. -/
def curveCoefficient : Nat :=
  0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

/-- The x coordinate of the base point G. -/
def generatorX : Nat :=
  0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66

/-- The y coordinate of the base point G. -/
def generatorY : Nat :=
  0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650

/-- A point: infinity, or its two coordinates. -/
inductive CurvePoint where
  | infinity
  | finite (x y : Nat)

/-- The point is one of the curve, and its coordinates are written in the only reduced way. The equation is
`y^2 = x^3 - 3x + b`, said without a negative number. -/
def IsOnCurve : CurvePoint → Prop
  | .infinity => True
  | .finite x y => x < fieldPrime ∧ y < fieldPrime ∧
      IsCongruent fieldPrime (y ^ 2 + 3 * x) (x ^ 3 + curveCoefficient)

/-- The base point G. -/
def basePoint : CurvePoint := .finite generatorX generatorY

/-! ## The addition -/

/-- `left - right` modulo p, below p. -/
def differenceModulo (left right : Nat) : Nat := (left + (fieldPrime - right % fieldPrime)) % fieldPrime

/-- `numerator / denominator` modulo p, below p: the power p - 2 is the inverse. -/
def quotientModulo (numerator denominator : Nat) : Nat :=
  numerator * denominator ^ inverseExponent % fieldPrime

/-- The opposite of the third point of the curve on the line of this slope through two points. -/
def sumOnLine (slope firstX firstY secondX : Nat) : CurvePoint :=
  let sumX := differenceModulo (slope ^ 2) (firstX + secondX)
  .finite sumX (differenceModulo (slope * differenceModulo firstX sumX) firstY)

/-- The opposite point: the same x, and the opposite y. -/
def oppositePoint : CurvePoint → CurvePoint
  | .infinity => .infinity
  | .finite x y => .finite x (differenceModulo 0 y)

/-- `P + Q`. Infinity is the neutral element, two opposite points give infinity, a point added to itself takes
the slope of the tangent, and two points of different x the slope of the line that joins them. -/
def pointSum : CurvePoint → CurvePoint → CurvePoint
  | .infinity, right => right
  | left, .infinity => left
  | .finite firstX firstY, .finite secondX secondY =>
      if firstX = secondX then
        if (firstY + secondY) % fieldPrime = 0 then .infinity
        else sumOnLine (quotientModulo (differenceModulo (3 * firstX ^ 2) 3) (2 * firstY)) firstX firstY secondX
      else
        sumOnLine (quotientModulo (differenceModulo secondY firstY) (differenceModulo secondX firstX))
          firstX firstY secondX

/-- `count P`: P added to itself, one time after the other. -/
def pointMultiple : Nat → CurvePoint → CurvePoint
  | 0, _ => .infinity
  | count + 1, point => pointSum (pointMultiple count point) point

/-! ## The numbers that stand for a point -/

/-- Three numbers stand for a point when they are `(x Z^2, y Z^3, Z)` modulo p with Z not zero, or for
infinity when Z is zero, whatever the two others are. -/
def IsJacobianForm (xNumerator yNumerator zDenominator : Nat) : CurvePoint → Prop
  | .infinity => IsCongruent fieldPrime zDenominator 0
  | .finite x y => ¬IsCongruent fieldPrime zDenominator 0 ∧
      IsCongruent fieldPrime xNumerator (x * zDenominator ^ 2) ∧
      IsCongruent fieldPrime yNumerator (y * zDenominator ^ 3)

/-- Two numbers are the coordinates of a point modulo p. Infinity has none. -/
def IsAffineForm (xCoordinate yCoordinate : Nat) : CurvePoint → Prop
  | .infinity => False
  | .finite x y => IsCongruent fieldPrime xCoordinate x ∧ IsCongruent fieldPrime yCoordinate y

/-- Two points that the short formulas of the addition can add: neither is infinity, and they are neither
equal nor opposite. -/
def HaveDifferentX : CurvePoint → CurvePoint → Prop
  | .finite firstX _, .finite secondX _ => firstX ≠ secondX
  | _, _ => False

/-- What the short formulas of the addition give: the sum when they can add the two points, and infinity in
every other case, where infinity can be wrong. -/
def IsUncheckedSum (first second result : CurvePoint) : Prop :=
  (HaveDifferentX first second → result = pointSum first second) ∧
    (¬HaveDifferentX first second → result = .infinity)

/-! ## Checks of this file -/

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-- G is on the curve. -/
theorem basePoint_isOnCurve : IsOnCurve basePoint := by
  unfold basePoint IsOnCurve IsCongruent
  decide

end P521Schnorr
