/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.OrderPrime
public import P521SchnorrRust.PointsGroup
public import P521SchnorrRust.PointsNumbers
public import P521SchnorrRust.PointsParity

/-!
# The curve has n points

The base point G has the order n: the kernel computes `n G`, and n is prime. So n divides the number of points,
which is at most `2p + 1` since each x has two points at most: there are n points, or 2n. With 2n there would be a
point of order 2, whose y is zero and whose x is a root of `x^3 - 3x + b`: there is none. So there are n points, and
every point but infinity has the order n. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-! ## The multiples add up -/

theorem pointMultiple_add (first second : Nat) {point : CurvePoint} (isOnCurve : IsOnCurve point) :
    pointMultiple (first + second) point = pointSum (pointMultiple first point) (pointMultiple second point) := by
  have firstIsOnCurve := pointMultiple_isOnCurve first isOnCurve
  have secondIsOnCurve := pointMultiple_isOnCurve second isOnCurve
  refine groupPoint_injective (pointMultiple_isOnCurve _ isOnCurve)
    (pointSum_isOnCurve firstIsOnCurve secondIsOnCurve) ?_
  rw [groupPoint_pointSum firstIsOnCurve secondIsOnCurve, groupPoint_pointMultiple _ isOnCurve,
    groupPoint_pointMultiple _ isOnCurve, groupPoint_pointMultiple _ isOnCurve, add_nsmul]

theorem pointMultiple_mul (first second : Nat) {point : CurvePoint} (isOnCurve : IsOnCurve point) :
    pointMultiple first (pointMultiple second point) = pointMultiple (first * second) point := by
  have secondIsOnCurve := pointMultiple_isOnCurve second isOnCurve
  refine groupPoint_injective (pointMultiple_isOnCurve _ secondIsOnCurve) (pointMultiple_isOnCurve _ isOnCurve) ?_
  rw [groupPoint_pointMultiple _ secondIsOnCurve, groupPoint_pointMultiple _ isOnCurve,
    groupPoint_pointMultiple _ isOnCurve, mul_nsmul']

theorem pointMultiple_one (point : CurvePoint) : pointMultiple 1 point = point := by
  cases point <;> rfl

/-- A multiple of a finite point, from the highest of its bits: the kernel computes it. -/
def multipleNumbers (x y : Nat) : Nat → Nat → PointNumbers
  | 0, _ => (1, 1, 0)
  | bitCount + 1, count =>
      let doubled := doubledNumbers (multipleNumbers x y bitCount (count / 2))
      if count % 2 = 1 then addedNumbers doubled x y else doubled

theorem multipleNumbers_standFor {x y : Nat} (isOnCurve : IsOnCurve (.finite x y)) (bitCount count : Nat)
    (isShort : count < 2 ^ bitCount) :
    NumbersStandFor (multipleNumbers x y bitCount count) (pointMultiple count (.finite x y)) := by
  induction bitCount generalizing count with
  | zero =>
    have isZero : count = 0 := by omega
    subst isZero
    exact rfl
  | succ bitCount isInduction =>
    have isDoubled := doubledNumbers_standFor (isInduction (count / 2) (by omega))
      (pointMultiple_isOnCurve _ isOnCurve)
    rw [← pointMultiple_add _ _ isOnCurve] at isDoubled
    simp only [multipleNumbers]
    split
    case isTrue isOdd =>
      have isAdded := addedNumbers_standFor isDoubled (pointMultiple_isOnCurve _ isOnCurve) isOnCurve
      have isCount : count / 2 + count / 2 + 1 = count := by omega
      change NumbersStandFor _ (pointMultiple (count / 2 + count / 2 + 1) (.finite x y)) at isAdded
      rwa [isCount] at isAdded
    case isFalse isEven =>
      have isCount : count / 2 + count / 2 = count := by omega
      rwa [isCount] at isDoubled

/-- A multiple whose Z is computed to be zero is infinity. -/
theorem pointMultiple_eq_infinity {x y : Nat} (isOnCurve : IsOnCurve (.finite x y)) (bitCount count : Nat)
    (isShort : count < 2 ^ bitCount) (isZero : (multipleNumbers x y bitCount count).2.2 % fieldPrime = 0) :
    pointMultiple count (.finite x y) = .infinity := by
  have standFor := multipleNumbers_standFor isOnCurve bitCount count isShort
  match isPoint : pointMultiple count (.finite x y) with
  | .infinity => rfl
  | .finite _ _ =>
    rw [isPoint] at standFor
    exact absurd isZero standFor.1

-- A multiple by n is never unfolded, one addition after the other.
attribute [local irreducible] pointMultiple

/-- `n G` is infinity. -/
theorem order_basePoint : pointMultiple groupOrder basePoint = .infinity :=
  pointMultiple_eq_infinity basePoint_isOnCurve 521 groupOrder (by decide) (by decide +kernel)

/-! ## No point has y = 0 -/

/-- `p - b`: the square of a rest is written without a negative number. -/
def oppositeCoefficient : Nat := fieldPrime - curveCoefficient

/-- A polynomial of degree 2 stands for its square modulo `x^3 - 3x + b`. -/
def squaredRest (rest : Nat × Nat × Nat) : Nat × Nat × Nat :=
  ((rest.1 * rest.1 + 2 * oppositeCoefficient * rest.2.1 * rest.2.2) % fieldPrime,
    (2 * rest.1 * rest.2.1 + 6 * rest.2.1 * rest.2.2 + oppositeCoefficient * rest.2.2 * rest.2.2) % fieldPrime,
    (2 * rest.1 * rest.2.2 + rest.2.1 * rest.2.1 + 3 * rest.2.2 * rest.2.2) % fieldPrime)

def repeatedSquares : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, rest => rest
  | count + 1, rest => repeatedSquares count (squaredRest rest)

section
variable {F : Type} [Field F] [CharP F fieldPrime]

/-- The value of a polynomial of degree 2. -/
def restValue (rest : Nat × Nat × Nat) (root : F) : F := rest.1 + rest.2.1 * root + rest.2.2 * root ^ 2

theorem cast_oppositeCoefficient : (oppositeCoefficient : F) = -curveCoefficient := by
  rw [oppositeCoefficient, Nat.cast_sub (by decide), CharP.cast_eq_zero F fieldPrime, zero_sub]

theorem restValue_squaredRest {root : F} (isRoot : root ^ 3 - 3 * root + curveCoefficient = 0)
    (rest : Nat × Nat × Nat) : restValue (squaredRest rest) root = restValue rest root ^ 2 := by
  simp only [restValue, squaredRest, cast_modulo, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    cast_oppositeCoefficient]
  linear_combination -(2 * (rest.2.1 : F) * rest.2.2 + rest.2.2 ^ 2 * root) * isRoot

theorem restValue_repeatedSquares {root : F} (isRoot : root ^ 3 - 3 * root + curveCoefficient = 0) (count : Nat)
    (rest : Nat × Nat × Nat) : restValue (repeatedSquares count rest) root = restValue rest root ^ 2 ^ count := by
  induction count generalizing rest with
  | zero => rw [repeatedSquares, Nat.pow_zero, pow_one]
  | succ count isInduction =>
    rw [repeatedSquares, isInduction, restValue_squaredRest isRoot, ← pow_mul, Nat.pow_succ']

end

/-- `x^(p + 1)` modulo `x^3 - 3x + b`, by 521 squares. -/
def powerRest : Nat × Nat × Nat := (
  0x00b9194b6bf8e9a6bb9b3b0562148b7aba2be25ca8061d0e718033cef433f6bc39d2f315ba2d9835889e19af88618670146d5d1792918d3848ad608f61a8c9f1c81d,
  0x004abaa5a6583cc6d7c571035d874c312719d3613faa98e3c88c53197035d45e3df63d2634d6efdc0446eaa41973ff17849034e3b9bdbf3224d1d1d6bc02856c329c,
  0x01a3735a4a038b2ca232627d4ef5ba42a2ea0ed1abfcf178c73fe61885e604a1e316867522e933e53bb0f3283bcf3cc7f5c9517436b73963dba94fb84f2b9b071bf0)

theorem powerRest_eq : repeatedSquares 521 (0, 1, 0) = powerRest := by decide +kernel

/-- The coefficients of the polynomials u and v of the combination of `noRoot`, the lowest first. -/
def firstFactor : Nat × Nat × Nat := (
  0x0041da558fb650db4d18dc5d7412f86bd3bd6d91cf6a7cae118841242f4c982da3b78ee3aac9d445a26bcc7da1cb434b5506aeb08884db7244a32010381712268a87,
  0x0124521c5a63d25338751ea837916053183423f151d92bf4710ef90df9f8ccdf063f99af3ab0f0bd1843a16afc69f16b49b9890c324999f97e8e4650532aea382f92,
  0x00d52bfd00dadf71d35ee334e212072c89bb604be53c3e688717380577fe155e89013641d00ade50078c5997628acabb4fb7fdae4c404e342b94baf480beea9ca7f4)

def secondFactor : Nat × Nat := (
  0x0078e8fb0d3f8b556c01da4f6a7c3458cd439b2908001b320c0e5909f690cd4ef77067d87333d2c1270fde30a70e8337c360e46e2dd8ed0c85d2f194acc15e14f845,
  0x00bb4ab4794337ca10b10a1cc6ea14860d33eca01d375349f7ff847f3b77a027e91e784ff0ca155100556e44eee99e04347ce1e929368219fff0cb34843ebedab582)

/-- A combination of two polynomials that is 1, coefficient by coefficient: `u h + v f`, where f is `x^3 - 3x + b` and h is
`c - x^2`. -/
theorem combination_eq_one {F : Type} [Field F] {u0 u1 u2 v0 v1 c0 c1 c2 b : F} (root : F)
    (isOne : u0 * c0 + v0 * b = 1) (firstIsZero : u0 * c1 + u1 * c0 + v1 * b = 3 * v0)
    (secondIsZero : u0 * c2 + u1 * c1 + u2 * c0 = u0 + 3 * v1) (thirdIsZero : u1 * c2 + u2 * c1 + v0 = u1)
    (fourthIsZero : u2 * c2 + v1 = u2) :
    (u0 + u1 * root + u2 * root ^ 2) * (c0 + c1 * root + c2 * root ^ 2 - root ^ 2) +
      (v0 + v1 * root) * (root ^ 3 - 3 * root + b) = 1 := by
  linear_combination isOne + root * firstIsZero + root ^ 2 * secondIsZero + root ^ 3 * thirdIsZero +
    root ^ 4 * fourthIsZero

/-- No number is a root of `x^3 - 3x + b` modulo p. A root r would have `r^(p + 1) = r^2`: it would be a root of a second
polynomial, and a combination of both is 1. -/
theorem noRoot (root : ZMod fieldPrime) : root ^ 3 - 3 * root + curveCoefficient ≠ 0 := by
  intro isRoot
  have isPower := restValue_repeatedSquares isRoot 521 (0, 1, 0)
  have isWhole : 2 ^ 521 = fieldPrime + 1 := by decide
  rw [powerRest_eq, isWhole, pow_succ, ZMod.pow_card] at isPower
  simp only [restValue, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, zero_add, add_zero] at isPower
  have areEqual (left right : Nat) (areSame : left % fieldPrime = right % fieldPrime) :
      (left : ZMod fieldPrime) = right := (cast_eq_iff _ _).mpr areSame
  have isOne := areEqual (firstFactor.1 * powerRest.1 + secondFactor.1 * curveCoefficient) 1 (by decide +kernel)
  have firstIsZero := areEqual
    (firstFactor.1 * powerRest.2.1 + firstFactor.2.1 * powerRest.1 + secondFactor.2 * curveCoefficient)
    (3 * secondFactor.1) (by decide +kernel)
  have secondIsZero := areEqual
    (firstFactor.1 * powerRest.2.2 + firstFactor.2.1 * powerRest.2.1 + firstFactor.2.2 * powerRest.1)
    (firstFactor.1 + 3 * secondFactor.2) (by decide +kernel)
  have thirdIsZero := areEqual (firstFactor.2.1 * powerRest.2.2 + firstFactor.2.2 * powerRest.2.1 + secondFactor.1)
    firstFactor.2.1 (by decide +kernel)
  have fourthIsZero := areEqual (firstFactor.2.2 * powerRest.2.2 + secondFactor.2) firstFactor.2.2 (by decide +kernel)
  push_cast at isOne firstIsZero secondIsZero thirdIsZero fourthIsZero
  have isCombination := combination_eq_one root isOne firstIsZero secondIsZero thirdIsZero fourthIsZero
  rw [isRoot, isPower, ← pow_two, sub_self, mul_zero, mul_zero, zero_add] at isCombination
  exact zero_ne_one isCombination

/-! ## The number of points -/

/-- What tells a point apart: nothing for infinity, or its x and the parity of its y. -/
def pointCode : secp521r1.toAffine.Point → Option (ZMod fieldPrime × Fin 2)
  | .zero => none
  | .some x y _ => some (x, ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩)

theorem pointCode_injective : Function.Injective pointCode := by
  intro first second areSame
  obtain ⟨firstPoint, firstIsOnCurve, rfl⟩ := groupPoint_surjective first
  obtain ⟨secondPoint, secondIsOnCurve, rfl⟩ := groupPoint_surjective second
  match firstPoint, secondPoint with
  | .infinity, .infinity => rfl
  | .infinity, .finite x y => exact nomatch areSame
  | .finite x y, .infinity => exact nomatch areSame
  | .finite firstX firstY, .finite secondX secondY =>
    rw [groupPoint_finite, groupPoint_finite] at areSame
    simp only [pointCode, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at areSame
    obtain ⟨isSameX, isSameParity⟩ := areSame
    rw [ZMod.val_natCast_of_lt firstIsOnCurve.2.1, ZMod.val_natCast_of_lt secondIsOnCurve.2.1] at isSameParity
    have isX := (cast_injective firstIsOnCurve.1 secondIsOnCurve.1).mp isSameX
    subst isX
    have isY := sameParity_eq firstIsOnCurve secondIsOnCurve isSameParity
    subst isY
    rfl

instance points_finite : Finite secp521r1.toAffine.Point := Finite.of_injective pointCode pointCode_injective

/-- There are at most `2p + 1` points. -/
theorem card_points_le : Nat.card secp521r1.toAffine.Point ≤ 2 * fieldPrime + 1 := by
  have isAtMost := Nat.card_le_card_of_injective pointCode pointCode_injective
  rw [Finite.card_option, Nat.card_prod, Nat.card_zmod, Nat.card_fin] at isAtMost
  omega

theorem addOrderOf_basePoint : addOrderOf (groupPoint basePoint basePoint_isOnCurve) = groupOrder := by
  have : Fact groupOrder.Prime := ⟨groupOrder_isPrime⟩
  apply addOrderOf_eq_prime
  · rw [← groupPoint_pointMultiple]
    have isInfinity := order_basePoint
    have areSame : ∀ {point : CurvePoint} (isOnCurve : IsOnCurve point), point = .infinity →
        groupPoint point isOnCurve = 0 := by
      rintro _ _ rfl
      rfl
    exact areSame _ isInfinity
  · exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- No point has the order 2: its y would be zero. -/
theorem addOrderOf_ne_two (point : secp521r1.toAffine.Point) : addOrderOf point ≠ 2 := by
  intro isTwo
  have isDouble := addOrderOf_nsmul_eq_zero point
  rw [isTwo, two_nsmul] at isDouble
  match point with
  | .zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, addOrderOf_zero] at isTwo
    exact absurd isTwo (by decide)
  | .some x y isNonsingular =>
    have isOpposite : y = secp521r1.toAffine.negY x y := by
      by_contra isNotOpposite
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne isNotOpposite] at isDouble
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ isDouble
    rw [negY_eq, eq_neg_iff_add_eq_zero, ← two_mul] at isOpposite
    have isZero := (mul_eq_zero.mp isOpposite).resolve_left two_ne_zero_field
    have isEquation := (equation_iff x y).mp isNonsingular.1
    rw [isZero] at isEquation
    refine noRoot x ?_
    linear_combination -isEquation

/-- The curve has n points. -/
theorem card_points : Nat.card secp521r1.toAffine.Point = groupOrder := by
  have isDivisor : groupOrder ∣ Nat.card secp521r1.toAffine.Point :=
    addOrderOf_basePoint ▸ addOrderOf_dvd_natCard _
  obtain ⟨cofactor, isCofactor⟩ := isDivisor
  have isAtMost := card_points_le
  have isPositive : 0 < Nat.card secp521r1.toAffine.Point := Nat.card_pos
  have isBelow : 2 * fieldPrime + 1 < groupOrder * 3 := by decide
  rw [isCofactor] at isAtMost isPositive ⊢
  have isSmall : cofactor < 3 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt isAtMost isBelow)
  have isNotZero : cofactor ≠ 0 := by
    rintro rfl
    exact absurd isPositive (by rw [Nat.mul_zero]; exact Nat.lt_irrefl 0)
  rcases (by omega : cofactor = 1 ∨ cofactor = 2) with rfl | rfl
  · exact Nat.mul_one _
  · exfalso
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have isEven : 2 ∣ Nat.card secp521r1.toAffine.Point := by
      rw [isCofactor]
      exact Nat.dvd_mul_left 2 _
    obtain ⟨point, isTwo⟩ := exists_prime_addOrderOf_dvd_card' 2 isEven
    exact addOrderOf_ne_two point isTwo

/-! ## The group, without its field -/

/-- What the proofs about the code need to know of the points: they are a commutative group, in which every
point but infinity has the order n. -/
structure IsCurveGroup {E : Type} [AddCommGroup E] (value : CurvePoint → E) : Prop where
  infinity : value .infinity = 0
  opposite : ∀ {point}, IsOnCurve point → value (oppositePoint point) = -value point
  sum : ∀ {first second}, IsOnCurve first → IsOnCurve second →
    value (pointSum first second) = value first + value second
  multiple : ∀ (count : Nat) {point}, IsOnCurve point → value (pointMultiple count point) = count • value point
  injective : ∀ {first second}, IsOnCurve first → IsOnCurve second → value first = value second → first = second
  order : ∀ {point}, IsOnCurve point → point ≠ .infinity → ∀ count : Nat, count • value point = 0 ↔ groupOrder ∣ count

/-- The points of the curve are such a group. -/
theorem exists_curveGroup : ∃ (E : Type) (_ : AddCommGroup E) (value : CurvePoint → E), IsCurveGroup value := by
  classical
  refine ⟨secp521r1.toAffine.Point, inferInstance,
    fun point => if isOnCurve : IsOnCurve point then groupPoint point isOnCurve else 0, ?_⟩
  have onCurve {point : CurvePoint} (isOnCurve : IsOnCurve point) :
      (if isOnCurve : IsOnCurve point then groupPoint point isOnCurve else 0) = groupPoint point isOnCurve :=
    dite_eq_left isOnCurve
  constructor
  · exact onCurve (point := .infinity) trivial
  · intro point isOnCurve
    rw [onCurve isOnCurve, onCurve (oppositePoint_isOnCurve isOnCurve), groupPoint_oppositePoint]
  · intro first second firstIsOnCurve secondIsOnCurve
    rw [onCurve firstIsOnCurve, onCurve secondIsOnCurve, onCurve (pointSum_isOnCurve firstIsOnCurve secondIsOnCurve),
      groupPoint_pointSum]
  · intro count point isOnCurve
    rw [onCurve isOnCurve, onCurve (pointMultiple_isOnCurve count isOnCurve), groupPoint_pointMultiple]
  · intro first second firstIsOnCurve secondIsOnCurve areSame
    rw [onCurve firstIsOnCurve, onCurve secondIsOnCurve] at areSame
    exact groupPoint_injective _ _ areSame
  · intro point isOnCurve isNotInfinity count
    rw [onCurve isOnCurve, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    have isDivisor : addOrderOf (groupPoint point isOnCurve) ∣ groupOrder := card_points ▸ addOrderOf_dvd_natCard _
    rcases (Nat.dvd_prime groupOrder_isPrime).mp isDivisor with isOne | isOrder
    · have isZero := AddMonoid.addOrderOf_eq_one_iff.mp isOne
      exact absurd (groupPoint_injective isOnCurve (right := .infinity) trivial isZero) isNotInfinity
    · rw [isOrder]

end P521Schnorr
