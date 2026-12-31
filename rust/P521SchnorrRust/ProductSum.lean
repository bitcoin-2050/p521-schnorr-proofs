/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.SignedDigits
public import P521SchnorrRust.TablesReading

/-!
# The sum in progress of the verification in Rust

`RunningSum`, `odd_multiple_index` and `odd_multiples` of src/verify_multiply.rs, as Aeneas translated them. With the
short additions, a sum is right or it is infinity and stays so: this is what lets the caller see that it must start
again.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

variable {E : Type} [AddCommGroup E] {value : CurvePoint → E}

/-- A point of the crate with three coordinates is this element of the group of the curve. -/
def Gives (value : CurvePoint → E) (jacobian : point.JacobianPoint) (element : E) : Prop :=
  ∃ curvePoint, StandsFor jacobian curvePoint ∧ value curvePoint = element

/-- A point of the crate with two coordinates is this element of the group of the curve. -/
def AffineGives (value : CurvePoint → E) (affine : point.AffinePoint) (element : E) : Prop :=
  ∃ curvePoint, IsPoint affine curvePoint ∧ value curvePoint = element

/-- A sum in progress is this element of the group. With the short additions it can be infinity instead, once a term
is in it. -/
def IsSum (value : CurvePoint → E) (mode : verify_multiply.AdditionMode) (sum : verify_multiply.RunningSum)
    (element : E) : Prop :=
  ∃ curvePoint, StandsFor sum.point curvePoint ∧ (sum.is_started = false → curvePoint = .infinity) ∧
    (value curvePoint = element ∨ (mode = .Unchecked ∧ sum.is_started = true ∧ curvePoint = .infinity))

/-! ## The additions of the sum -/

theorem modeEq_spec (first second : verify_multiply.AdditionMode) :
    verify_multiply.AdditionMode.Insts.CoreCmpPartialEqAdditionMode.eq first second
      ⦃ answer => answer = true ↔ first = second ⦄ := by
  unfold verify_multiply.AdditionMode.Insts.CoreCmpPartialEqAdditionMode.eq
  cases first <;> cases second <;> simp [WP.spec_ok, verify_multiply.AdditionMode.read_discriminant]

/-- `EMPTY` is zero, in both modes. -/
theorem empty_spec (isGroup : IsCurveGroup value) (mode : verify_multiply.AdditionMode) :
    verify_multiply.RunningSum.EMPTY ⦃ sum => IsSum value mode sum 0 ⦄ := by
  unfold verify_multiply.RunningSum.EMPTY
  step as ⟨infinity, isInfinity⟩
  exact ⟨.infinity, isInfinity, fun _ => rfl, Or.inl isGroup.infinity⟩

theorem sumDouble_spec (isGroup : IsCurveGroup value) {mode : verify_multiply.AdditionMode}
    {sum : verify_multiply.RunningSum} {element : E} (isSum : IsSum value mode sum element) :
    verify_multiply.RunningSum.double sum ⦃ result => IsSum value mode result (element + element) ⦄ := by
  obtain ⟨curvePoint, standsFor, whenEmpty, isElement⟩ := isSum
  have isOnCurve := standsFor.2.2.2.1
  unfold verify_multiply.RunningSum.double
  split
  case isTrue isStarted =>
    step with jacobianDouble_spec sum.point curvePoint standsFor as ⟨doubled, isDoubled⟩
    refine ⟨_, isDoubled, fun isEmpty => absurd (isStarted.symm.trans isEmpty) nofun, ?_⟩
    rcases isElement with isRight | ⟨isShort, _, isInfinity⟩
    · exact Or.inl (by rw [isGroup.sum isOnCurve isOnCurve, isRight])
    · exact Or.inr ⟨isShort, isStarted, by rw [isInfinity]; rfl⟩
  case isFalse isNotStarted =>
    have isEmpty : sum.is_started = false := by simpa using isNotStarted
    have isInfinity := whenEmpty isEmpty
    rw [WP.spec_ok]
    refine ⟨curvePoint, standsFor, whenEmpty, Or.inl ?_⟩
    rcases isElement with isRight | ⟨_, isStarted, _⟩
    · rw [← isRight, isInfinity, isGroup.infinity, add_zero]
    · exact absurd isStarted isNotStarted

/-- What a short addition leaves in the sum. -/
theorem uncheckedSum_isSum (isGroup : IsCurveGroup value) {first second sum : CurvePoint} {element term : E}
    {result : point.JacobianPoint} (firstIsOnCurve : IsOnCurve first) (secondIsOnCurve : IsOnCurve second)
    (isFirst : value first = element ∨ first = .infinity) (isSecond : value second = term)
    (isUnchecked : IsUncheckedSum first second sum) (standsFor : StandsFor result sum) :
    IsSum value .Unchecked { point := result, is_started := true } (element + term) := by
  refine ⟨sum, standsFor, nofun, ?_⟩
  by_cases areDifferent : HaveDifferentX first second
  · left
    have isRight : value first = element := by
      rcases isFirst with isRight | isInfinity
      · exact isRight
      · rw [isInfinity] at areDifferent
        exact absurd areDifferent (by simp [HaveDifferentX])
    rw [isUnchecked.1 areDifferent, isGroup.sum firstIsOnCurve secondIsOnCurve, isRight, isSecond]
  · exact Or.inr ⟨rfl, rfl, isUnchecked.2 areDifferent⟩

theorem sumAdd_spec (isGroup : IsCurveGroup value) {mode : verify_multiply.AdditionMode}
    {sum : verify_multiply.RunningSum} {term : point.JacobianPoint} {element added : E}
    (isSum : IsSum value mode sum element) (isTerm : Gives value term added) :
    verify_multiply.RunningSum.add sum term mode ⦃ result => IsSum value mode result (element + added) ⦄ := by
  obtain ⟨curvePoint, standsFor, whenEmpty, isElement⟩ := isSum
  obtain ⟨termPoint, termStandsFor, isAdded⟩ := isTerm
  have isOnCurve := standsFor.2.2.2.1
  have termIsOnCurve := termStandsFor.2.2.2.1
  unfold verify_multiply.RunningSum.add
  split
  case isTrue isStarted =>
    step with modeEq_spec mode .Checked as ⟨isChecked, isCheckedMode⟩
    split
    case isTrue holds =>
      have isMode := isCheckedMode.mp holds
      step with addChecked_spec sum.point term curvePoint termPoint standsFor termStandsFor as ⟨result, isResult⟩
      refine ⟨_, isResult, nofun, Or.inl ?_⟩
      rcases isElement with isRight | ⟨isShort, _, _⟩
      · rw [isGroup.sum isOnCurve termIsOnCurve, isRight, isAdded]
      · exact absurd (isMode.symm.trans isShort) nofun
    case isFalse fails =>
      have isMode : mode = .Unchecked := by
        cases mode
        · rfl
        · exact absurd (isCheckedMode.mpr rfl) fails
      subst isMode
      step with addUnchecked_spec sum.point term curvePoint termPoint standsFor termStandsFor
        as ⟨result, sumPoint, isUnchecked, isResult⟩
      exact uncheckedSum_isSum isGroup isOnCurve termIsOnCurve (isElement.imp id fun isStuck => isStuck.2.2) isAdded
        isUnchecked isResult
  case isFalse isNotStarted =>
    have isEmpty : sum.is_started = false := by simpa using isNotStarted
    rw [WP.spec_ok]
    refine ⟨termPoint, termStandsFor, nofun, Or.inl ?_⟩
    rcases isElement with isRight | ⟨_, isStarted, _⟩
    · rw [← isRight, whenEmpty isEmpty, isGroup.infinity, zero_add, isAdded]
    · exact absurd isStarted isNotStarted

theorem sumAddAffine_spec (isGroup : IsCurveGroup value) {mode : verify_multiply.AdditionMode}
    {sum : verify_multiply.RunningSum} {term : point.AffinePoint} {element added : E}
    (isSum : IsSum value mode sum element) (isTerm : AffineGives value term added) :
    verify_multiply.RunningSum.add_affine sum term mode ⦃ result => IsSum value mode result (element + added) ⦄ := by
  obtain ⟨curvePoint, standsFor, whenEmpty, isElement⟩ := isSum
  obtain ⟨termPoint, termIsPoint, isAdded⟩ := isTerm
  have isOnCurve := standsFor.2.2.2.1
  have termIsOnCurve := termIsPoint.2.2.1
  unfold verify_multiply.RunningSum.add_affine
  split
  case isTrue isStarted =>
    step with modeEq_spec mode .Checked as ⟨isChecked, isCheckedMode⟩
    split
    case isTrue holds =>
      have isMode := isCheckedMode.mp holds
      step with toJacobian_spec term termPoint termIsPoint as ⟨jacobian, jacobianStandsFor⟩
      step with addChecked_spec sum.point jacobian curvePoint termPoint standsFor jacobianStandsFor
        as ⟨result, isResult⟩
      refine ⟨_, isResult, nofun, Or.inl ?_⟩
      rcases isElement with isRight | ⟨isShort, _, _⟩
      · rw [isGroup.sum isOnCurve termIsOnCurve, isRight, isAdded]
      · exact absurd (isMode.symm.trans isShort) nofun
    case isFalse fails =>
      have isMode : mode = .Unchecked := by
        cases mode
        · rfl
        · exact absurd (isCheckedMode.mpr rfl) fails
      subst isMode
      step with addAffineUnchecked_spec sum.point term curvePoint termPoint standsFor termIsPoint
        as ⟨result, sumPoint, isUnchecked, isResult⟩
      exact uncheckedSum_isSum isGroup isOnCurve termIsOnCurve (isElement.imp id fun isStuck => isStuck.2.2) isAdded
        isUnchecked isResult
  case isFalse isNotStarted =>
    have isEmpty : sum.is_started = false := by simpa using isNotStarted
    step with toJacobian_spec term termPoint termIsPoint as ⟨jacobian, jacobianStandsFor⟩
    refine ⟨termPoint, jacobianStandsFor, nofun, Or.inl ?_⟩
    rcases isElement with isRight | ⟨_, isStarted, _⟩
    · rw [← isRight, whenEmpty isEmpty, isGroup.infinity, zero_add, isAdded]
    · exact absurd isStarted isNotStarted

/-! ## The place of an odd multiple -/

theorem unsignedAbs_val (digit : I16) : core.num.I16.unsigned_abs digit ⦃ size => size.val = digit.val.natAbs ⦄ := by
  unfold core.num.I16.unsigned_abs
  rw [WP.spec_ok]
  have isSmall : digit.val.natAbs < 2 ^ 16 := by scalar_tac
  exact Nat.mod_eq_of_lt isSmall

/-- The multiple `|digit| = 2 place + 1` is at `place`. -/
@[step]
theorem oddMultipleIndex_spec (digit : I16) :
    verify_multiply.odd_multiple_index digit ⦃ place => place.val = digit.val.natAbs / 2 ⦄ := by
  unfold verify_multiply.odd_multiple_index
  step with unsignedAbs_val digit as ⟨size, isSize⟩
  simp only [lift, bind_ok]
  step as ⟨place, isPlace⟩
  rw [isPlace, core.convert.num.FromUsizeU16.from_val_eq, isSize]

/-! ## The odd multiples of a point -/

/-- Two points whose elements are neither equal nor opposite have a different x. -/
theorem haveDifferentX_of_elements (isGroup : IsCurveGroup value) {first second : CurvePoint}
    (firstIsOnCurve : IsOnCurve first) (secondIsOnCurve : IsOnCurve second) (firstIsNotZero : value first ≠ 0)
    (secondIsNotZero : value second ≠ 0) (areNotEqual : value first ≠ value second)
    (areNotOpposite : value first + value second ≠ 0) : HaveDifferentX first second := by
  match first, second with
  | .infinity, _ => exact absurd isGroup.infinity firstIsNotZero
  | .finite _ _, .infinity => exact absurd isGroup.infinity secondIsNotZero
  | .finite firstX firstY, .finite secondX secondY =>
    intro isSameX
    subst isSameX
    by_cases isSameY : firstY = secondY
    · subst isSameY
      exact areNotEqual rfl
    · have isInfinity := pointSum_of_sameX firstIsOnCurve secondIsOnCurve isSameY
      rw [← isGroup.sum firstIsOnCurve secondIsOnCurve, isInfinity] at areNotOpposite
      exact areNotOpposite isGroup.infinity

/-- A small multiple of a finite point is not infinity: the order of the point is n. -/
theorem smallMultiple_ne_zero (isGroup : IsCurveGroup value) {base : CurvePoint} (isOnCurve : IsOnCurve base)
    (isNotInfinity : base ≠ .infinity) {count : Nat} (isPositive : 0 < count) (isSmall : count < 2 ^ 16) :
    count • value base ≠ 0 := by
  rw [ne_eq, isGroup.order isOnCurve isNotInfinity]
  have isBelowOrder : count < groupOrder := Nat.lt_trans isSmall (by decide)
  exact Nat.not_dvd_of_pos_of_lt isPositive isBelowOrder

@[step]
theorem pointTableEntries_spec : verify_multiply.POINT_TABLE_ENTRIES ⦃ count => count.val = 8 ⦄ := by
  unfold verify_multiply.POINT_TABLE_ENTRIES verify_multiply.POINT_WINDOW
  step as ⟨shift, isShift⟩
  have shiftValue : shift.val = 3 := by omega
  have shiftFits : shift.val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with isSmall | isLarge <;> omega
  step as ⟨count, isCount⟩
  have sizeValue : 2 ^ 32 ≤ Usize.size := by
    rcases System.Platform.numBits_eq with isSmall | isLarge <;> simp [Usize.size, Usize.numBits, *]
  rw [isCount, shiftValue]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) sizeValue)

/-- `odd_multiples` never panics on a finite point P, and gives P, 3P, 5P, ..., 15P: the short additions cannot meet a
case that they leave out. -/
theorem oddMultiples_spec (isGroup : IsCurveGroup value) (affine : point.AffinePoint) (base : CurvePoint)
    (isPoint : IsPoint affine base) :
    verify_multiply.odd_multiples affine ⦃ (table : Array point.JacobianPoint 8#usize) =>
      ∀ place < 8, ∃ entry, table.val[place]? = some entry ∧ Gives value entry ((2 * place + 1) • value base) ⦄ := by
  have isOnCurve := isPoint.2.2.1
  have isNotInfinity : base ≠ .infinity := by
    rintro rfl
    exact isPoint.2.2.2
  unfold verify_multiply.odd_multiples
  step with toJacobian_spec affine base isPoint as ⟨first, firstStandsFor⟩
  step with jacobianDouble_spec first base firstStandsFor as ⟨twice, twiceStandsFor⟩
  unfold verify_multiply.odd_multiples_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 8 - place.val)
    (inv := fun ((table, place) : Array point.JacobianPoint 8#usize × Usize) => 1 ≤ place.val ∧ place.val ≤ 8 ∧
      ∀ below < place.val, ∃ entry, table.val[below]? = some entry ∧
        Gives value entry ((2 * below + 1) • value base))
  · intro (table, place) invariant
    unfold verify_multiply.odd_multiples_loop.body
    simp only at *
    obtain ⟨isAfterFirst, isAtMostEnd, areMultiples⟩ := invariant
    have hasTable : table.val.length = 8 := table.property
    step as ⟨entryCount, isEntryCount⟩
    split
    case isTrue isInside =>
      have isPlace : place.val < 8 := by scalar_tac
      step as ⟨before, isBefore⟩
      obtain ⟨previous, isPrevious, previousPoint, previousStandsFor, previousValue⟩ :=
        areMultiples before.val (by omega)
      step as ⟨entry, isEntry⟩
      have isSameEntry : entry = previous := by
        have isInTable : before.val < table.val.length := by omega
        rw [List.getElem?_eq_getElem isInTable, Option.some.injEq] at isPrevious
        rw [isEntry, isPrevious]
      subst isSameEntry
      have previousIsOnCurve := previousStandsFor.2.2.2.1
      have twiceIsOnCurve := twiceStandsFor.2.2.2.1
      have twiceValue : value (pointSum base base) = 2 • value base := by
        rw [isGroup.sum isOnCurve isOnCurve, two_nsmul]
      have isMultiple {count : Nat} (isPositive : 0 < count) (isSmall : count < 2 ^ 16) :=
        smallMultiple_ne_zero isGroup isOnCurve isNotInfinity isPositive isSmall
      have areDifferent : HaveDifferentX previousPoint (pointSum base base) := by
        refine haveDifferentX_of_elements isGroup previousIsOnCurve twiceIsOnCurve ?_ ?_ ?_ ?_
        · rw [previousValue]
          exact isMultiple (by omega) (by omega)
        · rw [twiceValue]
          exact isMultiple (by omega) (by omega)
        · rw [previousValue, twiceValue]
          intro areEqual
          rcases Nat.eq_zero_or_pos before.val with isZero | isPositive
          · rw [isZero, Nat.mul_zero, Nat.zero_add, two_nsmul, one_nsmul] at areEqual
            exact isMultiple (count := 1) (by omega) (by omega) (by rw [one_nsmul]; exact left_eq_add.mp areEqual)
          · have isSplit : 2 * before.val + 1 = (2 * before.val - 1) + 2 := by omega
            rw [isSplit, add_nsmul] at areEqual
            exact isMultiple (count := 2 * before.val - 1) (by omega) (by omega) (add_eq_right.mp areEqual)
        · rw [previousValue, twiceValue, ← add_nsmul]
          exact isMultiple (by omega) (by omega)
      step with addUnchecked_spec entry twice previousPoint (pointSum base base) previousStandsFor twiceStandsFor
        as ⟨sum, sumPoint, isUnchecked, sumStandsFor⟩
      step as ⟨written, isWritten⟩
      step as ⟨next, isNext⟩
      refine ⟨by omega, by omega, fun below isBelow => ?_, by omega⟩
      by_cases isHere : below = place.val
      · subst isHere
        refine ⟨sum, by rw [isWritten, Array.set_val_eq, List.getElem?_set_self (by omega)], sumPoint, sumStandsFor, ?_⟩
        rw [isUnchecked.1 areDifferent, isGroup.sum previousIsOnCurve twiceIsOnCurve, previousValue, twiceValue,
          ← add_nsmul]
        congr 1
        omega
      · obtain ⟨kept, isKept, isGiven⟩ := areMultiples below (by omega)
        exact ⟨kept, by rw [isWritten, Array.set_val_eq, List.getElem?_set_ne (by omega), isKept], isGiven⟩
    case isFalse isOutside =>
      have isEnd : place.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      exact fun below isBelow => areMultiples below (by omega)
  · refine ⟨by decide, by decide, fun below isBelow => ⟨first, ?_, base, firstStandsFor, ?_⟩⟩
    · have isFirst : below = 0 := by scalar_tac
      subst isFirst
      rfl
    · have isFirst : below = 0 := by scalar_tac
      rw [isFirst, Nat.mul_zero, Nat.zero_add, one_nsmul]

end P521Schnorr.Rust
