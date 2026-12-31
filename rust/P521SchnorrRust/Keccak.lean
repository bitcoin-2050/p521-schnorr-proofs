/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Shake
public import P521SchnorrRust.Words

/-!
# Keccak-f[1600] in Rust

`theta`, `rho_and_pi`, `chi_and_iota` and `permute` of src/keccak.rs, as Aeneas translated them, against the
permutation of FIPS 202 that specification/P521Schnorr/Shake.lean writes. An array of 25 words is read as
the list of its lanes, lane `(x, y)` at place `x + 5 y`.

Each step of the crate writes its 25 lanes out, each one given by a small function of its place. So each step has two
theorems: what this function gives at any place, then the state made of its 25 answers.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The lanes of an array of 25 words. -/
def lanesOf (state : Array U64 25#usize) : List Lane := state.val.map (·.bv)

theorem lanesOf_length (state : Array U64 25#usize) : (lanesOf state).length = 25 := by
  have hasLength : state.val.length = 25 := by scalar_tac
  simp [lanesOf, hasLength]

theorem lanesOf_getD (state : Array U64 25#usize) (place : Nat) (isPlace : place < 25) :
    (lanesOf state).getD place 0 = (state.val[place]!).bv := by
  have hasLength : state.val.length = 25 := by scalar_tac
  simp [lanesOf, List.getD_eq_getElem?_getD, isPlace, hasLength]

/-- Lane `(x, y)` of the lanes of an array: the word at place `x + 5 y`. -/
theorem laneAt_lanesOf (state : Array U64 25#usize) (x y : Nat) (isColumn : x < 5) (isRow : y < 5) :
    laneAt (lanesOf state) x y = (state.val[x + 5 * y]!).bv := by
  rw [laneAt, Nat.mod_eq_of_lt isColumn, Nat.mod_eq_of_lt isRow]
  exact lanesOf_getD state _ (by omega)

/-- A word read with its bound, at a place given by an equation. -/
theorem getElem_at {kind : UScalarTy} {length : Usize} (values : Array (UScalar kind) length) (index : Usize)
    (place : Nat)
    (isPlace : index.val = place) (isInside : index.val < values.val.length) :
    values.val[index.val] = values.val[place]! := by
  subst isPlace
  exact (getElem!_pos values.val index.val isInside).symm

/-! ## Theta -/

@[step]
theorem columnParity_spec (state : Array U64 25#usize) (column : Usize) (isColumn : column.val < 5) :
    keccak.column_parity state column ⦃ (parity : U64) => parity.bv = columnParity (lanesOf state) column.val ⦄ := by
  unfold keccak.column_parity keccak.SIDE
  step*
  rw [columnParity, laneAt_lanesOf _ _ _ isColumn (by omega), laneAt_lanesOf _ _ _ isColumn (by omega),
    laneAt_lanesOf _ _ _ isColumn (by omega), laneAt_lanesOf _ _ _ isColumn (by omega),
    laneAt_lanesOf _ _ _ isColumn (by omega)]
  simp only [UScalar.bv_xor, i11_post1, i7_post1, i3_post1, i_post, i2_post, i6_post, i10_post, i14_post,
    getElem_at _ _ _ (by scalar_tac : i1.val = column.val + 5 * 1),
    getElem_at _ _ _ (by scalar_tac : i5.val = column.val + 5 * 2),
    getElem_at _ _ _ (by scalar_tac : i9.val = column.val + 5 * 3),
    getElem_at _ _ _ (by scalar_tac : i13.val = column.val + 5 * 4),
    getElem_at _ _ _ (by scalar_tac : column.val = column.val + 5 * 0)]

/-- Place `place` of a state built lane by lane. -/
theorem stateOfLanes_getD (laneOf : Nat → Nat → Lane) (place : Nat) (isPlace : place < 25) :
    (stateOfLanes laneOf).getD place 0 = laneOf (place % 5) (place / 5) := by
  simp [stateOfLanes, List.getD_eq_getElem?_getD, isPlace]

theorem stateOfLanes_length (laneOf : Nat → Nat → Lane) : (stateOfLanes laneOf).length = 25 := by
  simp [stateOfLanes]

/-- Two states are the same when their 25 lanes are. -/
theorem lanesOf_eq (state : Array U64 25#usize) (lanes : List Lane) (hasLength : lanes.length = 25)
    (sameLanes : ∀ place : Nat, place < 25 → (state.val[place]!).bv = lanes.getD place 0) :
    lanesOf state = lanes := by
  apply List.ext_getElem (by rw [lanesOf_length, hasLength])
  intro place isInState isInLanes
  have isPlace : place < 25 := by rwa [lanesOf_length] at isInState
  have sameLane := sameLanes place isPlace
  rw [← lanesOf_getD state place isPlace] at sameLane
  simpa [List.getD_eq_getElem?_getD, isInState, isInLanes] using sameLane

/-- A state is the list of its 25 lanes, one after the other. -/
theorem lanes_oneByOne (lanes : List Lane) (hasLength : lanes.length = 25) :
    lanes = (List.range 25).map (lanes.getD · 0) := by
  apply List.ext_getElem (by simp [hasLength])
  intro place isInLanes isInList
  simp [List.getD_eq_getElem?_getD, isInLanes]

/-- Lane `(place mod 5, place / 5)` of the lanes of an array: the word at `place`. -/
theorem laneAt_lanesOf_place (state : Array U64 25#usize) (place : Nat) (isPlace : place < 25) :
    laneAt (lanesOf state) (place % 5) (place / 5) = (state.val[place]!).bv := by
  rw [laneAt_lanesOf _ _ _ (Nat.mod_lt _ (by decide)) (by omega), Nat.mod_add_div]

/-- The parity of a column depends on the column modulo 5 only. -/
theorem columnParity_mod (lanes : List Lane) (column : Nat) :
    columnParity lanes (column % 5) = columnParity lanes column := by
  simp only [columnParity, laneAt, Nat.mod_mod]

/-- The lane of `theta` at a place. -/
theorem theta_getD (lanes : List Lane) (place : Nat) (isPlace : place < 25) :
    (theta lanes).getD place 0 = laneAt lanes (place % 5) (place / 5) ^^^ thetaCorrection lanes (place % 5) := by
  rw [theta, stateOfLanes_getD _ _ isPlace]

@[step]
theorem columnCorrection_spec (parities : Array U64 5#usize) (column : Usize) (lanes : List Lane)
    (isColumn : column.val < 5)
    (areParities : ∀ place : Nat, place < 5 → (parities.val[place]!).bv = columnParity lanes place) :
    keccak.column_correction parities column ⦃ (correction : U64) =>
      correction.bv = thetaCorrection lanes column.val ⦄ := by
  unfold keccak.column_correction keccak.SIDE
  step*
  rw [thetaCorrection, ← columnParity_mod _ (column.val + 4), ← columnParity_mod _ (column.val + 1),
    ← areParities _ (by omega), ← areParities _ (by omega)]
  simp only [UScalar.bv_xor, i5_post, left_post, right_post,
    getElem_at _ _ _ (by scalar_tac : i2.val = (column.val + 4) % 5),
    getElem_at _ _ _ (by scalar_tac : i4.val = (column.val + 1) % 5), core.num.U64.rotate_left, UScalar.rotate_left]
  rfl

@[step]
theorem correctedLane_spec (state : Array U64 25#usize) (corrections : Array U64 5#usize) (place : Usize)
    (isPlace : place.val < 25)
    (areCorrections : ∀ column : Nat, column < 5 →
      (corrections.val[column]!).bv = thetaCorrection (lanesOf state) column) :
    keccak.corrected_lane state corrections place ⦃ (lane : U64) =>
      lane.bv = (theta (lanesOf state)).getD place.val 0 ⦄ := by
  unfold keccak.corrected_lane keccak.SIDE
  step*
  rw [theta_getD _ _ isPlace, laneAt_lanesOf_place _ _ isPlace, ← areCorrections _ (by omega)]
  simp only [UScalar.bv_xor, i_post, i2_post, getElem_at state _ _ rfl, getElem_at corrections _ _ i1_post]

/-- Five words written out, each known by its place. -/
theorem fiveWords_known (first second third fourth fifth : U64) (known : Nat → Lane) (isFirst : first.bv = known 0)
    (isSecond : second.bv = known 1) (isThird : third.bv = known 2) (isFourth : fourth.bv = known 3)
    (isFifth : fifth.bv = known 4) : ∀ column : Nat, column < 5 →
      ((Array.make 5#usize [first, second, third, fourth, fifth]).val[column]!).bv = known column := by
  intro column isColumn
  match column with
  | 0 => exact isFirst
  | 1 => exact isSecond
  | 2 => exact isThird
  | 3 => exact isFourth
  | 4 => exact isFifth

@[step]
theorem theta_spec (state : Array U64 25#usize) :
    keccak.theta state ⦃ (corrected : Array U64 25#usize) => lanesOf corrected = theta (lanesOf state) ⦄ := by
  unfold keccak.theta
  step as ⟨parity0, isParity0⟩
  step as ⟨parity1, isParity1⟩
  step as ⟨parity2, isParity2⟩
  step as ⟨parity3, isParity3⟩
  step as ⟨parity4, isParity4⟩
  have areParities := fiveWords_known _ _ _ _ _ (columnParity (lanesOf state)) isParity0 isParity1 isParity2 isParity3
    isParity4
  step as ⟨correction0, isCorrection0⟩
  step as ⟨correction1, isCorrection1⟩
  step as ⟨correction2, isCorrection2⟩
  step as ⟨correction3, isCorrection3⟩
  step as ⟨correction4, isCorrection4⟩
  have areCorrections := fiveWords_known _ _ _ _ _ (thetaCorrection (lanesOf state)) isCorrection0 isCorrection1
    isCorrection2 isCorrection3 isCorrection4
  step*
  rw [lanes_oneByOne (theta (lanesOf state)) (by rw [theta, stateOfLanes_length])]
  simp only [lanesOf, Array.make_val, List.map_cons, List.map_nil, *]
  rfl

/-! ## Rho and pi -/

/-- The place whose lane lands at `place`: `(x + 3 y, x)` for `(x, y)`. -/
def sourcePlace (place : Nat) : Nat := (place % 5 + 3 * (place / 5)) % 5 + 5 * (place % 5)

theorem sourcePlace_lt : ∀ place, place < 25 → sourcePlace place < 25 := by
  decide

/-- A rotation by a number of bits is the rotation by its rest modulo 64. -/
theorem rotateLeft_mod (lane : Lane) (bits : Nat) : lane.rotateLeft (bits % 64) = lane.rotateLeft bits := by
  simp only [BitVec.rotateLeft, Nat.mod_mod]

/-- The offsets of the crate are those of Algorithm 2. -/
theorem rhoOffsets_value : ∀ place, place < 25 →
    (keccak.RHO_OFFSETS.val[place]!).val = rhoOffset (place % 5) (place / 5) % 64 := by
  unfold keccak.RHO_OFFSETS
  decide

/-- The lane of `pi (rho lanes)` at a place. -/
theorem piRho_getD (lanes : List Lane) (place : Nat) (isPlace : place < 25) :
    (pi (rho lanes)).getD place 0 = (lanes.getD (sourcePlace place) 0).rotateLeft
      (rhoOffset (sourcePlace place % 5) (sourcePlace place / 5)) := by
  have isSource := sourcePlace_lt place isPlace
  have isRead : (place % 5 + 3 * (place / 5)) % 5 + 5 * (place % 5 % 5) = sourcePlace place := by
    rw [sourcePlace, Nat.mod_mod]
  rw [pi, stateOfLanes_getD _ _ isPlace, laneAt, isRead, rho, stateOfLanes_getD _ _ isSource, laneAt, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : sourcePlace place / 5 < 5), Nat.mod_add_div]

@[step]
theorem movedLane_spec (state : Array U64 25#usize) (place : Usize) (isPlace : place.val < 25) :
    keccak.moved_lane state place ⦃ (lane : U64) => lane.bv = (pi (rho (lanesOf state))).getD place.val 0 ⦄ := by
  unfold keccak.moved_lane keccak.SIDE
  step*
  have isSource : source.val = sourcePlace place.val := by
    simp only [sourcePlace]
    scalar_tac
  have isBelow := sourcePlace_lt place.val isPlace
  rw [piRho_getD _ _ isPlace, ← rotateLeft_mod, ← rhoOffsets_value _ isBelow, lanesOf_getD _ _ isBelow]
  simp only [i4_post, i5_post, getElem_at _ _ _ isSource, core.num.U64.rotate_left, UScalar.rotate_left]

@[step]
theorem rhoAndPi_spec (state : Array U64 25#usize) :
    keccak.rho_and_pi state ⦃ (moved : Array U64 25#usize) => lanesOf moved = pi (rho (lanesOf state)) ⦄ := by
  unfold keccak.rho_and_pi
  step*
  rw [lanes_oneByOne (pi (rho (lanesOf state))) (by rw [pi, stateOfLanes_length])]
  simp only [lanesOf, Array.make_val, List.map_cons, List.map_nil, *]
  rfl

/-! ## Chi and iota -/

/-- The lane of `chi` at a place. -/
theorem chi_getD (lanes : List Lane) (place : Nat) (isPlace : place < 25) :
    (chi lanes).getD place 0 = laneAt lanes (place % 5) (place / 5) ^^^
      (~~~laneAt lanes (place % 5 + 1) (place / 5) &&& laneAt lanes (place % 5 + 2) (place / 5)) := by
  rw [chi, stateOfLanes_getD _ _ isPlace]

/-- Lane `(x, y)` of the lanes of an array, for any `x`: the word at place `x mod 5 + 5 y`. -/
theorem laneAt_lanesOf_row (state : Array U64 25#usize) (x y : Nat) (isRow : y < 5) :
    laneAt (lanesOf state) x y = (state.val[x % 5 + 5 * y]!).bv := by
  rw [← laneAt_lanesOf _ _ _ (Nat.mod_lt _ (by decide)) isRow, laneAt, laneAt, Nat.mod_mod]

/-- The round constants of the crate are those of Algorithms 5 and 6. -/
theorem roundConstants_value : ∀ round, round < 24 → (keccak.ROUND_CONSTANTS.val[round]!).bv = roundConstant round := by
  unfold keccak.ROUND_CONSTANTS
  decide

/-- The lane of `iota` at a place. -/
theorem iota_getD (lanes : List Lane) (round place : Nat) (isPlace : place < 25) :
    (iota lanes round).getD place 0 =
      if place = 0 then lanes.getD place 0 ^^^ roundConstant round else lanes.getD place 0 := by
  rw [iota, stateOfLanes_getD _ _ isPlace]
  by_cases isFirst : place = 0
  · subst isFirst
    rw [ite_eq_left (by decide), ite_eq_left rfl, laneAt]
  · have isNotOrigin : ¬(place % 5 = 0 ∧ place / 5 = 0) := by omega
    rw [ite_eq_right isNotOrigin, ite_eq_right isFirst, laneAt, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : place / 5 < 5), Nat.mod_add_div]

@[step]
theorem mixedLane_spec (moved : Array U64 25#usize) (constant : U64) (place : Usize) (round : Nat)
    (isPlace : place.val < 25) (isConstant : constant.bv = roundConstant round) :
    keccak.mixed_lane moved constant place ⦃ (lane : U64) =>
      lane.bv = (iota (chi (lanesOf moved)) round).getD place.val 0 ⦄ := by
  unfold keccak.mixed_lane keccak.SIDE
  step*
  all_goals
    have isMixed : mixed.bv = (chi (lanesOf moved)).getD place.val 0 := by
      rw [chi_getD _ _ isPlace, laneAt_lanesOf_place _ _ isPlace, laneAt_lanesOf_row _ _ _ (by omega),
        laneAt_lanesOf_row _ _ _ (by omega)]
      simp only [mixed_post1, i8_post1, i7_post, UScalar.bv_not, i6_post, next_post, after_next_post,
        getElem_at _ _ _ (by scalar_tac : i2.val = (place.val % 5 + 1) % 5 + 5 * (place.val / 5)),
        getElem_at _ _ _ (by scalar_tac : i5.val = (place.val % 5 + 2) % 5 + 5 * (place.val / 5)),
        getElem_at _ _ _ rfl]
  case h1 isFirst =>
    rw [← isFirst, iota_getD _ _ _ isPlace, ite_eq_left (by scalar_tac), ← isMixed, ← isConstant]
    rfl
  case h2 isNotFirst =>
    rw [iota_getD _ _ _ isPlace, ite_eq_right (by scalar_tac), isMixed]

@[step]
theorem chiAndIota_spec (moved : Array U64 25#usize) (constant : U64) (round : Nat)
    (isConstant : constant.bv = roundConstant round) :
    keccak.chi_and_iota moved constant ⦃ (mixed : Array U64 25#usize) =>
      lanesOf mixed = iota (chi (lanesOf moved)) round ⦄ := by
  unfold keccak.chi_and_iota
  step*
  rw [lanes_oneByOne (iota (chi (lanesOf moved)) round) (by rw [iota, stateOfLanes_length])]
  simp only [lanesOf, Array.make_val, List.map_cons, List.map_nil, *]
  rfl

/-! ## The permutation -/

@[step]
theorem permute_spec (state : Array U64 25#usize) :
    keccak.permute state ⦃ (permuted : Array U64 25#usize) => lanesOf permuted = keccakF (lanesOf state) ⦄ := by
  unfold keccak.permute keccak.permute_loop
  apply loop.spec_decr_nat
    (measure := fun (_, round) => 24 - round.val)
    (inv := fun ((current, round) : Array U64 25#usize × Usize) =>
      round.val ≤ 24 ∧ lanesOf current = (List.range round.val).foldl keccakRound (lanesOf state))
  · intro (current, round) invariant
    unfold keccak.permute_loop.body keccak.ROUND_COUNT
    simp only at *
    split
    case isTrue isInside =>
      step as ⟨corrected, isCorrected⟩
      step as ⟨moved, isMoved⟩
      step as ⟨constant, isConstant⟩
      have isRoundConstant : constant.bv = roundConstant round.val := by
        rw [isConstant, getElem_at _ _ _ rfl, roundConstants_value _ (by scalar_tac)]
      step with chiAndIota_spec _ _ round.val isRoundConstant as ⟨mixed, isMixed⟩
      step as ⟨nextRound, isNextRound⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [isNextRound, List.range_succ, List.foldl_append, ← invariant.2, List.foldl_cons, List.foldl_nil,
        keccakRound, isMixed, isMoved, isCorrected]
    case isFalse isOutside =>
      rw [WP.spec_ok]
      simp only
      rw [invariant.2, keccakF, (by scalar_tac : round.val = 24)]
  · simp

end P521Schnorr.Rust
