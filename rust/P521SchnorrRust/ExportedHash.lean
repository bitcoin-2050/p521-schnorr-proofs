/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.ExportHash
public import P521SchnorrRust.Keccak

/-!
# The exported SHAKE256 is the one of the specification

`ExportHash.lean` writes lanes as numbers and their operations bit by bit. Each function of it is the one of
`Shake.lean` or of `Draft.lean`, for every state, message, tag and length.
-/

public section

namespace P521Schnorr.Exported

open Export Rust

/-! ## Lanes -/

/-- A number below `2 ^ 64` is the one its bits write. -/
theorem laneOfBits_of_its_bits (bit : Nat → Nat) (value : Nat) (small : value < 2 ^ 64)
    (same : ∀ place, place < 64 → bit place = value / 2 ^ place % 2) : laneOfBits bit = value := by
  have after_some : ∀ steps, steps ≤ 64 →
      (List.range steps).foldl (fun value step => 2 * value + bit (63 - step)) 0 = value / 2 ^ (64 - steps) := by
    intro steps
    induction steps with
    | zero => exact fun _ => (Nat.div_eq_of_lt small).symm
    | succ steps induction_hypothesis =>
      intro enough
      have next : 64 - steps = (63 - steps) + 1 := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, induction_hypothesis (by omega),
        same _ (by omega), next, Nat.pow_succ, ← Nat.div_div_eq_div_mul, show 64 - (steps + 1) = 63 - steps by omega]
      omega
  rw [laneOfBits, after_some 64 (Nat.le_refl 64), Nat.sub_self, Nat.pow_zero, Nat.div_one]

theorem bitOf_isBit (lane : Lane) (place : Nat) : bitOf lane.toNat place = (lane.getLsbD place).toNat := by
  rw [bitOf, ← Nat.toNat_testBit, BitVec.testBit_toNat]

/-- A lane is the one whose bits are given. -/
theorem laneOfBits_isLane (bit : Nat → Nat) (lane : Lane)
    (same : ∀ place, place < 64 → bit place = (lane.getLsbD place).toNat) : laneOfBits bit = lane.toNat := by
  refine laneOfBits_of_its_bits bit lane.toNat lane.isLt fun place isInside => ?_
  rw [same place isInside, ← bitOf_isBit, bitOf]

theorem xorLanes_eq (x y : Lane) : xorLanes x.toNat y.toNat = (x ^^^ y).toNat := by
  refine laneOfBits_isLane _ _ fun place _ => ?_
  rw [bitOf_isBit, bitOf_isBit, BitVec.getLsbD_xor]
  cases x.getLsbD place <;> cases y.getLsbD place <;> rfl

theorem andLanes_eq (x y : Lane) : andLanes x.toNat y.toNat = (x &&& y).toNat := by
  refine laneOfBits_isLane _ _ fun place _ => ?_
  rw [bitOf_isBit, bitOf_isBit, BitVec.getLsbD_and]
  cases x.getLsbD place <;> cases y.getLsbD place <;> rfl

theorem notLane_eq (x : Lane) : notLane x.toNat = (~~~x).toNat := by
  refine laneOfBits_isLane _ _ fun place isInside => ?_
  rw [bitOf_isBit, BitVec.getLsbD_not]
  cases x.getLsbD place <;> simp [isInside]

theorem rotateLane_eq (x : Lane) (count : Nat) (isShort : count < 64) :
    rotateLane x.toNat count = (x.rotateLeft count).toNat := by
  refine laneOfBits_isLane _ _ fun place isInside => ?_
  rw [bitOf_isBit, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt isShort]
  split
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [show (place + (64 - count)) % 64 = place - count by omega]
    simp [isInside]

/-! ## The state, and the five steps -/

theorem beq_false {x y : Nat} (differ : x ≠ y) : Nat.beq x y = false :=
  Bool.eq_false_iff.mpr fun same => differ (Nat.eq_of_beq_eq_true same)

/-- The lanes of a state, as numbers. -/
def numbersOf (state : List Lane) : List Nat := state.map BitVec.toNat

theorem elementAt_eq_getD (values : List Nat) (place : Nat) : elementAt values place = values.getD place 0 := by
  induction values generalizing place with
  | nil => rfl
  | cons first others same =>
    cases place with
    | zero => rfl
    | succ place => exact same place

theorem elementAt_numbersOf (state : List Lane) (place : Nat) :
    elementAt (numbersOf state) place = (state.getD place 0).toNat := by
  rw [elementAt_eq_getD, numbersOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases state[place]? <;> rfl

theorem laneIn_eq (state : List Lane) (x y : Nat) : laneIn (numbersOf state) x y = (laneAt state x y).toNat :=
  elementAt_numbersOf state _

theorem stateOf_eq (numberAt : Nat → Nat → Nat) (laneOf : Nat → Nat → Lane)
    (same : ∀ x y, numberAt x y = (laneOf x y).toNat) : stateOf numberAt = numbersOf (stateOfLanes laneOf) := by
  simp only [stateOf, numbersOf, stateOfLanes, List.map_map, Function.comp_def, same]

theorem parityOfColumn_eq (state : List Lane) (x : Nat) :
    parityOfColumn (numbersOf state) x = (columnParity state x).toNat := by
  simp only [parityOfColumn, columnParity, laneIn_eq, xorLanes_eq]

theorem correctionOfTheta_eq (state : List Lane) (x : Nat) :
    correctionOfTheta (numbersOf state) x = (thetaCorrection state x).toNat := by
  rw [correctionOfTheta, parityOfColumn_eq, parityOfColumn_eq, rotateLane_eq _ 1 (by decide), xorLanes_eq,
    thetaCorrection]

theorem thetaStep_eq (state : List Lane) : thetaStep (numbersOf state) = numbersOf (theta state) :=
  stateOf_eq _ _ fun x y => by rw [laneIn_eq, correctionOfTheta_eq, xorLanes_eq]

/-- The offsets of the table are those of Algorithm 2, modulo 64. -/
theorem rhoOffsets_eq (x y : Nat) : laneIn rhoOffsets x y = rhoOffset x y % 64 := by
  have checked : ∀ x < 5, ∀ y < 5, laneIn rhoOffsets x y = rhoOffset x y % 64 := by decide
  have byRests := checked (x % 5) (Nat.mod_lt _ (by decide)) (y % 5) (Nat.mod_lt _ (by decide))
  simpa only [laneIn, rhoOffset, Nat.mod_mod] using byRests

theorem rhoStep_eq (state : List Lane) : rhoStep (numbersOf state) = numbersOf (rho state) :=
  stateOf_eq _ _ fun x y => by
    rw [laneIn_eq, rhoOffsets_eq, rotateLane_eq _ _ (Nat.mod_lt _ (by decide)), rotateLeft_mod]

theorem piStep_eq (state : List Lane) : piStep (numbersOf state) = numbersOf (pi state) :=
  stateOf_eq _ _ fun x y => laneIn_eq state (x + 3 * y) x

theorem chiStep_eq (state : List Lane) : chiStep (numbersOf state) = numbersOf (chi state) :=
  stateOf_eq _ _ fun x y => by simp only [laneIn_eq, notLane_eq, andLanes_eq, xorLanes_eq]

/-- The constants of the table are those of Algorithms 5 and 6. -/
theorem roundConstants_eq : roundConstants = ((List.range 24).map roundConstant).map BitVec.toNat := by decide

theorem iotaStep_eq (state : List Lane) (round : Nat) :
    iotaStep (numbersOf state) (roundConstant round).toNat = numbersOf (iota state round) := by
  refine stateOf_eq _ _ fun x y => ?_
  by_cases isFirst : x = 0 ∧ y = 0
  · rw [ite_eq_left isFirst, isFirst.1, isFirst.2, laneIn_eq, xorLanes_eq]
    rfl
  · rw [ite_eq_right isFirst, laneIn_eq, laneIn_eq]
    have isOther : (Nat.beq x 0 && Nat.beq y 0) = false := by
      rcases x with _ | x <;> rcases y with _ | y <;> first | exact absurd ⟨rfl, rfl⟩ isFirst | rfl
    rw [isOther, Bool.cond_false]

theorem roundStep_eq (state : List Lane) (round : Nat) :
    roundStep (numbersOf state) (roundConstant round).toNat = numbersOf (keccakRound state round) := by
  rw [roundStep, thetaStep_eq, rhoStep_eq, piStep_eq, chiStep_eq, iotaStep_eq, keccakRound]

/-- The exported permutation is Keccak-f[1600]. -/
theorem permuted_eq (state : List Lane) : permuted (numbersOf state) = numbersOf (keccakF state) := by
  rw [permuted, roundConstants_eq, List.foldl_map, List.foldl_map, keccakF]
  generalize List.range 24 = rounds
  induction rounds generalizing state with
  | nil => rfl
  | cons round rounds same => rw [List.foldl_cons, List.foldl_cons, roundStep_eq, same]

/-! ## The sponge -/

theorem withByte_eq (state : List Lane) (position byte : Nat) :
    withByte (numbersOf state) position byte = numbersOf (xorByte state position byte) := by
  rw [withByte, xorByte, numbersOf.eq_def (List.map _ _), List.map_map]
  refine List.map_congr_left fun place _ => ?_
  rw [elementAt_numbersOf, Function.comp_apply]
  by_cases isHere : place = position / 8
  · have shifted : byte % 2 ^ 64 * 2 ^ (8 * (position % 8)) % 2 ^ 64 =
        (BitVec.ofNat 64 byte <<< (8 * (position % 8))).toNat := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [ite_eq_left isHere, shifted, xorLanes_eq, isHere, Nat.beq_refl, Bool.cond_true]
  · rw [ite_eq_right isHere, beq_false isHere, Bool.cond_false]

theorem withBlock_eq (state : List Lane) (block : List Nat) :
    withBlock (numbersOf state) block = numbersOf (xorBlock state block) := by
  rw [withBlock, xorBlock, shakeRateBytes]
  generalize List.range 136 = positions
  induction positions generalizing state with
  | nil => rfl
  | cons position positions same =>
    rw [List.foldl_cons, List.foldl_cons, elementAt_eq_getD, withByte_eq, same]

theorem byteOfState_eq (state : List Lane) (position : Nat) :
    byteOfState (numbersOf state) position = stateByte state position := by
  rw [byteOfState, elementAt_numbersOf, stateByte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem paddingOf_eq (length : Nat) : paddingOf (136 - length % 136) = shakePadding length := by
  change paddingOf (shakeRateBytes - length % shakeRateBytes) = _
  rw [paddingOf, shakePadding]
  by_cases isAlone : shakeRateBytes - length % shakeRateBytes = 1
  · rw [ite_eq_left isAlone, isAlone]
    rfl
  · rw [ite_eq_right isAlone, beq_false isAlone, Bool.cond_false]

theorem stateAfter_eq (state : List Lane) (padded : List Nat) :
    stateAfter (numbersOf state) padded = numbersOf (absorbBlocks state padded) := by
  rw [stateAfter, absorbBlocks, shakeRateBytes]
  generalize pieces 136 padded (padded.length / 136) = blocks
  induction blocks generalizing state with
  | nil => rfl
  | cons block blocks same => rw [List.foldl_cons, List.foldl_cons, withBlock_eq, permuted_eq, same]

theorem bytesFrom_eq (state : List Lane) (count : Nat) : bytesFrom (numbersOf state) count = squeezeBlocks state count := by
  induction count generalizing state with
  | zero => rfl
  | succ count same =>
    rw [bytesFrom, squeezeBlocks, permuted_eq, same, shakeRateBytes]
    congr 1
    exact List.map_congr_left fun position _ => byteOfState_eq state position

/-- The exported SHAKE256 is the one of FIPS 202, for every message and every length. -/
theorem shake_eq (message : List Nat) (outputLength : Nat) : shake message outputLength = shake256 message outputLength := by
  have start : List.replicate 25 0 = numbersOf zeroState := by decide
  rw [shake, paddingOf_eq, start, stateAfter_eq, bytesFrom_eq]
  rfl

/-! ## The hashes of the draft -/

theorem draftTexts_eq : profileBytes = profileName ∧ hashBytes = hashName ∧ challengeTagBytes = challengeTag := by decide

theorem hashOfDraft_eq (outputLength : Nat) (tag : List Nat) (fields : List (List Nat)) :
    hashOfDraft outputLength tag fields = draftHash outputLength tag fields := by
  rw [hashOfDraft, shake_eq, draftTexts_eq.1, draftTexts_eq.2.1, draftHash]

/-- The exported challenge is `D(32, "schnorr/challenge", C(R), C(P), m)`. -/
theorem challengeOf_eq (noncePoint publicKey message : List Nat) :
    challengeOf noncePoint publicKey message = challengeBytes noncePoint publicKey message := by
  rw [challengeOf, hashOfDraft_eq, draftTexts_eq.2.2, challengeBytes]

end P521Schnorr.Exported
