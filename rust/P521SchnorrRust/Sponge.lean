/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.Keccak
public import P521SchnorrRust.SpongeBytes

/-!
# SHAKE256 in Rust

`Shake256::new`, `absorb` and `squeeze` of src/keccak.rs, as Aeneas translated them: whatever the bytes
absorbed and the length asked for, the output is that of SHAKE256 in specification/P521Schnorr/Shake.lean.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The bytes of a slice, as whole numbers. -/
def bytesOf (bytes : Slice U8) : List Nat := bytes.val.map (·.val)

/-- A sponge of the crate that absorbed `message`: its state, and the place of the next byte in the block. -/
def HasAbsorbed (sponge : keccak.Shake256) (message : List Nat) : Prop :=
  lanesOf sponge.state = absorbedState message ∧ sponge.block_position.val = message.length % shakeRateBytes

theorem absorbedState_nil : absorbedState [] = zeroState := rfl

theorem lanesOf_repeat_zero : lanesOf (Array.repeat 25#usize 0#u64) = zeroState := by
  simp [lanesOf, Array.repeat, zeroState]

@[step]
theorem new_spec : keccak.Shake256.new ⦃ (sponge : keccak.Shake256) => HasAbsorbed sponge [] ⦄ := by
  unfold keccak.Shake256.new
  step*
  exact ⟨lanesOf_repeat_zero, rfl⟩

/-- The lane of `xorByte` at a place. -/
theorem xorByte_getD (lanes : List Lane) (position byte place : Nat) (isPlace : place < 25) :
    (xorByte lanes position byte).getD place 0 =
      if place = position / 8 then lanes.getD place 0 ^^^ BitVec.ofNat 64 byte <<< (8 * (position % 8))
      else lanes.getD place 0 := by
  simp [xorByte, List.getD_eq_getElem?_getD, isPlace]

/-- A byte widened to a word. -/
@[step]
theorem widenByte_spec (byte : U8) :
    lift (core.convert.num.FromU64U8.from byte) ⦃ (widened : U64) => widened.bv = BitVec.ofNat 64 byte.val ⦄ := by
  rw [lift, WP.spec_ok]
  apply BitVec.eq_of_toNat_eq
  rw [← UScalar.val, core.convert.num.FromU64U8.from_val_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans byte.hBounds (by decide))]

@[step]
theorem xorByte_spec (sponge : keccak.Shake256) (position : Usize) (byte : U8)
    (isPosition : position.val < shakeRateBytes) :
    keccak.Shake256.xor_byte sponge position byte ⦃ (result : keccak.Shake256) =>
      lanesOf result.state = xorByte (lanesOf sponge.state) position.val byte.val ∧
        result.block_position = sponge.block_position ⦄ := by
  unfold keccak.Shake256.xor_byte keccak.LANE_BYTES
  simp only [shakeRateBytes] at isPosition
  step*
  apply lanesOf_eq _ _ (xorByte_length _ _ _)
  intro place isPlace
  rw [a_post, setWord_getElem! _ _ _ _ (by scalar_tac), xorByte_getD _ _ _ _ isPlace, lanesOf_getD _ _ isPlace]
  have isLane : i4.val = position.val / 8 := by scalar_tac
  rw [isLane]
  split
  case isTrue isHere =>
    rw [isHere]
    simp only [i6_post1, i3_post1, i_post, i5_post, getElem_at _ _ _ isLane, i2_post, i1_post]
  case isFalse isNotHere =>
    rfl

/-- The first bytes of a slice, one more. -/
theorem bytesOf_take_succ (bytes : Slice U8) (count : Nat) (isInside : count < bytes.val.length) :
    (bytesOf bytes).take (count + 1) = (bytesOf bytes).take count ++ [(bytes.val[count]).val] := by
  rw [bytesOf, List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem isInside]
  rfl

/-- The first bytes of a slice, then those of a piece that starts after them. -/
theorem bytesOf_take_slice (bytes piece : Slice U8) (start count : Nat)
    (isPiece : piece.val = bytes.val.slice start (start + count)) :
    (bytesOf bytes).take (start + count) = (bytesOf bytes).take start ++ bytesOf piece := by
  rw [bytesOf, bytesOf, isPiece, List.take_add, List.slice, Nat.add_sub_cancel_left, List.map_take, List.map_drop]

theorem bytesOf_length (bytes : Slice U8) : (bytesOf bytes).length = bytes.val.length := by
  simp [bytesOf]

/-- What the library of Rust reads in a few bytes, the first one weighing the least, is the lane of these bytes. -/
theorem fromLEBytes_eq (bytes : List U8) (fitsInLane : bytes.length ≤ 8) :
    (BitVec.fromLEBytes (bytes.map (·.bv))).setWidth 64 = laneOfBytes (bytes.map (·.val)) := by
  induction bytes with
  | nil => rfl
  | cons byte rest isRead =>
    rw [List.length_cons] at fitsInLane
    rw [List.map_cons, List.map_cons, BitVec.fromLEBytes, laneOfBytes, ← isRead (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro bit isBit
    have isSameBit : byte.val.testBit bit = byte.bv.getLsbD bit := rfl
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, List.length_cons, List.length_map, isSameBit]
    by_cases isInByte : bit < 8
    · have isInside : bit < 8 * (rest.length + 1) := by omega
      simp [isInByte, isBit, isInside]
    · have isOutside : byte.bv.getLsbD bit = false := BitVec.getLsbD_of_ge _ _ (by scalar_tac)
      by_cases isInside : bit < 8 * (rest.length + 1)
      · have isInRest : bit - 8 < 8 * (rest.length + 1) := by omega
        have isInWord : bit - 8 < 64 := by omega
        simp [isInByte, isBit, isInside, isOutside, isInRest, isInWord]
      · have isPast : (BitVec.fromLEBytes (rest.map (·.bv))).getLsbD (bit - 8) = false :=
          BitVec.getLsbD_of_ge _ _ (by rw [List.length_map]; omega)
        simp [isInside, isOutside, isPast]

/-- Eight bytes, written out as the crate reads them. -/
theorem eightBytes_oneByOne (bytes : List U8) (isLane : bytes.length = 8) :
    bytes = [bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]] := by
  match bytes, isLane with
  | [_, _, _, _, _, _, _, _], _ => rfl

@[step]
theorem laneOfBytes_spec (bytes : Slice U8) (isLane : bytes.val.length = 8) :
    keccak.lane_of_bytes bytes ⦃ (lane : U64) => lane.bv = laneOfBytes (bytesOf bytes) ⦄ := by
  unfold keccak.lane_of_bytes
  step*
  rw [bytesOf, eightBytes_oneByOne bytes.val isLane, ← fromLEBytes_eq _ (by simp)]
  simp only [*]
  rfl

/-- The bytes that the state has just taken are counted, and the state is permuted when they end the block. -/
theorem advance_spec (xored : keccak.Shake256) (count : Usize) (message added : List Nat)
    (isCount : added.length = count.val) (isPosition : xored.block_position.val = message.length % shakeRateBytes)
    (fitsInBlock : message.length % shakeRateBytes + added.length ≤ shakeRateBytes)
    (isXored : lanesOf xored.state =
      xorBytesFrom (absorbedState message) (message.length % shakeRateBytes) added) :
    keccak.Shake256.advance xored count ⦃ (result : keccak.Shake256) => HasAbsorbed result (message ++ added) ⦄ := by
  unfold keccak.Shake256.advance keccak.SHAKE256_RATE_BYTES
  have isAppended := absorbedState_append message added fitsInBlock
  have addedLength : (message ++ added).length = message.length + added.length := List.length_append
  have isPlace : xored.block_position.val = message.length % 136 := isPosition
  have isRate : shakeRateBytes = 136 := rfl
  step as ⟨next, isNext⟩
  split
  case isTrue isFull =>
    have nextValue : next.val = 136 := by rw [isFull]; rfl
    rw [ite_eq_left (by omega)] at isAppended
    step as ⟨permuted, isPermuted⟩
    refine ⟨by simp only [isPermuted, isXored, isAppended], ?_⟩
    rw [addedLength]
    show 0 = _
    simp only [shakeRateBytes]
    omega
  case isFalse isNotFull =>
    have nextValue : next.val ≠ 136 := fun isLast => isNotFull (UScalar.eq_of_val_eq isLast)
    rw [ite_eq_right (by omega)] at isAppended
    rw [WP.spec_ok]
    refine ⟨by simp only [isXored, isAppended], ?_⟩
    rw [addedLength]
    simp only [shakeRateBytes]
    omega

@[step]
theorem absorbByte_spec (sponge : keccak.Shake256) (byte : U8) (message : List Nat)
    (hasAbsorbed : HasAbsorbed sponge message) :
    keccak.Shake256.absorb_byte sponge byte ⦃ (result : keccak.Shake256) =>
      HasAbsorbed result (message ++ [byte.val]) ⦄ := by
  unfold keccak.Shake256.absorb_byte
  obtain ⟨sameState, samePosition⟩ := hasAbsorbed
  have positionFits : message.length % shakeRateBytes < shakeRateBytes := Nat.mod_lt _ (by decide)
  step as ⟨xored, isXored, samePlace⟩
  apply advance_spec _ _ message [byte.val] rfl (by rw [samePlace, samePosition]) positionFits
  rw [isXored, sameState, samePosition, xorBytesFrom_single]

@[step]
theorem absorbLane_spec (sponge : keccak.Shake256) (lane : U64) (message bytes : List Nat)
    (hasAbsorbed : HasAbsorbed sponge message) (beginsLane : sponge.block_position.val % 8 = 0)
    (isWhole : bytes.length = 8) (isLane : lane.bv = laneOfBytes bytes) :
    keccak.Shake256.absorb_lane sponge lane ⦃ (result : keccak.Shake256) =>
      HasAbsorbed result (message ++ bytes) ⦄ := by
  unfold keccak.Shake256.absorb_lane keccak.LANE_BYTES
  obtain ⟨sameState, samePosition⟩ := hasAbsorbed
  have positionFits : message.length % shakeRateBytes < shakeRateBytes := Nat.mod_lt _ (by decide)
  simp only [shakeRateBytes] at positionFits samePosition
  step as ⟨place, isPlace⟩
  step as ⟨current, isCurrent⟩
  step as ⟨mixed, _, isMixed⟩
  step as ⟨written, isWritten⟩
  apply advance_spec { sponge with state := written } 8#usize message bytes (by rw [isWhole]; rfl) samePosition
    (by simp only [shakeRateBytes]; omega)
  have isPosition : message.length % shakeRateBytes = 8 * place.val := by
    simp only [shakeRateBytes]
    omega
  have hasLanes := absorbedState_length message
  rw [isPosition, xorBytesFrom_lane _ _ _ hasLanes isWhole]
  apply lanesOf_eq _ _ (xorLane_length _ _ _)
  intro other isOther
  rw [isWritten, setWord_getElem! _ _ _ _ (by scalar_tac), xorLane_getD _ _ _ _ isOther, ← sameState,
    lanesOf_getD _ _ isOther]
  split
  case isTrue isHere =>
    rw [isHere, ← isLane, ← getElem_at sponge.state place _ rfl (by scalar_tac), ← isCurrent]
    exact isMixed
  case isFalse isNotHere =>
    rfl

@[step]
theorem absorb_spec (sponge : keccak.Shake256) (message : List Nat) (bytes : Slice U8)
    (hasAbsorbed : HasAbsorbed sponge message) :
    keccak.Shake256.absorb sponge bytes ⦃ (result : keccak.Shake256) =>
      HasAbsorbed result (message ++ bytesOf bytes) ⦄ := by
  unfold keccak.Shake256.absorb keccak.Shake256.absorb_loop
  apply loop.spec_decr_nat
    (measure := fun ((_, read) : keccak.Shake256 × Usize) => bytes.val.length - read.val)
    (inv := fun ((current, read) : keccak.Shake256 × Usize) =>
      read.val ≤ bytes.val.length ∧ HasAbsorbed current (message ++ (bytesOf bytes).take read.val))
  · intro (current, read) invariant
    unfold keccak.Shake256.absorb_loop.body keccak.LANE_BYTES
    simp only at *
    obtain ⟨isRead, readAbsorbed⟩ := invariant
    split
    case isTrue isInside =>
      have isInSlice : read.val < bytes.val.length := by scalar_tac
      step as ⟨offset, isOffset⟩
      split
      case isTrue beginsLane =>
        step as ⟨missing, isMissing⟩
        split
        case isTrue isLong =>
          step as ⟨next, isNext⟩
          step as ⟨piece, isPiece, pieceLength⟩
          step as ⟨lane, isLane⟩
          step with absorbLane_spec current lane _ (bytesOf piece) readAbsorbed (by scalar_tac)
            (by rw [bytesOf_length]; scalar_tac) isLane as ⟨absorbed, isAbsorbed⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [isNext] at isPiece
          rwa [isNext, bytesOf_take_slice _ _ _ _ isPiece, ← List.append_assoc]
        case isFalse isShort =>
          step as ⟨byte, isByte⟩
          step as ⟨absorbed, isAbsorbed⟩
          step as ⟨next, isNext⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rwa [isNext, bytesOf_take_succ _ _ isInSlice, ← isByte, ← List.append_assoc]
      case isFalse isInsideLane =>
        step as ⟨byte, isByte⟩
        step as ⟨absorbed, isAbsorbed⟩
        step as ⟨next, isNext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rwa [isNext, bytesOf_take_succ _ _ isInSlice, ← isByte, ← List.append_assoc]
    case isFalse isOutside =>
      rw [WP.spec_ok]
      have isAll : read.val = bytes.val.length := by scalar_tac
      rwa [isAll, ← bytesOf_length, List.take_length] at readAbsorbed
  · simpa using hasAbsorbed

/-- The byte at a place of a slice, once another one is written. -/
theorem setByte_slice_getElem! (bytes : Slice U8) (written : Usize) (byte : U8) (place : Nat)
    (isWritten : written.val < bytes.val.length) :
    (bytes.set written byte).val[place]! = if place = written.val then byte else bytes.val[place]! := by
  rw [Slice.set_val_eq]
  split
  · simp_all
  · simp_all

/-- The lowest byte of a word. -/
@[step]
theorem lowByte_spec (word : U64) : limb_layout.low_byte word ⦃ (byte : U8) => byte.val = word.val % 2 ^ 8 ⦄ := by
  unfold limb_layout.low_byte
  step as ⟨masked, isMasked⟩
  rw [UScalar.cast_val_eq, isMasked, and_mask_val (bits := 8) rfl]
  exact Nat.mod_mod_of_dvd _ (by simp)

/-- What the squeezing loop has written: the bytes of the state, block after block. -/
def HasSqueezed (padded : List Lane) (output written : Slice U8) (count : Nat) : Prop :=
  written.val.length = output.val.length ∧ ∀ place : Nat, place < count →
    (written.val[place]!).val = stateByte (keccakF^[place / shakeRateBytes] padded) (place % shakeRateBytes)

theorem squeezeLoop_spec (start : Array U64 25#usize) (output : Slice U8) (padded : List Lane)
    (isStart : lanesOf start = padded) :
    keccak.Shake256.squeeze_loop start output 0#usize 0#usize ⦃ (written : Slice U8) =>
      HasSqueezed padded output written output.val.length ⦄ := by
  unfold keccak.Shake256.squeeze_loop
  apply loop.spec_decr_nat
    (measure := fun ((_, _, _, done) : Array U64 25#usize × Slice U8 × Usize × Usize) =>
      output.val.length - done.val)
    (inv := fun ((current, written, position, done) : Array U64 25#usize × Slice U8 × Usize × Usize) =>
      ∃ blocks : Nat, done.val = shakeRateBytes * blocks + position.val ∧ position.val ≤ shakeRateBytes ∧
        lanesOf current = keccakF^[blocks] padded ∧ done.val ≤ output.val.length ∧
        HasSqueezed padded output written done.val)
  · intro (current, written, position, done) invariant
    unfold keccak.Shake256.squeeze_loop.body keccak.LANE_BYTES
    simp only at *
    obtain ⟨blocks, isDone, positionFits, isCurrent, isDoneInside, writtenLength, isWritten⟩ := invariant
    simp only [shakeRateBytes] at isDone positionFits
    split
    case isTrue isInside =>
      apply WP.spec_bind (Pₘ := fun ((next, nextPosition) : Array U64 25#usize × Usize) =>
        ∃ nextBlocks : Nat, done.val = 136 * nextBlocks + nextPosition.val ∧ nextPosition.val < 136 ∧
          lanesOf next = keccakF^[nextBlocks] padded)
      · split
        case isTrue isLast =>
          have lastValue : position.val = 136 := by
            rw [isLast]
            unfold keccak.SHAKE256_RATE_BYTES
            rfl
          step as ⟨permuted, isPermuted⟩
          refine ⟨blocks + 1, ?_, by decide, ?_⟩
          · show done.val = 136 * (blocks + 1) + 0
            omega
          · rw [isPermuted, isCurrent, Function.iterate_succ_apply']
        case isFalse isNotLast =>
          have notLastValue : position.val ≠ 136 := by
            intro isLast
            apply isNotLast
            apply UScalar.eq_of_val_eq
            rw [isLast]
            unfold keccak.SHAKE256_RATE_BYTES
            rfl
          rw [WP.spec_ok]
          exact ⟨blocks, isDone, by omega, isCurrent⟩
      · intro (next, nextPosition) ⟨nextBlocks, isNextDone, nextPositionFits, isNext⟩
        step*
        have isBlock : done.val / shakeRateBytes = nextBlocks := by
          simp only [shakeRateBytes]
          omega
        have isPlace : done.val % shakeRateBytes = nextPosition.val := by
          simp only [shakeRateBytes]
          omega
        refine ⟨⟨nextBlocks, by simp only [shakeRateBytes]; omega, by simp only [shakeRateBytes]; omega, isNext,
          by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
        · rw [s_post, Slice.set_val_eq, List.length_set, writtenLength]
        · intro place isBelow
          rw [s_post, setByte_slice_getElem! _ _ _ _ (by scalar_tac)]
          split
          case isTrue isHere =>
            rw [isHere, isBlock, isPlace, ← isNext, stateByte, lanesOf_getD _ _ (by omega), i7_post, i6_post,
              i3_post, getElem_at _ _ _ i2_post, i5_post, i4_post, BitVec.toNat_ushiftRight]
            rfl
          case isFalse isNotHere =>
            exact isWritten place (by scalar_tac)
    case isFalse isOutside =>
      rw [WP.spec_ok]
      have isAll : done.val = output.val.length := by scalar_tac
      exact ⟨writtenLength, by rw [← isAll]; exact isWritten⟩
  · exact ⟨0, rfl, by decide, isStart, by simp, rfl, fun place isPlace => absurd isPlace (by simp)⟩

@[step]
theorem squeeze_spec (sponge : keccak.Shake256) (message : List Nat) (output : Slice U8)
    (hasAbsorbed : HasAbsorbed sponge message) :
    keccak.Shake256.squeeze sponge output ⦃ (written : Slice U8) =>
      bytesOf written = shake256 message output.val.length ⦄ := by
  unfold keccak.Shake256.squeeze keccak.PADDING_FIRST_BYTE keccak.PADDING_LAST_BYTE keccak.SHAKE256_RATE_BYTES
  have positionFits : sponge.block_position.val < shakeRateBytes := by
    rw [hasAbsorbed.2]
    exact Nat.mod_lt _ (by decide)
  step as ⟨padded, isPadded, samePlace⟩
  step as ⟨last, isLast⟩
  have lastFits : last.val < shakeRateBytes := by
    rw [isLast]
    decide
  step as ⟨closed, isClosed, _⟩
  step as ⟨permuted, isPermuted⟩
  have isFinal : lanesOf permuted = absorbBlocks zeroState (message ++ shakePadding message.length) := by
    rw [absorbBlocks_padded, isPermuted, isClosed, isPadded, hasAbsorbed.1, hasAbsorbed.2, isLast]
    rfl
  apply WP.spec_mono (squeezeLoop_spec permuted output _ isFinal)
  intro written ⟨writtenLength, isWritten⟩
  apply List.ext_getElem (by rw [bytesOf_length, writtenLength, shake256_length])
  intro place isInWritten isInOutput
  have isPlace : place < output.val.length := by rwa [shake256_length] at isInOutput
  have isByte := shake256_getD message output.val.length place isPlace
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem isInOutput, Option.getD_some] at isByte
  rw [isByte, ← isWritten place isPlace, getElem!_pos written.val place (by rwa [bytesOf_length] at isInWritten)]
  simp only [bytesOf, List.getElem_map]

end P521Schnorr.Rust
