/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Shake
public import Mathlib.Logic.Function.Iterate

/-!
# The sponge of SHAKE256 read byte after byte

FIPS 202 absorbs whole blocks. The library XORs one byte at a time into the state, the crate one byte or the eight
bytes of a lane; both permute the state when a block is full, then XOR the padding as two bytes. This file shows
that these ways give the same state and the same output; it speaks of the specification only.
-/

@[expose] public section

namespace P521Schnorr.Rust

/-- Bytes XORed one after the other into a state, from `position` on. -/
def xorBytesFrom (state : List Lane) (position : Nat) : List Nat → List Lane
  | [] => state
  | byte :: rest => xorBytesFrom (xorByte state position byte) (position + 1) rest

/-- The bytes of a message that fill whole blocks. -/
def fullBlocksLength (message : List Nat) : Nat := message.length / shakeRateBytes * shakeRateBytes

/-- The state of a sponge that absorbed a message and was not padded yet: the full blocks absorbed, then the
bytes of the last block XORed in. -/
def absorbedState (message : List Nat) : List Lane :=
  xorBytesFrom (absorbBlocks zeroState (message.take (fullBlocksLength message))) 0
    (message.drop (fullBlocksLength message))

theorem xorBytesFrom_append (state : List Lane) (position : Nat) (first second : List Nat) :
    xorBytesFrom state position (first ++ second) =
      xorBytesFrom (xorBytesFrom state position first) (position + first.length) second := by
  induction first generalizing state position with
  | nil => rfl
  | cons byte rest isAppended =>
    simp only [List.cons_append, xorBytesFrom, isAppended, List.length_cons]
    congr 1
    omega

theorem xorByte_length (state : List Lane) (position byte : Nat) : (xorByte state position byte).length = 25 := by
  simp [xorByte]

/-- XORing a zero byte changes nothing. -/
theorem xorByte_zero (state : List Lane) (position : Nat) (hasLength : state.length = 25) :
    xorByte state position 0 = state := by
  apply List.ext_getElem (by rw [xorByte_length, hasLength])
  intro place isInResult isInState
  simp only [xorByte, List.getElem_map, List.getElem_range]
  simp [List.getD_eq_getElem?_getD, isInState]

/-- Two bytes XORed at the same place are their XOR. -/
theorem xorByte_xorByte (state : List Lane) (position first second : Nat) :
    xorByte (xorByte state position first) position second = xorByte state position (first ^^^ second) := by
  apply List.ext_getElem (by rw [xorByte_length, xorByte_length])
  intro place isInLeft isInRight
  have isPlace : place < 25 := by rwa [xorByte_length] at isInLeft
  simp only [xorByte, List.getElem_map, List.getElem_range]
  by_cases isLane : place = position / 8
  · simp only [isLane, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      (by omega : position / 8 < 25), Option.map_some, Option.getD_some]
    rw [BitVec.xor_assoc, ← BitVec.shiftLeft_xor_distrib, BitVec.ofNat_xor]
  · simp [isLane, List.getD_eq_getElem?_getD, isPlace]

theorem xorBytesFrom_single (state : List Lane) (position byte : Nat) :
    xorBytesFrom state position [byte] = xorByte state position byte := rfl

/-- Zero bytes change nothing. -/
theorem xorBytesFrom_zeros (state : List Lane) (position count : Nat) (hasLength : state.length = 25) :
    xorBytesFrom state position (List.replicate count 0) = state := by
  induction count generalizing state position with
  | zero => rfl
  | succ count isUnchanged =>
    rw [List.replicate_succ, xorBytesFrom, xorByte_zero _ _ hasLength, isUnchanged _ _ hasLength]

theorem xorBytesFrom_length (state : List Lane) (position : Nat) (bytes : List Nat)
    (hasLength : state.length = 25) : (xorBytesFrom state position bytes).length = 25 := by
  induction bytes generalizing state position with
  | nil => exact hasLength
  | cons byte rest isKept => exact isKept _ _ (xorByte_length _ _ _)

/-- `xorBlock` reads the bytes of the block in order. -/
theorem foldl_xorByte (block : List Nat) (state : List Lane) (start : Nat) (rest : List Nat)
    (isRest : ∀ offset, (isInside : offset < rest.length) → block.getD (start + offset) 0 = rest[offset]) :
    (List.range' start rest.length).foldl (fun state position => xorByte state position (block.getD position 0))
      state = xorBytesFrom state start rest := by
  induction rest generalizing state start with
  | nil => rfl
  | cons byte rest isRead =>
    rw [List.length_cons, List.range'_succ, List.foldl_cons, xorBytesFrom]
    have isFirst := isRest 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at isFirst
    rw [isFirst]
    apply isRead
    intro offset isInside
    have isNext := isRest (offset + 1) (by simp [isInside])
    rwa [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at isNext

theorem xorBlock_eq (state : List Lane) (block : List Nat) (isBlock : block.length = shakeRateBytes) :
    xorBlock state block = xorBytesFrom state 0 block := by
  rw [xorBlock, List.range_eq_range', ← isBlock]
  apply foldl_xorByte
  intro offset isInside
  simp [List.getD_eq_getElem?_getD, isInside]

/-! ## Blocks -/

theorem pieces_append {α : Type} (size : Nat) (first second : List α) (count otherCount : Nat)
    (isFull : first.length = size * count) :
    pieces size (first ++ second) (count + otherCount) = pieces size first count ++ pieces size second otherCount := by
  induction count generalizing first with
  | zero =>
    have isEmpty : first = [] := List.eq_nil_of_length_eq_zero (by simpa using isFull)
    subst isEmpty
    simp [pieces]
  | succ count isSplit =>
    rw [Nat.add_right_comm, pieces, pieces]
    have isLong : size ≤ first.length := by rw [isFull]; exact Nat.le_mul_of_pos_right size (by omega)
    rw [List.take_append_of_le_length isLong, List.drop_append_of_le_length isLong,
      isSplit _ (by rw [List.length_drop, isFull, Nat.mul_succ]; omega)]
    rfl

theorem pieces_one {α : Type} (size : Nat) (block : List α) (isBlock : block.length = size) :
    pieces size block 1 = [block] := by
  simp [pieces, ← isBlock]

/-- Absorbing whole blocks, then one block more. -/
theorem absorbBlocks_append_block (state : List Lane) (blocks block : List Nat)
    (isWhole : blocks.length % shakeRateBytes = 0) (isBlock : block.length = shakeRateBytes) :
    absorbBlocks state (blocks ++ block) = keccakF (xorBlock (absorbBlocks state blocks) block) := by
  have isFull : blocks.length = shakeRateBytes * (blocks.length / shakeRateBytes) := by
    have := Nat.div_add_mod blocks.length shakeRateBytes
    omega
  have isCount : (blocks ++ block).length / shakeRateBytes = blocks.length / shakeRateBytes + 1 := by
    rw [List.length_append, isBlock, Nat.add_div_right _ (by decide)]
  rw [absorbBlocks, absorbBlocks, isCount, pieces_append _ _ _ _ _ isFull, pieces_one _ _ isBlock,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Lengths -/

theorem keccakF_length (state : List Lane) : (keccakF state).length = 25 := by
  rw [keccakF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, keccakRound, iota,
    stateOfLanes]
  simp

theorem absorbBlocks_length (state : List Lane) (padded : List Nat) (hasLength : state.length = 25) :
    (absorbBlocks state padded).length = 25 := by
  rw [absorbBlocks]
  generalize pieces shakeRateBytes padded (padded.length / shakeRateBytes) = blocks
  induction blocks generalizing state with
  | nil => exact hasLength
  | cons block rest isKept => exact isKept _ (keccakF_length _)

theorem absorbedState_length (message : List Nat) : (absorbedState message).length = 25 := by
  rw [absorbedState]
  exact xorBytesFrom_length _ _ _ (absorbBlocks_length _ _ (by simp [zeroState]))

/-! ## Absorbing a few bytes -/

theorem fullBlocksLength_le (message : List Nat) : fullBlocksLength message ≤ message.length := by
  rw [fullBlocksLength]
  exact Nat.div_mul_le_self _ _

theorem drop_fullBlocksLength_length (message : List Nat) :
    (message.drop (fullBlocksLength message)).length = message.length % shakeRateBytes := by
  rw [List.length_drop, fullBlocksLength]
  have := Nat.div_add_mod message.length shakeRateBytes
  rw [Nat.mul_comm] at this
  omega

theorem take_fullBlocksLength_whole (message : List Nat) :
    (message.take (fullBlocksLength message)).length % shakeRateBytes = 0 := by
  rw [List.length_take, Nat.min_eq_left (fullBlocksLength_le message), fullBlocksLength]
  exact Nat.mul_mod_left _ _

/-- A few bytes more, none of them past the end of the block: XORed at their places, and the block permuted when they
end it. -/
theorem absorbedState_append (message added : List Nat)
    (fitsInBlock : message.length % shakeRateBytes + added.length ≤ shakeRateBytes) :
    absorbedState (message ++ added) =
      if message.length % shakeRateBytes + added.length = shakeRateBytes then
        keccakF (xorBytesFrom (absorbedState message) (message.length % shakeRateBytes) added)
      else xorBytesFrom (absorbedState message) (message.length % shakeRateBytes) added := by
  have isSplit := Nat.div_add_mod message.length shakeRateBytes
  have isRest := Nat.mod_lt message.length (by decide : shakeRateBytes > 0)
  have tailLength := drop_fullBlocksLength_length message
  have isWhole := take_fullBlocksLength_whole message
  have isBelow := fullBlocksLength_le message
  split
  case isTrue isFull =>
    have isLonger : fullBlocksLength (message ++ added) = message.length + added.length := by
      rw [fullBlocksLength, List.length_append]
      simp only [shakeRateBytes] at *
      omega
    have isAll : message ++ added =
        message.take (fullBlocksLength message) ++ (message.drop (fullBlocksLength message) ++ added) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [absorbedState, isLonger, List.take_of_length_le (by simp), List.drop_of_length_le (by simp),
      xorBytesFrom, isAll, absorbBlocks_append_block _ _ _ isWhole (by rw [List.length_append, tailLength]; simpa),
      xorBlock_eq _ _ (by rw [List.length_append, tailLength]; simpa), xorBytesFrom_append, tailLength,
      Nat.zero_add, absorbedState]
  case isFalse isNotFull =>
    have isSame : fullBlocksLength (message ++ added) = fullBlocksLength message := by
      rw [fullBlocksLength, fullBlocksLength, List.length_append]
      congr 1
      simp only [shakeRateBytes] at *
      omega
    rw [absorbedState, isSame, List.take_append_of_le_length isBelow, List.drop_append_of_le_length isBelow,
      xorBytesFrom_append, drop_fullBlocksLength_length, Nat.zero_add, absorbedState]

/-! ## Absorbing the eight bytes of a lane -/

/-- The lane of a few bytes, eight at most, the first one weighing the least. -/
def laneOfBytes : List Nat → Lane
  | [] => 0
  | byte :: rest => BitVec.ofNat 64 byte ^^^ laneOfBytes rest <<< 8

/-- A lane XORed into the state at a place. -/
def xorLane (state : List Lane) (place : Nat) (lane : Lane) : List Lane :=
  (List.range 25).map fun other => if other = place then state.getD other 0 ^^^ lane else state.getD other 0

theorem xorLane_length (state : List Lane) (place : Nat) (lane : Lane) : (xorLane state place lane).length = 25 := by
  simp [xorLane]

/-- The lane of `xorLane` at a place. -/
theorem xorLane_getD (state : List Lane) (place other : Nat) (lane : Lane) (isPlace : other < 25) :
    (xorLane state place lane).getD other 0 =
      if other = place then state.getD other 0 ^^^ lane else state.getD other 0 := by
  simp [xorLane, List.getD_eq_getElem?_getD, isPlace]

theorem xorLane_zero (state : List Lane) (place : Nat) (hasLength : state.length = 25) :
    xorLane state place 0 = state := by
  apply List.ext_getElem (by rw [xorLane_length, hasLength])
  intro other isInResult isInState
  simp [xorLane, List.getD_eq_getElem?_getD, isInState]

/-- Two lanes XORed at the same place are their XOR. -/
theorem xorLane_xorLane (state : List Lane) (place : Nat) (first second : Lane) :
    xorLane (xorLane state place first) place second = xorLane state place (first ^^^ second) := by
  apply List.ext_getElem (by rw [xorLane_length, xorLane_length])
  intro other isInLeft isInRight
  have isOther : other < 25 := by rwa [xorLane_length] at isInLeft
  by_cases isPlace : other = place
  · subst isPlace
    simp [xorLane, List.getD_eq_getElem?_getD, isOther, BitVec.xor_assoc]
  · simp [xorLane, List.getD_eq_getElem?_getD, isOther, isPlace]

/-- Bytes XORed one after the other inside a lane are XORed as one lane. -/
theorem xorBytesFrom_insideLane (state : List Lane) (place offset : Nat) (bytes : List Nat)
    (hasLength : state.length = 25) (fitsInLane : offset + bytes.length ≤ 8) :
    xorBytesFrom state (8 * place + offset) bytes = xorLane state place (laneOfBytes bytes <<< (8 * offset)) := by
  induction bytes generalizing state offset with
  | nil =>
    have isZero : (0 : Lane) <<< (8 * offset) = 0 := BitVec.zero_shiftLeft _
    rw [xorBytesFrom, laneOfBytes, isZero, xorLane_zero _ _ hasLength]
  | cons byte rest isXored =>
    rw [List.length_cons] at fitsInLane
    have isFirst : xorByte state (8 * place + offset) byte =
        xorLane state place (BitVec.ofNat 64 byte <<< (8 * offset)) := by
      rw [xorByte, xorLane, (by omega : (8 * place + offset) / 8 = place),
        (by omega : (8 * place + offset) % 8 = offset)]
    rw [xorBytesFrom, Nat.add_assoc, isXored _ _ (xorByte_length _ _ _) (by omega), isFirst, xorLane_xorLane,
      laneOfBytes, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add, Nat.mul_add, Nat.mul_one,
      Nat.add_comm 8 (8 * offset)]

/-- The bytes of a whole lane, XORed one after the other. -/
theorem xorBytesFrom_lane (state : List Lane) (place : Nat) (bytes : List Nat) (hasLength : state.length = 25)
    (isLane : bytes.length = 8) :
    xorBytesFrom state (8 * place) bytes = xorLane state place (laneOfBytes bytes) := by
  rw [← Nat.add_zero (8 * place), xorBytesFrom_insideLane _ _ _ _ hasLength (by omega), Nat.mul_zero,
    BitVec.shiftLeft_zero]

/-! ## The padding -/

/-- The padding and the last permutation, as the crate does them: `0x1F` at the next place, `0x80` at the
last place of the block. -/
theorem absorbBlocks_padded (message : List Nat) :
    absorbBlocks zeroState (message ++ shakePadding message.length) =
      keccakF (xorByte (xorByte (absorbedState message) (message.length % shakeRateBytes) 0x1F)
        (shakeRateBytes - 1) 0x80) := by
  have tailLength := drop_fullBlocksLength_length message
  have isRest := Nat.mod_lt message.length (by decide : shakeRateBytes > 0)
  have paddingLength : (shakePadding message.length).length = shakeRateBytes - message.length % shakeRateBytes := by
    rw [shakePadding]
    split <;> simp <;> omega
  have isAll : message ++ shakePadding message.length = message.take (fullBlocksLength message) ++
      (message.drop (fullBlocksLength message) ++ shakePadding message.length) := by
    rw [← List.append_assoc, List.take_append_drop]
  have isBlock : (message.drop (fullBlocksLength message) ++ shakePadding message.length).length = shakeRateBytes := by
    rw [List.length_append, tailLength, paddingLength]
    omega
  rw [isAll, absorbBlocks_append_block _ _ _ (take_fullBlocksLength_whole message) isBlock, xorBlock_eq _ _ isBlock,
    xorBytesFrom_append, tailLength, Nat.zero_add, ← absorbedState]
  congr 1
  rw [shakePadding]
  split
  case isTrue isLast =>
    rw [xorBytesFrom_single,
      (by simp only [shakeRateBytes] at *; omega : shakeRateBytes - 1 = message.length % shakeRateBytes),
      xorByte_xorByte]
    rfl
  case isFalse isNotLast =>
    rw [xorBytesFrom_append, xorBytesFrom_append, xorBytesFrom_single, xorBytesFrom_single,
      xorBytesFrom_zeros _ _ _ (xorByte_length _ _ _)]
    congr 1
    simp only [List.length_cons, List.length_nil, List.length_replicate, List.length_append]
    simp only [shakeRateBytes] at *
    omega

/-! ## Squeezing -/

theorem squeezeBlocks_length (state : List Lane) (count : Nat) :
    (squeezeBlocks state count).length = shakeRateBytes * count := by
  induction count generalizing state with
  | zero => rfl
  | succ count isLength => simp [squeezeBlocks, isLength, Nat.mul_succ, Nat.add_comm]

/-- Byte `position` of the output: a byte of the state, permuted once per block before it. -/
theorem squeezeBlocks_getD (state : List Lane) (count position : Nat) (isInside : position < shakeRateBytes * count) :
    (squeezeBlocks state count).getD position 0 =
      stateByte (keccakF^[position / shakeRateBytes] state) (position % shakeRateBytes) := by
  induction count generalizing state position with
  | zero => omega
  | succ count isByte =>
    rw [squeezeBlocks, List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases isFirstBlock : position < shakeRateBytes
    · simp [isFirstBlock, Nat.div_eq_of_lt isFirstBlock, Nat.mod_eq_of_lt isFirstBlock]
    · have isLater : position - shakeRateBytes < shakeRateBytes * count := by
        rw [Nat.mul_succ] at isInside
        omega
      have laterByte := isByte (keccakF state) _ isLater
      rw [List.getD_eq_getElem?_getD] at laterByte
      simp only [List.length_map, List.length_range, isFirstBlock, ↓reduceIte, laterByte]
      have isBlockAfter : position / shakeRateBytes = (position - shakeRateBytes) / shakeRateBytes + 1 := by
        rw [← Nat.sub_add_cancel (Nat.le_of_not_lt isFirstBlock), Nat.add_div_right _ (by decide),
          Nat.add_sub_cancel]
      rw [isBlockAfter, Function.iterate_succ_apply, ← Nat.mod_eq_sub_mod (Nat.le_of_not_lt isFirstBlock)]

theorem shake256_length (message : List Nat) (outputLength : Nat) :
    (shake256 message outputLength).length = outputLength := by
  rw [shake256, List.length_take, squeezeBlocks_length]
  have := Nat.lt_mul_div_succ outputLength (by decide : 0 < shakeRateBytes)
  omega

/-- Byte `position` of SHAKE256. -/
theorem shake256_getD (message : List Nat) (outputLength position : Nat) (isInside : position < outputLength) :
    (shake256 message outputLength).getD position 0 =
      stateByte (keccakF^[position / shakeRateBytes] (absorbBlocks zeroState (message ++ shakePadding message.length)))
        (position % shakeRateBytes) := by
  rw [shake256, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left isInside, ← List.getD_eq_getElem?_getD,
    squeezeBlocks_getD]
  have := Nat.lt_mul_div_succ outputLength (by decide : 0 < shakeRateBytes)
  omega

end P521Schnorr.Rust
