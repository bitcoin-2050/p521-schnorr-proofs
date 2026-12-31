/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module

/-!
# SHAKE256

SHAKE256 as FIPS 202 (August 2015) writes it, for messages made of bytes. Section and algorithm numbers
refer to it. The state is read lane by lane: lane `(x, y)` holds the bits `A[x, y, z]` for `z` from 0 to 63,
bit `z` of the lane being `A[x, y, z]` (sections 3.1.2 and 3.1.3). The constants of the steps rho and iota
are computed here by Algorithms 2 and 5, not copied from a table.

It imports nothing, so that another prover can read these statements without a library.
-/

@[expose] public section

namespace P521Schnorr

/-- A lane: the 64 bits `A[x, y, 0]` to `A[x, y, 63]`; `w = 64` for Keccak-p[1600] (Table 1). -/
abbrev Lane := BitVec 64

/-! ## The state (section 3.1) -/

/-- Lane `(x, y)` of a state of 25 lanes, `x` and `y` taken modulo 5. Lane `(x, y)` is at place `x + 5 y`,
as the string of section 3.1.2 orders them. -/
def laneAt (state : List Lane) (x y : Nat) : Lane := state.getD (x % 5 + 5 * (y % 5)) 0

/-- The state whose lane `(x, y)` is `laneOf x y`. -/
def stateOfLanes (laneOf : Nat → Nat → Lane) : List Lane :=
  (List.range 25).map fun place => laneOf (place % 5) (place / 5)

/-! ## The five steps (section 3.2) -/

/-- `C[x]` of Algorithm 1: the parity of column `x`. -/
def columnParity (state : List Lane) (x : Nat) : Lane :=
  laneAt state x 0 ^^^ laneAt state x 1 ^^^ laneAt state x 2 ^^^ laneAt state x 3 ^^^ laneAt state x 4

/-- `D[x]` of Algorithm 1: `D[x, z] = C[x - 1, z] ⊕ C[x + 1, z - 1]`, where `C[x + 1, z - 1]` is bit `z` of
lane `C[x + 1]` rotated left by one. -/
def thetaCorrection (state : List Lane) (x : Nat) : Lane :=
  columnParity state (x + 4) ^^^ (columnParity state (x + 1)).rotateLeft 1

/-- θ, Algorithm 1: each bit takes the parities of two columns beside its own. -/
def theta (state : List Lane) : List Lane :=
  stateOfLanes fun x y => laneAt state x y ^^^ thetaCorrection state x

/-- The place `(x, y)` that Algorithm 2 reaches at step `t`: `(1, 0)` first, then `(y, (2 x + 3 y) mod 5)`. -/
def rhoPlace : Nat → Nat × Nat
  | 0 => (1, 0)
  | step + 1 =>
    let (x, y) := rhoPlace step
    (y, (2 * x + 3 * y) % 5)

/-- The offset of lane `(x, y)` in ρ: `(t + 1)(t + 2) / 2` for the step `t` that reaches it, and 0 for the
lane `(0, 0)`, which no step reaches. -/
def rhoOffset (x y : Nat) : Nat :=
  match (List.range 24).find? (fun step => rhoPlace step == (x % 5, y % 5)) with
  | some step => (step + 1) * (step + 2) / 2
  | none => 0

/-- ρ, Algorithm 2: `A'[x, y, z] = A[x, y, (z - offset) mod 64]`, which is lane `(x, y)` rotated left by its
offset. -/
def rho (state : List Lane) : List Lane :=
  stateOfLanes fun x y => (laneAt state x y).rotateLeft (rhoOffset x y)

/-- π, Algorithm 3: `A'[x, y] = A[(x + 3 y) mod 5, x]`. -/
def pi (state : List Lane) : List Lane :=
  stateOfLanes fun x y => laneAt state (x + 3 * y) x

/-- χ, Algorithm 4: `A'[x, y] = A[x, y] ⊕ ((A[x + 1, y] ⊕ 1) · A[x + 2, y])`. -/
def chi (state : List Lane) : List Lane :=
  stateOfLanes fun x y => laneAt state x y ^^^ (~~~laneAt state (x + 1) y &&& laneAt state (x + 2) y)

/-- One step of the register of Algorithm 5, its bits `R[0]` to `R[7]` being the bits of the number:
`R = 0 ‖ R`, then `R[0]`, `R[4]`, `R[5]` and `R[6]` take `R[8]` (the mask `0b1110001`), then `Trunc_8`. -/
def rcRegisterStep (register : Nat) : Nat :=
  let shifted := 2 * register
  let topBit := shifted / 2 ^ 8 % 2
  (shifted ^^^ topBit * 0b1110001) % 2 ^ 8

/-- The register after `steps` steps, from `R = 10000000`: the bit `R[0]` alone. -/
def rcRegister : Nat → Nat
  | 0 => 1
  | steps + 1 => rcRegisterStep (rcRegister steps)

/-- `rc(t)`, Algorithm 5: `R[0]` after `t mod 255` steps. -/
def rcBit (t : Nat) : Nat := rcRegister (t % 255) % 2

/-- `RC` of round `i`, Algorithm 6: bit `2^j - 1` is `rc(j + 7 i)` for `j` from 0 to `ℓ = 6`; the others
are 0. -/
def roundConstant (round : Nat) : Lane :=
  BitVec.ofNat 64 ((List.range 7).foldl (fun value j => value + rcBit (j + 7 * round) * 2 ^ (2 ^ j - 1)) 0)

/-- ι, Algorithm 6: lane `(0, 0)` takes `RC`. -/
def iota (state : List Lane) (round : Nat) : List Lane :=
  stateOfLanes fun x y => if x = 0 ∧ y = 0 then laneAt state 0 0 ^^^ roundConstant round else laneAt state x y

/-- `Rnd(A, i_r)`, section 3.3. -/
def keccakRound (state : List Lane) (round : Nat) : List Lane := iota (chi (pi (rho (theta state)))) round

/-- Keccak-f[1600] = Keccak-p[1600, 24], Algorithm 7 and section 3.4: the rounds `12 + 2ℓ - 24 = 0` to 23. -/
def keccakF (state : List Lane) : List Lane := (List.range 24).foldl keccakRound state

/-! ## The sponge (section 4 and Appendix B) -/

/-- `r` for SHAKE256: `1600 - c` with `c = 512` bits (section 6.2), here in bytes. -/
def shakeRateBytes : Nat := 136

/-- The 25 lanes of the state `0^b`. -/
def zeroState : List Lane := List.replicate 25 0

/-- `count` consecutive pieces of `size` elements. -/
def pieces {α : Type} (size : Nat) (elements : List α) : Nat → List (List α)
  | 0 => []
  | count + 1 => elements.take size :: pieces size (elements.drop size) count

/-- Byte `position` of a block XORed into the state. Its bits are bits `8 position` to `8 position + 7` of the
string, lowest bit first (Appendix B.1, `h2b`): bits `8 (position mod 8)` and above of lane `position / 8`. -/
def xorByte (state : List Lane) (position byte : Nat) : List Lane :=
  (List.range 25).map fun place =>
    if place = position / 8 then state.getD place 0 ^^^ BitVec.ofNat 64 byte <<< (8 * (position % 8))
    else state.getD place 0

/-- `S ⊕ (P_i ‖ 0^c)`, Algorithm 8, step 6, for a block of 136 bytes, byte after byte: the bits after the
block meet zeros and do not change. -/
def xorBlock (state : List Lane) (block : List Nat) : List Lane :=
  (List.range shakeRateBytes).foldl (fun state position => xorByte state position (block.getD position 0)) state

/-- Byte `position` of the state, below the rate: `Trunc_r(S)` read as bytes (Appendix B.1, `b2h`). -/
def stateByte (state : List Lane) (position : Nat) : Nat :=
  (state.getD (position / 8) 0 >>> (8 * (position % 8))).toNat % 2 ^ 8

/-- The bytes that SHAKE256 appends to a message of `length` bytes: `M ‖ 1111 ‖ pad10*1` written in bytes,
as Appendix B.2 gives it: `0x1F`, then zeros, then `0x80` in the last byte of the block, or `0x9F` alone when
one byte is left. -/
def shakePadding (length : Nat) : List Nat :=
  let missing := shakeRateBytes - length % shakeRateBytes
  if missing = 1 then [0x9F] else [0x1F] ++ List.replicate (missing - 2) 0 ++ [0x80]

/-- Algorithm 8, steps 6 and 7: every block of the padded message absorbed. -/
def absorbBlocks (state : List Lane) (padded : List Nat) : List Lane :=
  (pieces shakeRateBytes padded (padded.length / shakeRateBytes)).foldl
    (fun state block => keccakF (xorBlock state block)) state

/-- Algorithm 8, steps 8 to 10: the first `r` bytes of the state, then of its permutation, `count` times. -/
def squeezeBlocks (state : List Lane) : Nat → List Nat
  | 0 => []
  | count + 1 => (List.range shakeRateBytes).map (stateByte state) ++ squeezeBlocks (keccakF state) count

/-- `SHAKE256(M, 8 d)`, section 6.2: the first `outputLength` bytes, for a message `M` of bytes. -/
def shake256 (message : List Nat) (outputLength : Nat) : List Nat :=
  let padded := message ++ shakePadding message.length
  let absorbed := absorbBlocks zeroState padded
  (squeezeBlocks absorbed (outputLength / shakeRateBytes + 1)).take outputLength

end P521Schnorr
