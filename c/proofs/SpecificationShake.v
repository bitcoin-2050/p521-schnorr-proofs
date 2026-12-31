(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The statements of `specification/P521Schnorr/Shake.lean` and `specification/P521Schnorr/Draft.lean`,
   written again for Rocq with the same names in the form of this folder. A lane is a number below 2^64, a
   byte a number below 2^8, a place a natural number. `c/import/SameHash.v` proves that the texts say the same
   thing. *)

From Stdlib Require Import List ZArith Ascii String.
Import ListNotations.
Local Open Scope Z_scope.

(* 2^64: a lane is a number below it. *)
Definition lane_modulus : Z := 2 ^ 64.

(* The state *)

(* Lane (x, y) of a state of 25 lanes, x and y taken modulo 5, at place x + 5 y. *)
Definition lane_at (state : list Z) (x y : nat) : Z := nth (x mod 5 + 5 * (y mod 5))%nat state 0.

(* The state whose lane (x, y) is lane_of x y. *)
Definition state_of_lanes (lane_of : nat -> nat -> Z) : list Z :=
  map (fun place => lane_of (place mod 5)%nat (place / 5)%nat) (seq 0 25).

(* BitVec.rotateLeft of Lean on 64 bits: the shift by the rest modulo 64, and the bits that leave. *)
Definition rotate_left (lane : Z) (bits : nat) : Z :=
  let rotation := Z.of_nat (bits mod 64)%nat in
  Z.lor (Z.shiftl lane rotation mod lane_modulus) (Z.shiftr lane (64 - rotation)).

(* The complement of a lane, ~~~ of Lean on 64 bits. *)
Definition lane_not (lane : Z) : Z := Z.lxor lane (lane_modulus - 1).

(* The five steps *)

Definition column_parity (state : list Z) (x : nat) : Z :=
  Z.lxor (Z.lxor (Z.lxor (Z.lxor (lane_at state x 0) (lane_at state x 1)) (lane_at state x 2))
    (lane_at state x 3)) (lane_at state x 4).

Definition theta_correction (state : list Z) (x : nat) : Z :=
  Z.lxor (column_parity state (x + 4)%nat) (rotate_left (column_parity state (x + 1)%nat) 1).

Definition theta (state : list Z) : list Z :=
  state_of_lanes (fun x y => Z.lxor (lane_at state x y) (theta_correction state x)).

Fixpoint rho_place (step : nat) : nat * nat :=
  match step with
  | O => (1%nat, 0%nat)
  | S earlier => let '(x, y) := rho_place earlier in (y, (2 * x + 3 * y) mod 5)%nat
  end.

Definition rho_offset (x y : nat) : nat :=
  match find (fun step => let '(place_x, place_y) := rho_place step in
                          (Nat.eqb place_x (x mod 5)%nat && Nat.eqb place_y (y mod 5)%nat)%bool) (seq 0 24) with
  | Some step => ((step + 1) * (step + 2) / 2)%nat
  | None => 0%nat
  end.

Definition rho (state : list Z) : list Z :=
  state_of_lanes (fun x y => rotate_left (lane_at state x y) (rho_offset x y)).

Definition pi (state : list Z) : list Z :=
  state_of_lanes (fun x y => lane_at state (x + 3 * y)%nat x).

Definition chi (state : list Z) : list Z :=
  state_of_lanes (fun x y =>
    Z.lxor (lane_at state x y) (Z.land (lane_not (lane_at state (x + 1)%nat y)) (lane_at state (x + 2)%nat y))).

(* 113 is the mask 0b1110001 of the Lean text. *)
Definition rc_register_step (register : Z) : Z :=
  let shifted := 2 * register in
  let top_bit := shifted / 2 ^ 8 mod 2 in
  Z.lxor shifted (top_bit * 113) mod 2 ^ 8.

Fixpoint rc_register (steps : nat) : Z :=
  match steps with
  | O => 1
  | S earlier => rc_register_step (rc_register earlier)
  end.

Definition rc_bit (t : nat) : Z := rc_register (t mod 255)%nat mod 2.

Definition round_constant (round : nat) : Z :=
  fold_left (fun value j => value + rc_bit (j + 7 * round)%nat * 2 ^ (2 ^ Z.of_nat j - 1)) (seq 0 7) 0
    mod lane_modulus.

Definition iota (state : list Z) (round : nat) : list Z :=
  state_of_lanes (fun x y =>
    if (Nat.eqb x 0 && Nat.eqb y 0)%bool then Z.lxor (lane_at state 0 0) (round_constant round)
    else lane_at state x y).

Definition keccak_round (state : list Z) (round : nat) : list Z := iota (chi (pi (rho (theta state)))) round.

Definition keccak_f (state : list Z) : list Z := fold_left keccak_round (seq 0 24) state.

(* The sponge *)

Definition shake_rate_bytes : nat := 136.

Definition zero_state : list Z := repeat 0 25.

Fixpoint pieces {A : Type} (size : nat) (elements : list A) (count : nat) : list (list A) :=
  match count with
  | O => []
  | S rest => firstn size elements :: pieces size (skipn size elements) rest
  end.

Definition xor_byte (state : list Z) (position : nat) (byte : Z) : list Z :=
  map (fun place =>
    if Nat.eqb place (position / 8)%nat then
      Z.lxor (nth place state 0) (Z.shiftl (byte mod lane_modulus) (8 * Z.of_nat (position mod 8)%nat) mod lane_modulus)
    else nth place state 0) (seq 0 25).

Definition xor_block (state : list Z) (block : list Z) : list Z :=
  fold_left (fun state position => xor_byte state position (nth position block 0)) (seq 0 shake_rate_bytes) state.

Definition state_byte (state : list Z) (position : nat) : Z :=
  Z.shiftr (nth (position / 8)%nat state 0) (8 * Z.of_nat (position mod 8)%nat) mod 2 ^ 8.

Definition shake_padding (message_length : nat) : list Z :=
  let missing := (shake_rate_bytes - message_length mod shake_rate_bytes)%nat in
  if Nat.eqb missing 1 then [159] else [31] ++ repeat 0 (missing - 2)%nat ++ [128].

Definition absorb_blocks (state : list Z) (padded : list Z) : list Z :=
  fold_left (fun state block => keccak_f (xor_block state block))
    (pieces shake_rate_bytes padded (List.length padded / shake_rate_bytes)%nat) state.

Fixpoint squeeze_blocks (state : list Z) (count : nat) : list Z :=
  match count with
  | O => []
  | S rest => map (state_byte state) (seq 0 shake_rate_bytes) ++ squeeze_blocks (keccak_f state) rest
  end.

Definition shake256 (message : list Z) (output_length : nat) : list Z :=
  let padded := message ++ shake_padding (List.length message) in
  let absorbed := absorb_blocks zero_state padded in
  firstn output_length (squeeze_blocks absorbed (output_length / shake_rate_bytes + 1)%nat).

(* The hashes of draft 6 of libp521 *)

Definition ascii_bytes (text : string) : list Z :=
  map (fun character => Z.of_nat (nat_of_ascii character)) (list_ascii_of_string text).

Definition u64_bytes (value : Z) : list Z :=
  map (fun position => value / 2 ^ (8 * Z.of_nat position) mod 2 ^ 8) (rev (seq 0 8)).

Definition framed_field (field : list Z) : list Z := u64_bytes (Z.of_nat (List.length field)) ++ field.

Definition profile_name : list Z := ascii_bytes "libp521/v6".

Definition hash_name : list Z := ascii_bytes "SHAKE256".

Definition draft_hash (output_length : nat) (tag : list Z) (fields : list (list Z)) : list Z :=
  shake256 (framed_field profile_name ++ framed_field hash_name ++ framed_field tag ++
    u64_bytes (Z.of_nat output_length) ++ List.concat (map framed_field fields)) output_length.

Definition challenge_tag : list Z := ascii_bytes "schnorr/challenge".

Definition challenge_bytes (nonce_point public_key message : list Z) : list Z :=
  draft_hash 32 challenge_tag [nonce_point; public_key; message].
