(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* One carry from limb 0 up to the top limb, whose excess goes back to limb 0: what
   `p521_field_ripple_carry` of src/field.h writes, on whole numbers. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification CarryPass.
Import ListNotations.
Local Open Scope Z_scope.

(* The carry that reaches a place. *)
Fixpoint ripple_carry_into (numbers : list Z) (place : nat) : Z :=
  match place with
  | O => 0
  | S below => (nth below numbers 0 + ripple_carry_into numbers below) / 2 ^ limb_bits
  end.

(* The top limb with the carry it receives. *)
Definition ripple_top (numbers : list Z) : Z := nth 8 numbers 0 + ripple_carry_into numbers 8.

Definition rippled_limb (numbers : list Z) (place : nat) : Z :=
  match place with
  | O => nth 0 numbers 0 mod 2 ^ limb_bits + ripple_top numbers / 2 ^ top_limb_bits
  | 8%nat => ripple_top numbers mod 2 ^ top_limb_bits
  | _ => (nth place numbers 0 + ripple_carry_into numbers place) mod 2 ^ limb_bits
  end.

Definition rippled_limbs (numbers : list Z) : list Z :=
  map (rippled_limb numbers) [0; 1; 2; 3; 4; 5; 6; 7; 8]%nat.
