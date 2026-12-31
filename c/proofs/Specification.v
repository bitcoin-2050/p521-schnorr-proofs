(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The statements of `specification/P521Schnorr/Arithmetic.lean`, written again for Rocq with the same
   names. Nothing here checks that the two texts say the same thing: that is the business of the import
   of the Lean file. *)

From Stdlib Require Import List ZArith.
Import ListNotations.
Local Open Scope Z_scope.

(* The prime p of the field of secp521r1. *)
Definition field_prime : Z := 2 ^ 521 - 1.

(* The order n of its base point. *)
Definition group_order : Z :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409.

Definition is_congruent (modulus left right : Z) : Prop := left mod modulus = right mod modulus.

Definition limb_count : Z := 9.
Definition limb_bits : Z := 58.

(* The number that limbs stand for, the lowest limb first. *)
Fixpoint limbs_value (limbs : list Z) : Z :=
  match limbs with
  | [] => 0
  | limb :: higher_limbs => limb + 2 ^ limb_bits * limbs_value higher_limbs
  end.

(* The bound of the limbs of an element of the field at each place. *)
Definition tight_bound (place : Z) : Z := if place =? limb_count - 1 then 2 ^ 58 else 2 ^ 59.

(* Nine limbs within these bounds. *)
Definition is_tight (limbs : list Z) : Prop :=
  Z.of_nat (length limbs) = limb_count /\
  forall place, 0 <= place < limb_count ->
    0 <= nth (Z.to_nat place) limbs 0 < tight_bound place.

(* result = left + right. *)
Definition is_field_sum (left right result : list Z) : Prop :=
  is_tight result /\
  is_congruent field_prime (limbs_value result) (limbs_value left + limbs_value right).

(* result = left * right. *)
Definition is_field_product (left right result : list Z) : Prop :=
  is_tight result /\
  is_congruent field_prime (limbs_value result) (limbs_value left * limbs_value right).

(* result = left - right, said without a negative number. *)
Definition is_field_difference (left right result : list Z) : Prop :=
  is_tight result /\
  is_congruent field_prime (limbs_value result + limbs_value right) (limbs_value left).

(* result = factor * element. *)
Definition is_field_multiple (factor : Z) (element result : list Z) : Prop :=
  is_tight result /\ is_congruent field_prime (limbs_value result) (factor * limbs_value element).

(* result = element ^ exponent: squares, the inverse and the square root are powers. *)
Definition is_field_power (exponent : Z) (element result : list Z) : Prop :=
  is_tight result /\ is_congruent field_prime (limbs_value result) (limbs_value element ^ exponent).

(* The exponent of the inverse, by Fermat's little theorem. *)
Definition inverse_exponent : Z := field_prime - 2.

(* The exponent of the square root: p is 3 modulo 4. *)
Definition square_root_exponent : Z := (field_prime + 1) / 4.

(* Nine limbs of at most 58 bits whose number is below a modulus: the only form of a value. *)
Definition is_reduced (modulus : Z) (limbs : list Z) : Prop :=
  Z.of_nat (length limbs) = limb_count /\ Forall (fun limb => 0 <= limb < 2 ^ limb_bits) limbs /\
  limbs_value limbs < modulus.

(* result is the only reduced form of element. *)
Definition is_canonical_form (element result : list Z) : Prop :=
  is_reduced field_prime result /\ is_congruent field_prime (limbs_value result) (limbs_value element).

(* The number of a byte string, the first byte weighing the most. *)
Definition big_endian_value (bytes : list Z) : Z :=
  fold_left (fun value byte => 256 * value + byte) bytes 0.
