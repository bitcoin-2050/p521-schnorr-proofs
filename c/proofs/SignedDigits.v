(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The signed digits of a public number ("width-w non-adjacent form", Hankerson, Menezes and Vanstone, Guide to
   Elliptic Curve Cryptography, 2004, Algorithm 3.35), place by place as `p521_wnaf_digits` of src/wnaf.h writes
   them: the function that the C is proved to compute. *)

From Stdlib Require Import List ZArith.
From P521SchnorrC Require Import Specification.
Import ListNotations.
Local Open Scope Z_scope.

(* `skipped`: the places that the last digit covers and that are still to come. *)
Fixpoint digits_from (window value : Z) (count : nat) (place : Z) (skipped : nat) (carry : Z) : list Z :=
  match count with
  | O => []
  | S others =>
    match skipped with
    | S still => 0 :: digits_from window value others (place + 1) still carry
    | O =>
      if value / 2 ^ place mod 2 =? carry then 0 :: digits_from window value others (place + 1) O carry
      else
        let raw := value / 2 ^ place mod 2 ^ window + carry in
        if 2 ^ (window - 1) <=? raw
        then raw - 2 ^ window :: digits_from window value others (place + 1) (Z.to_nat window - 1) 1
        else raw :: digits_from window value others (place + 1) (Z.to_nat window - 1) 0
    end
  end.

Definition signed_digits (window value bit_length : Z) : list Z :=
  digits_from window value (Z.to_nat (bit_length + 1)) 0 O 0.
