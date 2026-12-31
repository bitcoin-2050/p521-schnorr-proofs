(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The multiplication of a verification, s G - e P, in whole numbers: what the C of `src/verify_multiply.h` computes,
   step by step. That it is s G - e P in the group of the curve is proved in Lean, on the same function. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification PointFormulas SignedDigits.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- A sum in progress ---- *)

(* None before its first term: the short formulas never see infinity. *)
Definition running_sum : Type := option jacobian_numbers.

Definition doubled_sum (sum : running_sum) : running_sum := option_map doubled sum.

(* The sum and one more term, with the additions that have every case or with the short ones. *)
Definition sum_with (has_every_case : bool) (sum : running_sum) (term : jacobian_numbers) : running_sum :=
  match sum with
  | None => Some term
  | Some point => Some (if has_every_case then checked_sum point term else unchecked_sum point term)
  end.
Definition sum_with_affine (has_every_case : bool) (sum : running_sum) (term : affine_numbers) : running_sum :=
  match sum with
  | None => Some (jacobian_of_affine term)
  | Some point =>
    Some (if has_every_case then checked_sum point (jacobian_of_affine term) else unchecked_sum_with_affine point term)
  end.

(* A sum without a term is infinity. *)
Definition point_of_sum (sum : running_sum) : jacobian_numbers :=
  match sum with None => (1, 1, 0) | Some point => point end.

(* ---- The term that a digit asks for ---- *)

Definition jacobian_opposite (point : jacobian_numbers) : jacobian_numbers :=
  (fst (fst point), 0 - snd (fst point), snd point).
Definition affine_opposite (point : affine_numbers) : affine_numbers := (fst point, 0 - snd point).

(* The place of the multiple |digit| in a table of odd multiples. *)
Definition odd_multiple_index (digit : Z) : Z := Z.abs digit / 2.

(* The point at a place of a table. *)
Definition entry_at {entry_type : Type} (default : entry_type) (table : list entry_type) (index : Z) : entry_type :=
  nth (Z.to_nat index) table default.

Definition sum_with_multiple (has_every_case : bool) (multiples : list jacobian_numbers) (sum : running_sum) (digit : Z)
    : running_sum :=
  if digit =? 0 then sum
  else
    let entry := entry_at (0, 0, 0) multiples (odd_multiple_index digit) in
    sum_with has_every_case sum (if 0 <? digit then entry else jacobian_opposite entry).

Definition sum_with_entry (has_every_case : bool) (table : list affine_numbers) (sum : running_sum) (digit : Z)
    : running_sum :=
  if digit =? 0 then sum
  else
    let entry := entry_at (0, 0) table (odd_multiple_index digit) in
    sum_with_affine has_every_case sum (if 0 <? digit then entry else affine_opposite entry).

(* ---- What the run reads ---- *)

(* P, 3P, 5P, ... *)
Fixpoint odd_multiples_from (count : nat) (multiple twice : jacobian_numbers) : list jacobian_numbers :=
  match count with
  | O => []
  | S others => multiple :: odd_multiples_from others (unchecked_sum multiple twice) twice
  end.
Definition odd_multiples (point : affine_numbers) : list jacobian_numbers :=
  odd_multiples_from 8 (jacobian_of_affine point) (doubled (jacobian_of_affine point)).

Definition chunk_bits : Z := 256.
Definition digit_places : Z := 257.
Definition chunk_window (chunk : Z) : Z := if chunk =? 2 then 5 else 10.

(* The 256 bits of a scalar that a chunk takes, and their digits. *)
Definition chunk_of (scalar chunk : Z) : Z := scalar / 2 ^ (chunk_bits * chunk) mod 2 ^ chunk_bits.
Definition chunk_digits (scalar chunk : Z) : list Z := signed_digits (chunk_window chunk) (chunk_of scalar chunk) chunk_bits.
Definition point_digits (scalar : Z) : list Z := signed_digits 5 scalar chunk_bits.

(* The digits of e for the multiples of -P, those of s chunk by chunk, and the table of each chunk. *)
Record multiplication_plan : Type := Plan {
  plan_multiples : list jacobian_numbers;
  plan_digits : list Z;
  plan_chunk_digits : list (list Z);
  plan_tables : list (list affine_numbers)
}.

(* ---- The run of doublings, from the highest digit down ---- *)

(* The terms of the chunks, from the first of these tables on. *)
Fixpoint sum_with_chunks (has_every_case : bool) (tables : list (list affine_numbers)) (digits : list (list Z)) (place : Z)
    (sum : running_sum) : running_sum :=
  match tables, digits with
  | table :: other_tables, chunk :: other_chunks =>
    sum_with_chunks has_every_case other_tables other_chunks place
      (sum_with_entry has_every_case table sum (nth (Z.to_nat place) chunk 0))
  | _, _ => sum
  end.

(* One place: the sum is doubled, then each scalar adds the term of its digit. *)
Definition sum_at_place (has_every_case : bool) (plan : multiplication_plan) (place : Z) (sum : running_sum) : running_sum :=
  sum_with_chunks has_every_case (plan_tables plan) (plan_chunk_digits plan) place
    (sum_with_multiple has_every_case (plan_multiples plan) (doubled_sum sum) (nth (Z.to_nat place) (plan_digits plan) 0)).

(* The sum once the `steps` highest places are done. *)
Fixpoint sum_after (has_every_case : bool) (plan : multiplication_plan) (steps : nat) : running_sum :=
  match steps with
  | O => None
  | S before => sum_at_place has_every_case plan (digit_places - Z.of_nat steps) (sum_after has_every_case plan before)
  end.

Definition run_of (has_every_case : bool) (plan : multiplication_plan) : jacobian_numbers :=
  point_of_sum (sum_after has_every_case plan (Z.to_nat digit_places)).

(* ---- s G - e P ---- *)

Definition plan_of (tables : list (list affine_numbers)) (generator_scalar point_scalar : Z) (point : affine_numbers)
    : multiplication_plan :=
  Plan (odd_multiples (affine_opposite point)) (point_digits point_scalar)
    (map (chunk_digits generator_scalar) [0; 1; 2]) tables.

(* Z = 0 means infinity, or an addition that the short formulas cannot do: the run is made again with every case. *)
Definition generator_minus_point (tables : list (list affine_numbers)) (generator_scalar point_scalar : Z)
    (point : affine_numbers) : jacobian_numbers :=
  let plan := plan_of tables generator_scalar point_scalar point in
  let fast_result := run_of false plan in
  if is_infinity fast_result then run_of true plan else fast_result.
