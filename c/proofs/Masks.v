(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The masks of the field in C, as rests. *)

Require Import VST.floyd.proofauto.
From P521SchnorrC Require Import Specification CarryPass.
Local Open Scope Z_scope.

(* The masks of the code. *)
Lemma low_mask : Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 58)) (Int64.repr 1)
  = Int64.repr (2 ^ limb_bits - 1).
Proof. reflexivity. Qed.

Lemma top_mask : Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 57)) (Int64.repr 1)
  = Int64.repr (2 ^ top_limb_bits - 1).
Proof. reflexivity. Qed.

(* The low bits of a word, as a rest. *)
Lemma low_bits : forall value bits, 0 <= bits <= 64 ->
  Int64.and (Int64.repr value) (Int64.repr (2 ^ bits - 1)) = Int64.repr (value mod 2 ^ bits).
Proof.
  intros value bits bits_fit. rewrite and64_repr.
  replace (2 ^ bits - 1) with (Z.ones bits) by (rewrite Z.ones_equiv; lia).
  now rewrite Z.land_ones by lia.
Qed.
