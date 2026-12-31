(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The nine columns of a square, as the C writes them: a product of two different limbs is taken once with
   a doubled limb, and a folded one with a limb multiplied by four. They are the columns of the product of the
   number by itself. *)

From Stdlib Require Import List ZArith Lia.
From P521SchnorrC Require Import Specification CarryPass ProductValues.
Import ListNotations.
Local Open Scope Z_scope.

Definition square_columns (limbs : list Z) : list Z :=
  match limbs with
  | [l0; l1; l2; l3; l4; l5; l6; l7; l8] =>
    [ 0 + l0 * l0 + 4 * l1 * l8 + 4 * l2 * l7 + 4 * l3 * l6 + 4 * l4 * l5;
      0 + 2 * l0 * l1 + 4 * l2 * l8 + 4 * l3 * l7 + 4 * l4 * l6 + 2 * l5 * l5;
      0 + 2 * l0 * l2 + l1 * l1 + 4 * l3 * l8 + 4 * l4 * l7 + 4 * l5 * l6;
      0 + 2 * l0 * l3 + 2 * l1 * l2 + 4 * l4 * l8 + 4 * l5 * l7 + 2 * l6 * l6;
      0 + 2 * l0 * l4 + 2 * l1 * l3 + l2 * l2 + 4 * l5 * l8 + 4 * l6 * l7;
      0 + 2 * l0 * l5 + 2 * l1 * l4 + 2 * l2 * l3 + 4 * l6 * l8 + 2 * l7 * l7;
      0 + 2 * l0 * l6 + 2 * l1 * l5 + 2 * l2 * l4 + l3 * l3 + 4 * l7 * l8;
      0 + 2 * l0 * l7 + 2 * l1 * l6 + 2 * l2 * l5 + 2 * l3 * l4 + 2 * l8 * l8;
      0 + 2 * l0 * l8 + 2 * l1 * l7 + 2 * l2 * l6 + 2 * l3 * l5 + l4 * l4 ]
  | _ => []
  end.

Theorem square_columns_are_product_columns : forall limbs,
  Z.of_nat (length limbs) = limb_count -> square_columns limbs = product_columns limbs limbs.
Proof.
  intros limbs has_nine.
  destruct (nine_numbers limbs has_nine) as (l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & l8 & ->).
  unfold square_columns, product_columns.
  repeat (apply (f_equal2 (@cons Z)); [ring|]). reflexivity.
Qed.
