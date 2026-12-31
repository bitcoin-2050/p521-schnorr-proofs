(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The sum in progress of a multiplication in C: its double, one more term, and the place of a digit in a table of odd
   multiples. From src/verify_multiply.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs SignedDigits
  ScalarSpecs MultiplicationFormulas MultiplicationSpecs MultiplicationMemory.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

(* The address that the C computes for the point of a sum. *)
Ltac sum_point_address := entailer!; rewrite field_compatible_field_address by assumption; reflexivity.

Lemma body_running_double : semax_body Vprog Gprog f_p521_running_double running_double_spec.
Proof.
  start_function. rename H into limbs_hold.
  rewrite sum_is_its_parts. unfold started_at. Intros.
  assert_PROP (field_compatible sum_type (DOT _point) sum_address) as is_there by entailer!.
  forward.
  destruct sum as [numbers |]; cbn [is_started answer] in *.
  - forward_if; [| no_such_case].
    forward_call (in_place, point_of_sum_at sum_address, point_of_sum_at sum_address, sh, limbs, numbers).
    { sum_point_address. }
    Intros result. Exists result. rewrite sum_is_its_parts. unfold started_at.
    cbn [kept_value doubled_sum option_map is_started]. entailer!.
  - forward_if; [no_such_case |].
    forward. Exists limbs. rewrite sum_is_its_parts. unfold started_at. cbn [doubled_sum option_map is_started]. entailer!.
Qed.

(* What the calls of an addition leave to prove: the address of the point, and that the term is beside the sum. *)
Ltac addition_side_goals :=
  first
    [ match goal with |- _ |-- !! _ => sum_point_address end
    | solve [cbn [value_before values_before]; cancel]
    | solve [cbn [placed_alone placed_values]; auto]
    | solve [auto] ].

(* The sum that a function leaves: its point, and the mark that it is started. *)
Ltac sum_is_made result :=
  Exists result; rewrite sum_is_its_parts; unfold started_at, point_constants;
  cbn [kept_value kept_values is_started]; entailer!.

Lemma body_running_add : semax_body Vprog Gprog f_p521_running_add running_add_spec.
Proof.
  start_function. rename H into limbs_hold. rename H0 into term_holds.
  rewrite sum_is_its_parts. unfold started_at, point_constants. Intros.
  assert_PROP (field_compatible sum_type (DOT _point) sum_address) as is_there by entailer!.
  forward.
  destruct sum as [numbers |]; cbn [is_started sum_holds sum_with] in *.
  - forward_if (PROP () LOCAL (gvars gv; temp _mode (answer has_every_case); temp _term term; temp _sum sum_address)
      SEP (jacobian_at sh limbs (point_of_sum_at sum_address);
           field_at sh sum_type (DOT _is_started) (answer true) sum_address; spacer sh 220 224 sum_address;
           jacobian_at term_share term_limbs term; field_constant gv _P521_FIELD_ONE one_limbs;
           field_constant gv _P521_FIELD_ZERO zero_limbs)).
    { no_such_case. }
    { forward. entailer!. }
    destruct has_every_case.
    + forward_if; [| no_such_case].
      forward_call (result_is_left term_share, point_of_sum_at sum_address, point_of_sum_at sum_address, term, sh,
                    limbs, term_limbs, numbers, term_numbers, gv); try addition_side_goals.
      Intros result. forward. sum_is_made result.
    + forward_if; [no_such_case |].
      forward_call (result_is_left term_share, point_of_sum_at sum_address, point_of_sum_at sum_address, term, sh,
                    limbs, term_limbs, numbers, term_numbers); try addition_side_goals.
      Intros result. sum_is_made result.
  - forward_if; [| no_such_case].
    forward_call (operand_apart term_share, point_of_sum_at sum_address, term, sh, term_limbs, term_numbers);
      try addition_side_goals.
    forward. forward. sum_is_made term_limbs.
Qed.

Lemma body_running_add_affine : semax_body Vprog Gprog f_p521_running_add_affine running_add_affine_spec.
Proof.
  start_function. rename H into limbs_hold. rename H0 into term_holds.
  rewrite sum_is_its_parts. unfold started_at, point_constants. Intros.
  assert_PROP (field_compatible sum_type (DOT _point) sum_address) as is_there by entailer!.
  forward.
  destruct sum as [numbers |]; cbn [is_started sum_holds sum_with_affine] in *.
  - forward_if (PROP () LOCAL (gvars gv; temp _mode (answer has_every_case); temp _term term; temp _sum sum_address)
      SEP (jacobian_at sh limbs (point_of_sum_at sum_address);
           field_at sh sum_type (DOT _is_started) (answer true) sum_address; spacer sh 220 224 sum_address;
           affine_at term_share term_limbs term; field_constant gv _P521_FIELD_ONE one_limbs;
           field_constant gv _P521_FIELD_ZERO zero_limbs)).
    { no_such_case. }
    { forward. entailer!. }
    destruct has_every_case.
    + forward_if; [| no_such_case].
      forward_call (in_place, point_of_sum_at sum_address, point_of_sum_at sum_address, term, sh, term_share,
                    limbs, term_limbs, numbers, term_numbers, gv); try addition_side_goals.
      Intros result. forward. sum_is_made result.
    + forward_if; [no_such_case |].
      forward_call (in_place, point_of_sum_at sum_address, point_of_sum_at sum_address, term, sh, term_share,
                    limbs, term_limbs, numbers, term_numbers); try addition_side_goals.
      Intros result. sum_is_made result.
  - forward_if; [| no_such_case].
    forward_call (point_of_sum_at sum_address, term, sh, term_share, term_limbs, term_numbers, gv);
      try addition_side_goals.
    forward. forward. sum_is_made (fst term_limbs, snd term_limbs, one_limbs).
    destruct term_holds as [x_held y_held]. exact (conj x_held (conj y_held one_holds)).
Qed.

(* ---- A digit, and its place in a table ---- *)

Lemma body_odd_multiple_index : semax_body Vprog Gprog f_p521_odd_multiple_index odd_multiple_index_spec.
Proof.
  start_function. rename H into is_small. digit_cut_to_its_size is_small.
  unfold is_small_digit in is_small. change (2 ^ 15) with 32768 in is_small.
  forward_if (temp _t'1 (Vint (Int.repr (Z.abs digit)))).
  - forward. entailer!. change (Int.signed Int.zero) with 0. rep_lia.
    entailer!. rewrite Z.abs_neq by lia. first [rewrite Int.neg_repr | idtac]. reflexivity.
  - forward. entailer!. rewrite Z.abs_eq by lia. reflexivity.
  - forward. forward.
    { apply prop_right. intros [_ impossible]. discriminate impossible. }
    apply prop_right. unfold odd_multiple_index. rewrite <- Z.quot_div_nonneg by lia.
    unfold Int.divs. rewrite (Int.signed_repr (Z.abs digit)) by rep_lia. rewrite (Int.signed_repr 2) by rep_lia.
    pose proof (Z.quot_pos (Z.abs digit) 2 ltac:(lia) ltac:(lia)).
    pose proof (Z.quot_le_upper_bound (Z.abs digit) 2 32768 ltac:(lia) ltac:(lia)).
    rewrite Int.signed_repr by rep_lia. reflexivity.
Qed.

Lemma body_chunk_table : semax_body Vprog Gprog f_p521_chunk_table chunk_table_spec.
Proof.
  start_function. rename H into is_chunk. unfold chunk_table.
  assert (chunk = 0 \/ chunk = 1 \/ chunk = 2) as [-> | [-> | ->]] by lia.
  - forward_if; [forward | no_such_case].
  - forward_if; [no_such_case |]. forward_if; [forward | no_such_case].
  - forward_if; [no_such_case |]. forward_if; [no_such_case |]. forward.
Qed.
