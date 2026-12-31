(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* P, 3P, 5P, ..., 15P in C: each entry of the table is the one before it plus 2P. From src/verify_multiply.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs SignedDigits
  ScalarSpecs MultiplicationFormulas MultiplicationSpecs Entries MultiplicationMemory.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

(* ---- The multiples, one after the other ---- *)

(* The multiple at a place: `twice` added as many times. *)
Fixpoint multiple_at (rank : nat) (first twice : jacobian_numbers) : jacobian_numbers :=
  match rank with O => first | S before => unchecked_sum (multiple_at before first twice) twice end.

Lemma multiple_at_next : forall rank first twice,
  multiple_at rank (unchecked_sum first twice) twice = unchecked_sum (multiple_at rank first twice) twice.
Proof. induction rank as [| rank same]; intros; [reflexivity |]. cbn [multiple_at]. now rewrite same. Qed.

Lemma odd_multiples_are : forall count first twice,
  odd_multiples_from count first twice = map (fun rank => multiple_at rank first twice) (seq 0 count).
Proof.
  induction count as [| count same]; intros; [reflexivity |]. cbn [odd_multiples_from seq map multiple_at].
  f_equal. rewrite same, <- seq_shift, map_map. apply map_ext. intros rank. apply multiple_at_next.
Qed.

Lemma Zlength_table_so_far : forall multiples, Zlength multiples <= 8 -> Zlength (table_so_far multiples) = 8.
Proof.
  intros multiples is_short. unfold table_so_far, multiples_words.
  rewrite Zlength_app, Zlength_map, Zlength_Zrepeat by lia. lia.
Qed.

(* The entry that is written last, and the one that comes next. *)
Lemma last_entry : forall multiples place, 0 <= place < Zlength multiples ->
  Znth place (table_so_far multiples) = jacobian_lists (Znth place multiples).
Proof.
  intros multiples place is_place. unfold table_so_far, multiples_words.
  rewrite Znth_app1 by (rewrite Zlength_map; lia). now rewrite Znth_map by lia.
Qed.

Lemma table_with_one_more : forall multiples next, Zlength multiples < 8 ->
  upd_Znth (Zlength multiples) (table_so_far multiples) (jacobian_lists next) = table_so_far (multiples ++ [next]).
Proof.
  intros multiples next is_short. pose proof (Zlength_nonneg multiples). unfold table_so_far, multiples_words.
  rewrite upd_Znth_app2 by (rewrite Zlength_map, Zlength_Zrepeat by lia; lia).
  rewrite Zlength_map, Z.sub_diag, map_app, <- app_assoc, Zlength_app, Zlength_cons, Zlength_nil. f_equal.
  replace (8 - Zlength multiples) with (1 + (8 - (Zlength multiples + Z.succ 0))) by lia.
  rewrite <- Zrepeat_app by lia. change (Zrepeat empty_jacobian 1) with [empty_jacobian].
  cbn [app]. now rewrite upd_Znth0.
Qed.

Lemma first_entry : forall table, field_compatible multiples_type [] table -> entry_address jacobian_type 8 0 table = table.
Proof.
  intros table (is_pointer & is_legal & fits & is_aligned & _). rewrite entry_address_is.
  - rewrite Z.mul_0_r. now apply isptr_offset_val_zero.
  - repeat split; auto; cbn; lia.
Qed.

(* The first entry once it is written, and the others as they were. *)
Lemma first_entry_written : forall sh limbs table, field_compatible multiples_type [] table ->
  (jacobian_at sh limbs table * other_multiples sh 0 (table_so_far []) table
  |-- data_at sh multiples_type (table_so_far [limbs]) table)%logic.
Proof.
  intros sh limbs table is_there. pose proof (table_with_one_more [] limbs eq_refl) as is_written.
  cbn [app] in is_written. rewrite <- is_written.
  rewrite (multiples_are_entry_and_others sh 0) by (reflexivity || lia).
  rewrite first_entry by exact is_there. rewrite Zlength_nil.
  rewrite other_multiples_after_writing by (reflexivity || lia).
  rewrite upd_Znth_same by (rewrite Zlength_table_so_far; rewrite ?Zlength_nil; lia). apply derives_refl.
Qed.

(* One multiple more, and the last one. *)
Lemma one_more_multiple : forall count first twice,
  odd_multiples_from (S count) first twice = odd_multiples_from count first twice ++ [multiple_at count first twice].
Proof. intros. rewrite !odd_multiples_are, seq_S, map_app. reflexivity. Qed.

Lemma holds_last : forall multiples count first twice,
  Forall2 jacobian_holds multiples (odd_multiples_from (S count) first twice) ->
  jacobian_holds (Znth (Z.of_nat count) multiples) (multiple_at count first twice).
Proof.
  intros multiples count first twice all_hold.
  assert (has_length : length multiples = S count).
  { rewrite (Forall2_length all_hold), odd_multiples_are, length_map. apply length_seq. }
  rewrite one_more_multiple in all_hold. apply Forall2_app_inv_r in all_hold.
  destruct all_hold as (before & last & before_hold & last_holds & ->).
  inversion last_holds as [| limbs numbers others other_numbers holds none]; subst. inversion none; subst.
  rewrite length_app in has_length. cbn in has_length.
  rewrite app_Znth2 by (rewrite Zlength_correct; lia).
  replace (Z.of_nat count - Zlength before) with 0 by (rewrite Zlength_correct; lia). exact holds.
Qed.

Lemma body_odd_multiples : semax_body Vprog Gprog f_p521_odd_multiples odd_multiples_spec.
Proof.
  start_function. rename H into point_holds.
  assert_PROP (field_compatible multiples_type [] table) as table_is_there by entailer!.
  assert (entry_is_there : forall place, 0 <= place < 8 -> field_compatible multiples_type [ArraySubsc place] table).
  { intros place is_place. destruct table_is_there as (? & ? & ? & ? & ?). repeat split; auto; cbn; lia. }
  fold jacobian_type. rewrite empty_table.
  rewrite (multiples_are_entry_and_others table_share 0 (table_so_far []) table) by (reflexivity || lia).
  rewrite first_entry by exact table_is_there.
  set (first_numbers := jacobian_of_affine numbers).
  assert (first_holds : jacobian_holds (fst limbs, snd limbs, one_limbs) first_numbers).
  { destruct point_holds as [x_held y_held]. exact (conj x_held (conj y_held one_holds)). }
  Intros.
  forward_call (table, point, table_share, point_share, limbs, numbers, gv).
  remember (fst limbs, snd limbs, one_limbs) as first_limbs eqn:first_limbs_are. clear first_limbs_are.
  forward_call (operand_apart table_share, v_twice, table, Tsh, first_limbs, first_numbers).
  { cbn [value_before]. cancel. }
  { cbn [placed_alone]. auto. }
  Intros twice_limbs. rename H into twice_holds. cbn [kept_value].
  sep_apply (first_entry_written table_share first_limbs table table_is_there).
  forward_for_simple_bound 8 (EX i : Z, EX multiples : list jacobian_limbs,
    PROP (Zlength multiples = i; Forall2 jacobian_holds multiples (odd_multiples_from (Z.to_nat i) first_numbers (doubled first_numbers)))
    LOCAL (lvar _twice jacobian_type v_twice; gvars gv; temp _table table; temp _point point)
    SEP (data_at table_share multiples_type (table_so_far multiples) table; jacobian_at Tsh twice_limbs v_twice;
         affine_at point_share limbs point; field_constant gv _P521_FIELD_ONE one_limbs))%assert.
  - Exists [first_limbs]. entailer!. constructor; [exact first_holds | constructor].
  - Intros. rename H0 into has_length. rename H1 into multiples_hold.
    pose proof (Zlength_table_so_far multiples ltac:(lia)) as table_length.
    assert (last_holds : jacobian_holds (Znth (i - 1) multiples) (multiple_at (Z.to_nat (i - 1)) first_numbers (doubled first_numbers))).
    { replace (i - 1) with (Z.of_nat (Z.to_nat (i - 1))) at 1 by lia. apply holds_last.
      replace (S (Z.to_nat (i - 1))) with (Z.to_nat i) by lia. exact multiples_hold. }
    rewrite (multiples_are_two_entries_and_others table_share i (table_so_far multiples) table) by lia.
    rewrite (last_entry multiples (i - 1)) by lia. Intros.
    forward_call (all_apart table_share Tsh, entry_address jacobian_type 8 i table, entry_address jacobian_type 8 (i - 1) table,
                  v_twice, table_share, Znth (i - 1) multiples, twice_limbs,
                  multiple_at (Z.to_nat (i - 1)) first_numbers (doubled first_numbers), doubled first_numbers).
    { rewrite !entry_address_is by (apply entry_is_there; lia). entailer!. }
    { cbn [values_before].
      sep_apply (data_at_data_at_ table_share jacobian_type (Znth i (table_so_far multiples))). cancel. }
    { cbn [placed_values]. auto. }
    Intros sum. rename H0 into sum_holds_next. cbn [kept_values]. Exists (multiples ++ [sum]).
    rewrite <- (table_with_one_more multiples sum) by lia. rewrite has_length.
    rewrite (multiples_are_two_entries_and_others table_share i
               (upd_Znth i (table_so_far multiples) (jacobian_lists sum)) table) by (rewrite ?Zlength_upd_Znth; lia).
    rewrite multiples_beside_two_after_writing by lia.
    rewrite upd_Znth_same, upd_Znth_diff, last_entry by lia.
    entailer!. split; [rewrite Zlength_app; reflexivity |].
    replace (Z.to_nat (Zlength multiples + 1)) with (S (Z.to_nat (Zlength multiples))) by lia.
    rewrite one_more_multiple. apply Forall2_app; [exact multiples_hold |]. constructor; [| constructor].
    replace (Z.to_nat (Zlength multiples)) with (S (Z.to_nat (Zlength multiples - 1))) by lia. exact sum_holds_next.
  - Intros multiples. rename H into has_length. rename H0 into multiples_hold. Exists multiples.
    unfold table_so_far. rewrite has_length. change (Zrepeat empty_jacobian (8 - 8)) with (@nil three_lists).
    rewrite app_nil_r. entailer!.
Qed.
