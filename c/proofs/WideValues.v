(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* A wide number in whole numbers: the carries of its columns, its bits from 521 up, and the folds that bring it below
   2 n without changing it modulo n. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Specs FieldBytes ScalarSpecs ScalarReading ScalarArithmeticSpecs.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

Lemma radix_positive : 0 < 2 ^ limb_bits.
Proof. reflexivity. Qed.

Lemma unit_positive : forall place, 0 <= place -> 0 < 2 ^ (limb_bits * place).
Proof. intros. apply Z.pow_pos_nonneg; unfold limb_bits; lia. Qed.

Lemma next_unit : forall place, 0 <= place -> 2 ^ (limb_bits * (place + 1)) = 2 ^ (limb_bits * place) * 2 ^ limb_bits.
Proof. intros. rewrite <- Z.pow_add_r by (unfold limb_bits; lia). f_equal. unfold limb_bits. lia. Qed.

(* ---- One column of a list ---- *)

(* A number is its columns below a place, the column there, and those above. *)
Lemma value_around : forall columns place, 0 <= place < Zlength columns ->
  limbs_value columns
  = limbs_value (sublist 0 place columns) + 2 ^ (limb_bits * place) * Znth place columns
    + 2 ^ (limb_bits * (place + 1)) * limbs_value (sublist (place + 1) (Zlength columns) columns).
Proof.
  intros columns place is_place.
  rewrite <- (sublist_same 0 (Zlength columns) columns) at 1 by lia.
  rewrite (sublist_split 0 place (Zlength columns)) by lia.
  rewrite (sublist_split place (place + 1) (Zlength columns)) by lia.
  rewrite sublist_len_1 by lia. rewrite !limbs_value_app, Zlength_sublist by lia.
  rewrite Zlength_cons, Zlength_nil. cbn [limbs_value]. replace (place - 0) with place by lia.
  rewrite next_unit by lia. rewrite Z.mul_1_r. ring.
Qed.

(* Adding to one column adds to the number, at the weight of the column. *)
Lemma value_with_more : forall columns place added, 0 <= place < Zlength columns ->
  limbs_value (upd_Znth place columns (Znth place columns + added))
  = limbs_value columns + 2 ^ (limb_bits * place) * added.
Proof.
  intros columns place added is_place.
  rewrite (value_around (upd_Znth place columns _) place) by (rewrite upd_Znth_Zlength; lia).
  rewrite (value_around columns place) by lia.
  rewrite upd_Znth_Zlength by lia. rewrite upd_Znth_same by lia.
  rewrite sublist_upd_Znth_l, sublist_upd_Znth_r by (rewrite ?upd_Znth_Zlength; lia). ring.
Qed.

(* ---- The carries ---- *)

(* What the columns below a place leave above it. *)
Definition carry_up_to (columns : list Z) (place : Z) : Z :=
  limbs_value (sublist 0 place columns) / 2 ^ (limb_bits * place).

Lemma carry_up_to_next : forall columns place, 0 <= place < Zlength columns ->
  carry_up_to columns (place + 1) = (Znth place columns + carry_up_to columns place) / 2 ^ limb_bits.
Proof.
  intros columns place is_place. unfold carry_up_to.
  rewrite (sublist_split 0 place (place + 1)) by lia. rewrite sublist_len_1 by lia.
  rewrite limbs_value_app, Zlength_sublist by lia. cbn [limbs_value]. replace (place - 0) with place by lia.
  pose proof (unit_positive place ltac:(lia)). pose proof radix_positive.
  rewrite next_unit, <- Z.div_div by lia. f_equal.
  replace (limbs_value (sublist 0 place columns) + 2 ^ (limb_bits * place) * (Znth place columns + 2 ^ limb_bits * 0))
    with (Znth place columns * 2 ^ (limb_bits * place) + limbs_value (sublist 0 place columns)) by ring.
  now rewrite Z.div_add_l by lia.
Qed.

Lemma limb_after_carry : forall columns place, 0 <= place < Zlength columns ->
  limbs_value columns / 2 ^ (limb_bits * place) mod 2 ^ limb_bits
  = (Znth place columns + carry_up_to columns place) mod 2 ^ limb_bits.
Proof.
  intros columns place is_place. unfold carry_up_to. rewrite (value_around columns place is_place).
  pose proof (unit_positive place ltac:(lia)). pose proof radix_positive. rewrite next_unit by lia.
  set (unit := 2 ^ (limb_bits * place)) in *. set (radix := 2 ^ limb_bits) in *.
  set (above := limbs_value (sublist (place + 1) (Zlength columns) columns)).
  replace (limbs_value (sublist 0 place columns) + unit * Znth place columns + unit * radix * above)
    with ((Znth place columns + above * radix) * unit + limbs_value (sublist 0 place columns)) by ring.
  rewrite Z.div_add_l by lia.
  replace (Znth place columns + above * radix + limbs_value (sublist 0 place columns) / unit)
    with (Znth place columns + limbs_value (sublist 0 place columns) / unit + above * radix) by ring.
  now rewrite Z.mod_add by lia.
Qed.

Lemma carry_up_to_fits : forall columns place,
  Forall (fun column => 0 <= column < 2 ^ 127) columns -> 0 <= place <= Zlength columns ->
  0 <= carry_up_to columns place < 2 ^ 70.
Proof.
  intros columns place all_fit is_place. rewrite <- (Z2Nat.id place) by lia.
  assert (is_small : Z.of_nat (Z.to_nat place) <= Zlength columns) by lia. revert is_small.
  induction (Z.to_nat place) as [|smaller IH]; intros is_small.
  - unfold carry_up_to. rewrite sublist_nil. cbn [limbs_value]. rewrite Z.div_0_l; [lia|].
    pose proof (unit_positive 0 ltac:(lia)). change (Z.of_nat 0) with 0. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, carry_up_to_next by lia. specialize (IH ltac:(lia)).
    pose proof (proj1 (Forall_Znth _ _) all_fit (Z.of_nat smaller) ltac:(lia)) as column_fits. cbv beta in column_fits.
    pose proof radix_positive. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|]. unfold limb_bits. lia.
Qed.

(* ---- The folds ---- *)

Lemma complement_bounds : 2 ^ 258 < order_complement < 2 ^ 259.
Proof. unfold order_complement, group_order. split; vm_compute; reflexivity. Qed.

(* 2^521 is n plus the complement. *)
Lemma folded_is_congruent : forall value, folded value mod group_order = value mod group_order.
Proof.
  intros value. unfold folded.
  replace (value mod 2 ^ 521 + value / 2 ^ 521 * order_complement)
    with (value + (- (value / 2 ^ 521)) * group_order).
  - apply Z.mod_add. unfold group_order. lia.
  - unfold order_complement. rewrite (Z.div_mod value (2 ^ 521)) at 1 by lia. ring.
Qed.

Lemma folded_fits : forall value, 0 <= value < wide_bound -> 0 <= folded value < wide_bound.
Proof.
  intros value is_wide. unfold folded, wide_bound in *. pose proof complement_bounds.
  pose proof (Z.mod_pos_bound value (2 ^ 521) ltac:(lia)).
  assert (0 <= value / 2 ^ 521 < 2 ^ 523) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). nia.
Qed.

(* 1044 bits, then 783, 523, and less than twice n. *)
Lemma three_folds_fit : forall value, 0 <= value < wide_bound ->
  0 <= folded (folded (folded value)) < 2 * group_order.
Proof.
  intros value is_wide. unfold wide_bound in is_wide. pose proof complement_bounds as complement_fits.
  assert (order_is_long : 2 ^ 520 < group_order) by (unfold group_order; vm_compute; reflexivity).
  assert (once : 0 <= folded value < 2 ^ 783).
  { unfold folded. pose proof (Z.mod_pos_bound value (2 ^ 521) ltac:(lia)).
    assert (0 <= value / 2 ^ 521 < 2 ^ 523) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). nia. }
  set (first := folded value) in *. clearbody first.
  assert (twice : 0 <= folded first < 2 ^ 522 + 2 ^ 521).
  { unfold folded. pose proof (Z.mod_pos_bound first (2 ^ 521) ltac:(lia)).
    assert (0 <= first / 2 ^ 521 < 2 ^ 262) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). nia. }
  set (second := folded first) in *. clearbody second.
  unfold folded. pose proof (Z.mod_pos_bound second (2 ^ 521) ltac:(lia)).
  assert (0 <= second / 2 ^ 521 <= 2) by (split; [apply Z.div_pos; lia | apply Z.lt_succ_r, Z.div_lt_upper_bound; lia]).
  assert (2 ^ 521 + 2 * 2 ^ 259 < 2 * 2 ^ 520 + 2 ^ 261) by (vm_compute; reflexivity).
  assert (group_order = 2 ^ 521 - order_complement) by (unfold order_complement; ring).
  nia.
Qed.
