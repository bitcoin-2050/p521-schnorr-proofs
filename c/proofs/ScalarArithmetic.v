(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The arithmetic modulo n in C, from src/scalar.h: copies, questions, choices, the sum and the opposite. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Masks Program Operands WordPlacement PointMemory Specs ConstantTime
  CanonicalForm FieldBytes ScalarSpecs ScalarReading ScalarArithmeticSpecs.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.
(* `entailer!` would write each limb as a division. *)
Local Opaque limbs_of_number.

(* ---- The limbs of a scalar ---- *)

Lemma order_is_short : group_order < 2 ^ 521.
Proof. unfold group_order. vm_compute. reflexivity. Qed.

Lemma scalar_limbs_value : forall value, is_scalar value -> limbs_value (limbs_of_number 9 value) = value.
Proof.
  intros value [is_natural is_below]. rewrite limbs_of_number_value by lia. apply Z.mod_small.
  pose proof order_is_short. change (2 ^ (limb_bits * 9)) with (2 * 2 ^ 521). lia.
Qed.

Lemma scalar_limb_fits : forall value place, 0 <= place < 9 -> 0 <= Znth place (limbs_of_number 9 value) < 2 ^ 58.
Proof.
  intros value place is_place. destruct (limbs_of_number_fit 9 value ltac:(lia)) as [has_nine all_fit].
  exact (proj1 (Forall_Znth _ _) all_fit place ltac:(lia)).
Qed.

Lemma limbs_are_words : forall value, Forall fits_word (limbs_of_number 9 value).
Proof.
  intros value. eapply Forall_impl; [|exact (proj2 (limbs_of_number_fit 9 value ltac:(lia)))].
  intros limb limb_fits. unfold fits_word, limb_bits in *. lia.
Qed.

(* What a call on the limbs of a scalar asks for. *)
Ltac close_scalar_call :=
  try solve [cbn [value_before kept_value]; cancel];
  try solve [cbn [placed_alone]; auto | reflexivity | rep_lia | apply nine_limbs_of |
             exact (proj2 (limbs_of_number_fit 9 _ ltac:(lia))) |
             split; [cbn [placed_alone]; auto | apply nine_limbs_of]].

(* A local array is wiped, then given back empty. *)
Ltac wipe_shared_array share array_type address values :=
  let is_compatible := fresh "is_compatible" in
  assert_PROP (field_compatible array_type [] address) as is_compatible by entailer!;
  sep_apply (data_at_memory_block share array_type values address);
  forward_call (address, share, sizeof array_type); [simpl; rep_lia ..|];
  sep_apply (data_at_memory_block share (tarray tuchar (sizeof array_type))
               (Zrepeat (Vint Int.zero) (sizeof array_type))
               address);
  change (sizeof (tarray tuchar (sizeof array_type))) with (sizeof array_type);
  rewrite memory_block_data_at_ by exact is_compatible.

(* The same for a local array. *)
Ltac wipe_array array_type address values := wipe_shared_array Tsh array_type address values.

(* ---- Copies, questions and choices ---- *)

Lemma body_scalar_copy : semax_body Vprog Gprog f_p521_scalar_copy scalar_copy_spec.
Proof.
  start_function. rename H into is_placed. unfold scalar_words.
  destruct layout as [scalar_share|]; cbn [value_before kept_value placed_alone] in *.
  - assert_PROP (field_compatible scalar_type [] copy /\ field_compatible scalar_type [] scalar) as are_compatible
      by entailer!.
    destruct are_compatible as [copy_is_compatible scalar_is_compatible].
    rewrite empty_scalar_is_empty_limbs, (scalar_is_its_limbs scalar_share) by assumption.
    forward_call (operand_apart scalar_share, copy, scalar, copy_share, limbs_of_number 9 value, 9);
      close_scalar_call; cbn [kept_value].
    rewrite <- !scalar_is_its_limbs by assumption. entailer!.
  - subst scalar. assert_PROP (field_compatible scalar_type [] copy) as is_compatible by entailer!.
    rewrite (scalar_is_its_limbs copy_share) by assumption.
    forward_call (in_place, copy, copy, copy_share, limbs_of_number 9 value, 9);
      close_scalar_call; cbn [kept_value].
    rewrite <- !scalar_is_its_limbs by assumption. entailer!.
Qed.

Lemma body_scalar_to_bytes : semax_body Vprog Gprog f_p521_scalar_to_bytes scalar_to_bytes_spec.
Proof.
  start_function. rename H into is_value. unfold scalar_words.
  assert_PROP (field_compatible scalar_type [] scalar) as is_compatible by entailer!.
  rewrite scalar_is_its_limbs by assumption.
  forward_call (bytes, scalar, bytes_share, scalar_share, limbs_of_number 9 value); close_scalar_call.
  rewrite <- scalar_is_its_limbs, scalar_limbs_value by assumption. entailer!.
Qed.

(* Or-ing the limbs gives zero exactly when they are all zero. *)
Lemma or_is_zero : forall first second, 0 <= first -> 0 <= second ->
  (Z.lor first second = 0 <-> first = 0 /\ second = 0).
Proof. intros. apply Z.lor_eq_0_iff. Qed.

Definition limbs_joined (limbs : list Z) (count : Z) : Z := fold_left Z.lor (sublist 0 count limbs) 0.

Lemma limbs_joined_step : forall limbs count, 0 <= count < Zlength limbs ->
  limbs_joined limbs (count + 1) = Z.lor (limbs_joined limbs count) (Znth count limbs).
Proof.
  intros limbs count is_place. unfold limbs_joined.
  rewrite (sublist_split 0 count (count + 1)) by lia. rewrite sublist_len_1 by lia. rewrite fold_left_app. reflexivity.
Qed.

Lemma limbs_joined_fit : forall value count, 0 <= count <= 9 ->
  0 <= limbs_joined (limbs_of_number 9 value) count < 2 ^ 64.
Proof.
  intros value count is_count. rewrite <- (Z2Nat.id count) by lia.
  assert (is_small : (Z.to_nat count <= 9)%nat) by lia. revert is_small.
  induction (Z.to_nat count) as [|smaller IH]; intros is_small.
  - unfold limbs_joined. rewrite sublist_nil. cbn [fold_left]. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, limbs_joined_step by (rewrite nine_limbs_of; lia).
    specialize (IH ltac:(lia)). pose proof (scalar_limb_fits value (Z.of_nat smaller) ltac:(lia)) as limb_fits.
    split; [apply Z.lor_nonneg; lia|].
    destruct (Z.eq_dec (Z.lor (limbs_joined (limbs_of_number 9 value) (Z.of_nat smaller))
                 (Znth (Z.of_nat smaller) (limbs_of_number 9 value))) 0) as [-> | not_zero]; [lia|].
    apply Z.log2_lt_pow2; [pose proof (Z.lor_nonneg (limbs_joined (limbs_of_number 9 value) (Z.of_nat smaller))
      (Znth (Z.of_nat smaller) (limbs_of_number 9 value))); lia|].
    rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
    + destruct (Z.eq_dec (limbs_joined (limbs_of_number 9 value) (Z.of_nat smaller)) 0) as [->|];
        [cbn; lia | apply Z.log2_lt_pow2; lia].
    + destruct (Z.eq_dec (Znth (Z.of_nat smaller) (limbs_of_number 9 value)) 0) as [->|];
        [cbn; lia | apply Z.log2_lt_pow2; lia].
Qed.

Lemma limbs_joined_zero : forall value, is_scalar value ->
  (limbs_joined (limbs_of_number 9 value) 9 =? 0) = (value =? 0).
Proof.
  intros value is_value.
  assert (all_or_none : forall count, 0 <= count <= 9 -> (limbs_joined (limbs_of_number 9 value) count = 0 <->
      prefix_value (limbs_of_number 9 value) count = 0)).
  { intros count is_count. rewrite <- (Z2Nat.id count) by lia.
    assert (is_small : (Z.to_nat count <= 9)%nat) by lia. revert is_small.
    induction (Z.to_nat count) as [|smaller IH]; intros is_small.
    - unfold limbs_joined, prefix_value. rewrite sublist_nil. cbn [fold_left limbs_value]. tauto.
    - rewrite Nat2Z.inj_succ, <- Z.add_1_r, limbs_joined_step, prefix_value_step by (rewrite nine_limbs_of; lia).
      rewrite Z.lor_eq_0_iff, (IH ltac:(lia)).
      pose proof (scalar_limb_fits value (Z.of_nat smaller) ltac:(lia)) as limb_fits.
      pose proof (prefix_value_bounds (limbs_of_number 9 value) (Z.of_nat smaller)
                    (limbs_of_number_fit 9 value ltac:(lia)) ltac:(lia)) as prefix_fits.
      assert (0 < 2 ^ (limb_bits * Z.of_nat smaller)) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia). nia. }
  specialize (all_or_none 9 ltac:(lia)). rewrite prefix_value_all, scalar_limbs_value in all_or_none
    by (assumption || apply nine_limbs_of).
  destruct (Z.eqb_spec (limbs_joined (limbs_of_number 9 value) 9) 0), (Z.eqb_spec value 0); tauto.
Qed.

Lemma body_scalar_zero_mask : semax_body Vprog Gprog f_p521_scalar_zero_mask scalar_zero_mask_spec.
Proof.
  start_function. rename H into is_value. unfold scalar_words.
  forward.
  forward_for_simple_bound 9 (EX place : Z,
    PROP ()
    LOCAL (temp _any_bit (Vlong (Int64.repr (limbs_joined (limbs_of_number 9 value) place))); temp _scalar scalar)
    SEP (data_at sh scalar_type (words (limbs_of_number 9 value)) scalar))%assert.
  - entailer!.
  - pose proof (scalar_limb_fits value i ltac:(lia)) as limb_fits.
    pose proof (limbs_joined_fit value i ltac:(lia)) as joined_fits.
    forward.
    { entailer!. rewrite Znth_words by (rewrite nine_limbs_of; lia). exact I. }
    rewrite Znth_words by (rewrite nine_limbs_of; lia).
    forward. entailer!. rewrite limbs_joined_step by (rewrite nine_limbs_of; lia). reflexivity.
  - forward_call (limbs_joined (limbs_of_number 9 value) 9).
    { exact (limbs_joined_fit value 9 ltac:(lia)). }
    forward. rewrite limbs_joined_zero by assumption. entailer!.
Qed.

Lemma body_scalar_is_zero : semax_body Vprog Gprog f_p521_scalar_is_zero scalar_is_zero_spec.
Proof.
  start_function. forward_call (scalar, sh, value). forward_call (value =? 0). forward.
Qed.

Lemma lowest_limb_parity : forall value, 0 <= value ->
  Znth 0 (limbs_of_number 9 value) mod 2 = value mod 2.
Proof.
  intros value is_natural. rewrite Znth_limbs_of_number by lia. rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r.
  apply Z.mod_mod_divide. exists (2 ^ 57). reflexivity.
Qed.

Lemma body_scalar_odd_mask : semax_body Vprog Gprog f_p521_scalar_odd_mask scalar_odd_mask_spec.
Proof.
  start_function. rename H into is_value. unfold scalar_words.
  pose proof (scalar_limb_fits value 0 ltac:(lia)) as limb_fits.
  forward.
  rewrite Znth_words by (rewrite nine_limbs_of; lia).
  forward_call (value mod 2).
  { entailer!. simpl. rewrite <- lowest_limb_parity by (unfold is_scalar in is_value; lia).
    replace (Z.land (Znth 0 (limbs_of_number 9 value)) 1) with (Znth 0 (limbs_of_number 9 value) mod 2)
      by (symmetry; exact (Z.land_ones _ 1 ltac:(lia))).
    reflexivity. }
  { pose proof (Z.mod_pos_bound value 2 ltac:(lia)). lia. }
  forward.
Qed.

Lemma body_scalar_select : semax_body Vprog Gprog f_p521_scalar_select scalar_select_spec.
Proof.
  start_function. unfold scalar_words.
  assert_PROP (field_compatible scalar_type [] selected /\ field_compatible scalar_type [] if_yes /\
               field_compatible scalar_type [] if_no) as are_compatible by entailer!.
  destruct are_compatible as (selected_is_compatible & yes_is_compatible & no_is_compatible).
  rewrite empty_scalar_is_empty_limbs, !scalar_is_its_limbs by assumption.
  forward_call (words_apart yes_share no_share, selected, if_yes, if_no, selected_share, is_yes,
                limbs_of_number 9 yes_value, limbs_of_number 9 no_value, 9); cbn [words_before kept_words words_placed].
  all: try solve [cancel | split; [split; assumption | split; apply limbs_are_words]].
  rewrite <- (scalar_is_its_limbs yes_share), <- (scalar_is_its_limbs no_share) by assumption.
  replace (if is_yes then limbs_of_number 9 yes_value else limbs_of_number 9 no_value)
    with (limbs_of_number 9 (if is_yes then yes_value else no_value)) by (destruct is_yes; reflexivity).
  rewrite <- (scalar_is_its_limbs selected_share) by assumption. entailer!.
Qed.

(* ---- One subtraction of n ---- *)

Lemma short_limbs_value : forall value, 0 <= value < 2 ^ 522 -> limbs_value (limbs_of_number 9 value) = value.
Proof. intros value is_short. rewrite limbs_of_number_value by lia. now apply Z.mod_small. Qed.

Lemma one_subtraction : forall value, 0 <= value < 2 * group_order ->
  value mod group_order = if value <? group_order then value else value - group_order.
Proof.
  intros value is_small. destruct (Z.ltb_spec value group_order) as [is_below | is_above]; [now apply Z.mod_small|].
  symmetry. apply (Z.mod_unique value group_order 1); lia.
Qed.

Lemma body_subtract_order_once :
  semax_body Vprog Gprog f_p521_subtract_order_once subtract_order_once_spec.
Proof.
  start_function. rename H into is_small. pose proof order_is_short as is_short.
  pose proof (one_subtraction value is_small) as rest.
  hide_order_limbs.
  forward_call (operand_apart Ers, v_difference, limbs, gv _P521_ORDER_LIMBS, Tsh, sh, limbs_of_number 9 value,
                order_numbers); cbn [value_before kept_value placed_alone].
  { cancel. }
  { split; [auto | exact (limbs_of_number_fit 9 value ltac:(lia))]. }
  rewrite order_value, short_limbs_value by lia.
  forward_call (borrow_of value group_order).
  { unfold borrow_of. destruct (_ <? _); [right | left]; reflexivity. }
  replace (borrow_of value group_order =? 1) with (value <? group_order)
    by (unfold borrow_of; destruct (_ <? _); reflexivity).
  forward_call (selected_is_yes Tsh, limbs, limbs, v_difference, sh, value <? group_order, limbs_of_number 9 value,
                limbs_of_number 9 (value - group_order), 9); cbn [words_before kept_words words_placed].
  { cancel. }
  { split; [auto | split; apply limbs_are_words]. }
  replace (if value <? group_order then limbs_of_number 9 value else limbs_of_number 9 (value - group_order))
    with (limbs_of_number 9 (value mod group_order)) by (rewrite rest; destruct (_ <? _); reflexivity).
  wipe_array (tarray tulong 9) v_difference (words (limbs_of_number 9 (value - group_order))).
  entailer!.
Qed.

(* ---- The sum, limb by limb ---- *)

(* The carry into a limb: what the lower limbs of both numbers leave. *)
Definition carry_into (left right place : Z) : Z :=
  (left mod 2 ^ (limb_bits * place) + right mod 2 ^ (limb_bits * place)) / 2 ^ (limb_bits * place).

Lemma carry_is_a_bit : forall left right place, 0 <= place -> 0 <= carry_into left right place <= 1.
Proof.
  intros left right place is_place. unfold carry_into.
  assert (unit_positive : 0 < 2 ^ (limb_bits * place)) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  pose proof (Z.mod_pos_bound left _ unit_positive). pose proof (Z.mod_pos_bound right _ unit_positive).
  split; [apply Z.div_pos; lia|]. apply Z.lt_succ_r, Z.div_lt_upper_bound; lia.
Qed.

Lemma limb_of_sum : forall left right place, 0 <= place < 9 ->
  Znth place (limbs_of_number 9 (left + right))
  = (Znth place (limbs_of_number 9 left) + Znth place (limbs_of_number 9 right) + carry_into left right place)
    mod 2 ^ limb_bits.
Proof.
  intros left right place is_place. rewrite !Znth_limbs_of_number by lia. unfold carry_into.
  assert (unit_positive : 0 < 2 ^ (limb_bits * place)) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  set (unit := 2 ^ (limb_bits * place)) in *.
  replace (left + right) with ((left / unit + right / unit) * unit + (left mod unit + right mod unit))
    by (rewrite (Z.div_mod left unit) at 3 by lia; rewrite (Z.div_mod right unit) at 3 by lia; ring).
  rewrite Z.div_add_l by lia.
  rewrite (Z.add_mod (_ mod _ + _ mod _)), <- (Z.add_mod (left / unit)) by (apply Z.pow_nonzero; unfold limb_bits; lia).
  rewrite <- Z.add_mod by (apply Z.pow_nonzero; unfold limb_bits; lia). reflexivity.
Qed.

Lemma next_carry : forall left right place, 0 <= place < 9 ->
  carry_into left right (place + 1)
  = (Znth place (limbs_of_number 9 left) + Znth place (limbs_of_number 9 right) + carry_into left right place)
    / 2 ^ limb_bits.
Proof.
  intros left right place is_place. rewrite !Znth_limbs_of_number by lia. unfold carry_into.
  assert (unit_positive : 0 < 2 ^ (limb_bits * place)) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  assert (radix_positive : 0 < 2 ^ limb_bits) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  replace (2 ^ (limb_bits * (place + 1))) with (2 ^ (limb_bits * place) * 2 ^ limb_bits)
    by (rewrite <- Z.pow_add_r by (unfold limb_bits; lia); f_equal; unfold limb_bits; lia).
  set (unit := 2 ^ (limb_bits * place)) in *. set (radix := 2 ^ limb_bits) in *.
  rewrite !Z.rem_mul_r by lia. rewrite <- Z.div_div by lia. f_equal.
  replace (left mod unit + unit * (left / unit mod radix) + (right mod unit + unit * (right / unit mod radix)))
    with ((left / unit mod radix + right / unit mod radix) * unit + (left mod unit + right mod unit)) by ring.
  apply Z.div_add_l. lia.
Qed.

Definition running_sum (layout : placement) (sum_share : share) (sum left right : val) (left_value right_value
    place : Z) : mpred :=
  let sum_with old := data_at sum_share scalar_type (overwritten old (left_value + right_value) place) sum in
  match layout with
  | all_apart left_share right_share =>
      sum_with (Zrepeat Vundef 9) * scalar_at left_share left_value left * scalar_at right_share right_value right
  | left_is_right operand_share => sum_with (Zrepeat Vundef 9) * scalar_at operand_share left_value left
  | result_is_left right_share => sum_with (scalar_words left_value) * scalar_at right_share right_value right
  | result_is_right left_share => sum_with (scalar_words right_value) * scalar_at left_share left_value left
  | all_the_same => sum_with (scalar_words left_value)
  end%logic.

Lemma scalar_words_length : forall value, Zlength (scalar_words value) = 9.
Proof. intros. unfold scalar_words, words. rewrite Zlength_map. apply nine_limbs_of. Qed.

Lemma scalar_word : forall value place, 0 <= place < 9 ->
  Znth place (scalar_words value) = Vlong (Int64.repr (Znth place (limbs_of_number 9 value))).
Proof. intros. unfold scalar_words. apply Znth_words. rewrite nine_limbs_of. lia. Qed.

(* A limb of an operand, read where the result may already write its first limbs. *)
Ltac read_operand :=
  forward;
  [ entailer!; rewrite ?overwritten_unread by (first [apply scalar_words_length | lia]); rewrite scalar_word by lia;
    exact I |];
  rewrite ?overwritten_unread by (first [apply scalar_words_length | lia]); rewrite scalar_word by lia.

Lemma running_sum_end : forall layout sum_share sum left right left_value right_value,
  placed_values layout sum left right left_value right_value ->
  running_sum layout sum_share sum left right left_value right_value 9
  = (scalar_at sum_share (left_value + right_value) sum *
     kept_values scalar_type layout left right (scalar_words left_value) (scalar_words right_value))%logic.
Proof.
  intros layout sum_share sum left right left_value right_value is_placed. unfold running_sum, scalar_words.
  destruct layout; cbn [kept_values]; rewrite overwritten_end, ?sepcon_emp, ?sepcon_assoc; reflexivity.
Qed.

(* One turn of the loop: both limbs and the carry, 58 bits kept, the rest carried. *)
Ltac one_turn_of_the_sum :=
  Intros; read_operand; read_operand; forward; forward; forward;
  rewrite !add64_repr; fold_constants; rewrite low_mask, low_bits by (unfold limb_bits; lia);
  rewrite <- limb_of_sum by lia; rewrite shift_right_word by lia; rewrite <- next_carry by lia;
  rewrite overwritten_step by (first [apply scalar_words_length | apply Zlength_Zrepeat; lia | lia]);
  unfold running_sum; entailer!.

Lemma body_scalar_add : semax_body Vprog Gprog f_p521_scalar_add scalar_add_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into is_left. rename H1 into is_right.
  forward.
  forward_for_simple_bound 9 (EX place : Z,
    PROP ()
    LOCAL (temp _carry (Vlong (Int64.repr (carry_into left_value right_value place))); temp _sum sum; temp _left left;
           temp _right right; gvars gv)
    SEP (running_sum layout sum_share sum left right left_value right_value place; order_limbs gv))%assert.
  - replace (carry_into left_value right_value 0) with 0
      by (unfold carry_into; rewrite Z.mul_0_r, Z.pow_0_r, !Z.mod_1_r; reflexivity).
    entailer!. unfold running_sum. destruct layout; cbn [values_before]; rewrite overwritten_start by
      (first [apply Zlength_Zrepeat; lia | unfold scalar_words, words; rewrite Zlength_map; apply nine_limbs_of]);
      apply derives_refl.
  - pose proof (scalar_limb_fits left_value i ltac:(lia)) as left_fits.
    pose proof (scalar_limb_fits right_value i ltac:(lia)) as right_fits.
    pose proof (carry_is_a_bit left_value right_value i ltac:(lia)) as carry_fits.
    unfold running_sum. destruct layout as [left_share right_share | operand_share | right_share | left_share |];
      cbn [placed_values] in is_placed.
    + destruct is_placed as [left_readable right_readable]. one_turn_of_the_sum.
    + destruct is_placed as (operand_readable & same_address & same_value). subst right right_value.
      one_turn_of_the_sum.
    + destruct is_placed as [right_readable same_address]. subst left. one_turn_of_the_sum.
    + destruct is_placed as [left_readable same_address]. subst right. one_turn_of_the_sum.
    + destruct is_placed as (same_left & same_right & same_value). subst left right right_value. one_turn_of_the_sum.
  - rewrite running_sum_end by exact is_placed.
    assert_PROP (field_compatible scalar_type [] sum) as sum_is_compatible by entailer!.
    rewrite (scalar_is_its_limbs sum_share) by assumption. Intros.
    forward_call (sum, sum_share, left_value + right_value, gv).
    { unfold is_scalar in *. lia. }
    rewrite <- (scalar_is_its_limbs sum_share) by assumption. entailer!.
Qed.

(* ---- The opposite ---- *)

Lemma opposite_value : forall value, is_scalar value ->
  - value mod group_order = if value =? 0 then 0 else group_order - value.
Proof.
  intros value [is_natural is_below]. destruct (Z.eqb_spec value 0) as [-> | not_zero]; [reflexivity|].
  symmetry. apply (Z.mod_unique (- value) group_order (-1)); lia.
Qed.

(* Zero takes the place of n - 0 = n, which is not reduced. *)
Ltac zero_or_difference gv negated negated_share value opposite :=
  forward_call (selected_is_no Ers, negated, gv _P521_SCALAR_ZERO, negated, negated_share, value =? 0,
                limbs_of_number 9 0, limbs_of_number 9 (group_order - value), 9);
  cbn [words_before kept_words words_placed];
  [ cancel | split; [auto | split; apply limbs_are_words] |];
  replace (if value =? 0 then limbs_of_number 9 0 else limbs_of_number 9 (group_order - value))
    with (limbs_of_number 9 (- value mod group_order)) by (rewrite opposite; destruct (value =? 0); reflexivity).

Lemma body_scalar_negate : semax_body Vprog Gprog f_p521_scalar_negate scalar_negate_spec.
Proof.
  start_function. rename H into is_placed. rename H0 into is_value. pose proof order_is_short as is_short.
  pose proof (opposite_value value is_value) as opposite. pose proof is_value as [is_natural is_below].
  destruct layout as [scalar_share |]; cbn [value_before kept_value placed_alone] in *; Intros.
  - forward_call (scalar, scalar_share, value).
    hide_order_limbs. unfold scalar_zero.
    assert_PROP (field_compatible scalar_type [] negated /\ field_compatible scalar_type [] scalar /\
                 field_compatible scalar_type [] (gv _P521_SCALAR_ZERO)) as are_compatible by entailer!.
    destruct are_compatible as (negated_is_compatible & scalar_is_compatible & zero_is_compatible).
    rewrite empty_scalar_is_empty_limbs, !scalar_is_its_limbs by assumption.
    forward_call (operand_apart scalar_share, negated, gv _P521_ORDER_LIMBS, scalar, negated_share, Ers, order_numbers,
                  limbs_of_number 9 value); cbn [value_before kept_value placed_alone].
    { cancel. }
    { exact (limbs_of_number_fit 9 value ltac:(lia)). }
    rewrite order_value, scalar_limbs_value by assumption.
    zero_or_difference gv negated negated_share value opposite.
    rewrite <- (scalar_is_its_limbs negated_share), <- (scalar_is_its_limbs scalar_share), <- (scalar_is_its_limbs Ers)
      by assumption.
    unfold scalar_zero. entailer!.
  - subst scalar. forward_call (negated, negated_share, value).
    hide_order_limbs. unfold scalar_zero.
    assert_PROP (field_compatible scalar_type [] negated /\ field_compatible scalar_type [] (gv _P521_SCALAR_ZERO))
      as are_compatible by entailer!.
    destruct are_compatible as [negated_is_compatible zero_is_compatible].
    rewrite !scalar_is_its_limbs by assumption.
    forward_call (in_place, negated, gv _P521_ORDER_LIMBS, negated, negated_share, Ers, order_numbers,
                  limbs_of_number 9 value); cbn [value_before kept_value placed_alone].
    { exact (limbs_of_number_fit 9 value ltac:(lia)). }
    rewrite order_value, scalar_limbs_value by assumption.
    zero_or_difference gv negated negated_share value opposite.
    rewrite <- (scalar_is_its_limbs negated_share), <- (scalar_is_its_limbs Ers) by assumption.
    unfold scalar_zero. entailer!.
Qed.
