(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The response of a signature read in C, from src/scalar.h: the difference of two numbers in limbs with its
   borrow, the comparison with n, and 66 bytes read as a scalar exactly when their number is below n. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Masks Program Operands PointMemory Specs ConstantTime CanonicalForm
  FieldBytes ScalarSpecs.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.

(* ---- The difference, limb by limb ---- *)

(* The number that the first `count` limbs stand for. *)
Definition prefix_value (limbs : list Z) (count : Z) : Z := limbs_value (sublist 0 count limbs).

Lemma prefix_value_step : forall limbs count, 0 <= count < Zlength limbs ->
  prefix_value limbs (count + 1) = prefix_value limbs count + 2 ^ (limb_bits * count) * Znth count limbs.
Proof.
  intros limbs count is_place. unfold prefix_value.
  rewrite (sublist_split 0 count (count + 1)) by lia. rewrite limbs_value_app.
  rewrite Zlength_sublist by lia. rewrite sublist_len_1 by lia. cbn [limbs_value].
  replace (count - 0) with count by lia. ring.
Qed.

Lemma prefix_value_bounds : forall limbs count, nine_limbs limbs -> 0 <= count <= 9 ->
  0 <= prefix_value limbs count < 2 ^ (limb_bits * count).
Proof.
  intros limbs count [has_nine all_fit] is_count. unfold prefix_value.
  pose proof (limbs_value_below (sublist 0 count limbs)) as bounds.
  rewrite Zlength_sublist in bounds by lia. replace (count - 0) with count in bounds by lia.
  apply bounds. apply Forall_sublist. exact all_fit.
Qed.

Lemma prefix_value_all : forall limbs, Zlength limbs = 9 -> prefix_value limbs 9 = limbs_value limbs.
Proof. intros limbs has_nine. unfold prefix_value. rewrite sublist_same by lia. reflexivity. Qed.

(* The first limbs, and those above them. *)
Lemma prefix_value_split : forall limbs count, Zlength limbs = 9 -> 0 <= count <= 9 ->
  limbs_value limbs = prefix_value limbs count + 2 ^ (limb_bits * count) * limbs_value (sublist count 9 limbs).
Proof.
  intros limbs count has_nine is_count. unfold prefix_value.
  rewrite <- (sublist_same 0 9 limbs) at 1 by lia. rewrite (sublist_split 0 count 9) by lia.
  rewrite limbs_value_app, Zlength_sublist by lia. replace (count - 0) with count by lia. reflexivity.
Qed.

(* A limb of a number does not see what is added at a higher limb. *)
Lemma limb_of_higher_sum : forall number added place higher, 0 <= place < higher ->
  (number + 2 ^ (limb_bits * higher) * added) / 2 ^ (limb_bits * place) mod 2 ^ limb_bits
  = number / 2 ^ (limb_bits * place) mod 2 ^ limb_bits.
Proof.
  intros number added place higher is_below.
  replace (2 ^ (limb_bits * higher))
    with (2 ^ (limb_bits * place) * (2 ^ limb_bits * 2 ^ (limb_bits * (higher - place - 1))))
    by (rewrite <- !Z.pow_add_r by (unfold limb_bits; lia); f_equal; unfold limb_bits; lia).
  rewrite <- Z.mul_assoc, Z.mul_comm, Z.div_add by (apply Z.pow_nonzero; unfold limb_bits; lia).
  rewrite <- Z.mul_assoc, (Z.mul_comm (2 ^ limb_bits)), Z.mod_add by (apply Z.pow_nonzero; unfold limb_bits; lia).
  reflexivity.
Qed.

(* The difference of the first limbs, and its borrow. *)
Definition partial_difference (minuend subtrahend : list Z) (count : Z) : Z :=
  prefix_value minuend count - prefix_value subtrahend count.

Definition partial_borrow (minuend subtrahend : list Z) (count : Z) : Z :=
  borrow_of (prefix_value minuend count) (prefix_value subtrahend count).

(* What one turn of the loop computes before it keeps 58 bits: the two limbs and the borrow before. *)
Definition wrapped_limb (minuend subtrahend : list Z) (count : Z) : Z :=
  Znth count minuend - Znth count subtrahend - partial_borrow minuend subtrahend count.

Lemma borrow_bit : forall minuend subtrahend count, 0 <= partial_borrow minuend subtrahend count <= 1.
Proof. intros. unfold partial_borrow, borrow_of. destruct (_ <? _); lia. Qed.

(* The difference after one more limb is the wrapped limb at its place, above what is left below it. *)
Lemma partial_difference_step : forall minuend subtrahend count,
  nine_limbs minuend -> nine_limbs subtrahend -> 0 <= count < 9 ->
  partial_difference minuend subtrahend (count + 1)
  = wrapped_limb minuend subtrahend count * 2 ^ (limb_bits * count)
    + partial_difference minuend subtrahend count mod 2 ^ (limb_bits * count).
Proof.
  intros minuend subtrahend count minuend_limbs subtrahend_limbs is_place.
  pose proof (prefix_value_bounds minuend count minuend_limbs ltac:(lia)) as minuend_bounds.
  pose proof (prefix_value_bounds subtrahend count subtrahend_limbs ltac:(lia)) as subtrahend_bounds.
  destruct minuend_limbs as [minuend_nine _]. destruct subtrahend_limbs as [subtrahend_nine _].
  unfold partial_difference, wrapped_limb, partial_borrow, borrow_of.
  rewrite !prefix_value_step by lia.
  set (unit := 2 ^ (limb_bits * count)) in *.
  destruct (Z.ltb_spec (prefix_value minuend count) (prefix_value subtrahend count)) as [is_below | is_not_below].
  - rewrite <- (Z.mod_unique (prefix_value minuend count - prefix_value subtrahend count) unit (-1)
      (prefix_value minuend count - prefix_value subtrahend count + unit)) by lia.
    ring.
  - rewrite Z.mod_small by lia. ring.
Qed.

Lemma partial_borrow_step : forall minuend subtrahend count,
  nine_limbs minuend -> nine_limbs subtrahend -> 0 <= count < 9 ->
  partial_borrow minuend subtrahend (count + 1) = if wrapped_limb minuend subtrahend count <? 0 then 1 else 0.
Proof.
  intros minuend subtrahend count minuend_limbs subtrahend_limbs is_place.
  pose proof (partial_difference_step minuend subtrahend count minuend_limbs subtrahend_limbs is_place) as step.
  assert (unit_positive : 0 < 2 ^ (limb_bits * count)) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  pose proof (Z.mod_pos_bound (partial_difference minuend subtrahend count) (2 ^ (limb_bits * count)) unit_positive)
    as remainder_bounds.
  set (remainder := partial_difference minuend subtrahend count mod 2 ^ (limb_bits * count)) in *.
  set (unit := 2 ^ (limb_bits * count)) in *.
  set (wrapped := wrapped_limb minuend subtrahend count) in *.
  unfold partial_borrow, borrow_of. unfold partial_difference in step.
  destruct (Z.ltb_spec wrapped 0) as [is_negative | is_not_negative];
    destruct (Z.ltb_spec (prefix_value minuend (count + 1)) (prefix_value subtrahend (count + 1))); nia.
Qed.

(* The limb at the place of the turn is the wrapped limb on 58 bits. *)
Lemma limb_of_partial_difference : forall minuend subtrahend count,
  nine_limbs minuend -> nine_limbs subtrahend -> 0 <= count < 9 ->
  partial_difference minuend subtrahend (count + 1) / 2 ^ (limb_bits * count) mod 2 ^ limb_bits
  = wrapped_limb minuend subtrahend count mod 2 ^ limb_bits.
Proof.
  intros minuend subtrahend count minuend_limbs subtrahend_limbs is_place.
  rewrite partial_difference_step by assumption.
  assert (unit_positive : 0 < 2 ^ (limb_bits * count)) by (apply Z.pow_pos_nonneg; unfold limb_bits; lia).
  rewrite Z.div_add_l by lia. rewrite (Z.div_small (_ mod _)) by (apply Z.mod_pos_bound; lia).
  rewrite Z.add_0_r. reflexivity.
Qed.

(* The whole difference has the same limb there. *)
Lemma limb_of_difference : forall minuend subtrahend count,
  nine_limbs minuend -> nine_limbs subtrahend -> 0 <= count < 9 ->
  Znth count (limbs_of_number 9 (limbs_value minuend - limbs_value subtrahend))
  = wrapped_limb minuend subtrahend count mod 2 ^ limb_bits.
Proof.
  intros minuend subtrahend count minuend_limbs subtrahend_limbs is_place.
  rewrite Znth_limbs_of_number by lia.
  pose proof minuend_limbs as [minuend_nine _]. pose proof subtrahend_limbs as [subtrahend_nine _].
  rewrite (prefix_value_split minuend (count + 1)), (prefix_value_split subtrahend (count + 1)) by lia.
  replace (prefix_value minuend (count + 1)
           + 2 ^ (limb_bits * (count + 1)) * limbs_value (sublist (count + 1) 9 minuend)
           - (prefix_value subtrahend (count + 1)
              + 2 ^ (limb_bits * (count + 1)) * limbs_value (sublist (count + 1) 9 subtrahend)))
    with (partial_difference minuend subtrahend (count + 1)
          + 2 ^ (limb_bits * (count + 1))
            * (limbs_value (sublist (count + 1) 9 minuend) - limbs_value (sublist (count + 1) 9 subtrahend)))
    by (unfold partial_difference; ring).
  rewrite limb_of_higher_sum by lia. apply limb_of_partial_difference; assumption.
Qed.

(* ---- One turn in 64 bits ---- *)

Lemma wrapped_limb_bounds : forall minuend subtrahend count,
  nine_limbs minuend -> nine_limbs subtrahend -> 0 <= count < 9 ->
  - 2 ^ limb_bits - 1 < wrapped_limb minuend subtrahend count < 2 ^ limb_bits.
Proof.
  intros minuend subtrahend count [minuend_nine minuend_fit] [subtrahend_nine subtrahend_fit] is_place.
  pose proof (borrow_bit minuend subtrahend count).
  assert (minuend_limb : 0 <= Znth count minuend < 2 ^ limb_bits)
    by (rewrite Forall_forall in minuend_fit; apply minuend_fit, Znth_In; lia).
  assert (subtrahend_limb : 0 <= Znth count subtrahend < 2 ^ limb_bits)
    by (rewrite Forall_forall in subtrahend_fit; apply subtrahend_fit, Znth_In; lia).
  unfold wrapped_limb. lia.
Qed.

(* The top bit of a small difference wrapped in 64 bits is its sign. *)
Lemma sign_of_wrapped : forall difference, - 2 ^ 62 <= difference < 2 ^ 62 ->
  Int64.shru (Int64.repr difference) (Int64.repr 63) = Int64.repr (if difference <? 0 then 1 else 0).
Proof.
  intros difference is_small. rewrite Int64.shru_div_two_p.
  change (Int64.unsigned (Int64.repr 63)) with 63. f_equal. rewrite Int64.unsigned_repr_eq.
  change Int64.modulus with (2 ^ 64). rewrite two_p_correct.
  destruct (Z.ltb_spec difference 0) as [is_negative | is_not_negative].
  - rewrite <- (Z.mod_unique difference (2 ^ 64) (-1) (difference + 2 ^ 64)) by lia.
    symmetry. apply Z.div_unique with (difference + 2 ^ 64 - 2 ^ 63); lia.
  - rewrite Z.mod_small by lia. apply Z.div_small. lia.
Qed.

(* What one turn writes and keeps as its borrow. *)
Lemma subtraction_turn : forall minuend subtrahend count,
  nine_limbs minuend -> nine_limbs subtrahend -> 0 <= count < 9 ->
  Int64.sub (Int64.sub (Int64.repr (Znth count minuend)) (Int64.repr (Znth count subtrahend)))
    (Int64.repr (partial_borrow minuend subtrahend count))
  = Int64.repr (wrapped_limb minuend subtrahend count).
Proof.
  intros minuend subtrahend count minuend_limbs subtrahend_limbs is_place.
  rewrite !sub64_repr. reflexivity.
Qed.

(* ---- A result that a loop writes, maybe over an operand ---- *)

Lemma nine_limbs_of : forall value, Zlength (limbs_of_number 9 value) = 9.
Proof. intros. apply Zlength_limbs_of_number. lia. Qed.

(* The result during the loop: its first limbs, then what was there. An operand that the result writes over is
   still whole from the place of the turn up. *)
Definition overwritten (old : list val) (result place : Z) : list val :=
  sublist 0 place (words (limbs_of_number 9 result)) ++ sublist place 9 old.

Lemma overwritten_start : forall old result, Zlength old = 9 -> overwritten old result 0 = old.
Proof. intros. unfold overwritten. rewrite sublist_nil, app_nil_l. now apply sublist_same. Qed.

Lemma overwritten_end : forall old result, overwritten old result 9 = words (limbs_of_number 9 result).
Proof.
  intros. unfold overwritten. rewrite sublist_nil, app_nil_r. apply sublist_same; [lia|].
  unfold words. rewrite Zlength_map, nine_limbs_of. reflexivity.
Qed.

Lemma overwritten_step : forall old result place, Zlength old = 9 -> 0 <= place < 9 ->
  upd_Znth place (overwritten old result place) (Vlong (Int64.repr (Znth place (limbs_of_number 9 result))))
  = overwritten old result (place + 1).
Proof.
  intros old result place has_nine is_place. unfold overwritten.
  assert (result_nine : Zlength (words (limbs_of_number 9 result)) = 9)
    by (unfold words; rewrite Zlength_map; apply nine_limbs_of).
  rewrite <- Znth_words by (rewrite nine_limbs_of; lia).
  set (new := words (limbs_of_number 9 result)) in *. clearbody new. list_solve.
Qed.

Lemma overwritten_unread : forall old result place, Zlength old = 9 -> 0 <= place < 9 ->
  Znth place (overwritten old result place) = Znth place old.
Proof.
  intros old result place has_nine is_place. unfold overwritten.
  assert (result_nine : Zlength (words (limbs_of_number 9 result)) = 9)
    by (unfold words; rewrite Zlength_map; apply nine_limbs_of).
  set (new := words (limbs_of_number 9 result)) in *. clearbody new. list_solve.
Qed.

Definition running_difference (layout : unary_placement) (difference_share : share) (difference subtrahend : val)
    (subtrahend_limbs : list Z) (result place : Z) : mpred :=
  match layout with
  | operand_apart subtrahend_share =>
      data_at difference_share (tarray tulong 9) (overwritten (Zrepeat Vundef 9) result place) difference *
      data_at subtrahend_share (tarray tulong 9) (words subtrahend_limbs) subtrahend
  | in_place => data_at difference_share (tarray tulong 9) (overwritten (words subtrahend_limbs) result place) difference
  end%logic.

Ltac read_limb :=
  forward; rewrite ?overwritten_unread by (first [reflexivity | unfold words; rewrite Zlength_map; assumption | lia]);
  rewrite Znth_words by lia; [entailer! |].

(* One turn of the loop, once the placement is known. *)
Ltac one_turn_of_the_difference place minuend_limbs subtrahend_limbs minuend_fit subtrahend_fit :=
  Intros; do 2 read_limb; do 3 forward;
  rewrite subtraction_turn by (assumption || lia);
  fold_constants; rewrite low_mask, low_bits by (unfold limb_bits; lia);
  pose proof (wrapped_limb_bounds minuend_limbs subtrahend_limbs place minuend_fit subtrahend_fit ltac:(lia))
    as wrapped_bounds;
  rewrite sign_of_wrapped by (unfold limb_bits in wrapped_bounds; lia);
  rewrite <- limb_of_difference by (assumption || lia);
  rewrite overwritten_step by (first [reflexivity | unfold words; rewrite Zlength_map; assumption | lia]);
  rewrite partial_borrow_step by (assumption || lia);
  unfold running_difference; entailer!.

Lemma body_subtract_limbs : semax_body Vprog Gprog f_p521_subtract_limbs subtract_limbs_spec.
Proof.
  start_function.
  rename H into is_placed. rename H0 into minuend_fit. rename H1 into subtrahend_fit.
  pose proof minuend_fit as [minuend_nine _]. pose proof subtrahend_fit as [subtrahend_nine _].
  forward.
  forward_for_simple_bound 9 (EX place : Z,
    PROP ()
    LOCAL (temp _borrow (Vlong (Int64.repr (partial_borrow minuend_limbs subtrahend_limbs place)));
           temp _difference difference; temp _minuend minuend; temp _subtrahend subtrahend)
    SEP (running_difference layout difference_share difference subtrahend subtrahend_limbs
           (limbs_value minuend_limbs - limbs_value subtrahend_limbs) place;
         data_at minuend_share (tarray tulong 9) (words minuend_limbs) minuend))%assert.
  - entailer!. unfold running_difference. destruct layout; cbn [value_before]; rewrite overwritten_start
      by (first [reflexivity | unfold words; rewrite Zlength_map; assumption]); apply derives_refl.
  - unfold running_difference. destruct layout as [subtrahend_share |]; cbn [placed_alone] in is_placed;
      [| subst subtrahend]; one_turn_of_the_difference i minuend_limbs subtrahend_limbs minuend_fit subtrahend_fit.
  - unfold partial_borrow. rewrite !prefix_value_all by assumption.
    forward. unfold running_difference. destruct layout; cbn [kept_value]; rewrite overwritten_end; cancel.
Qed.

(* ---- The comparison with n ---- *)

Lemma limbs_of_number_fit : forall count value, 0 <= count -> nine_limbs (limbs_of_number 9 value).
Proof.
  intros count value _. split; [rewrite Zlength_limbs_of_number; lia |].
  apply Forall_Znth. intros place is_place. rewrite Zlength_limbs_of_number in is_place by lia.
  rewrite Znth_limbs_of_number by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; unfold limb_bits; lia.
Qed.

Lemma order_limbs_fit : nine_limbs (limbs_of_number 9 group_order).
Proof. apply (limbs_of_number_fit 9). lia. Qed.

Lemma order_limbs_value : limbs_value (limbs_of_number 9 group_order) = group_order.
Proof.
  rewrite limbs_of_number_value by (unfold group_order; lia).
  apply Z.mod_small. unfold group_order, limb_bits. split; [lia | vm_compute; reflexivity].
Qed.

(* The limbs of n stay behind a name: `simpl`, in the tactics of VST, would compute their divisions. *)
Ltac hide_order_limbs :=
  unfold order_limbs in *;
  pose proof order_limbs_fit as order_fit; pose proof order_limbs_value as order_value;
  set (order_numbers := limbs_of_number 9 group_order) in *;
  clearbody order_numbers.

Lemma body_is_below_order : semax_body Vprog Gprog f_p521_is_below_order is_below_order_spec.
Proof.
  start_function.
  rename H into numbers_fit.
  hide_order_limbs.
  forward_call (operand_apart Ers, v_difference, limbs, gv _P521_ORDER_LIMBS, Tsh, sh, numbers, order_numbers);
    cbn [value_before kept_value placed_alone].
  { cancel. }
  { auto. }
  rewrite order_value.
  assert_PROP (field_compatible (tarray tulong 9) [] v_difference) as difference_compatible by entailer!.
  sep_apply (data_at_memory_block Tsh (tarray tulong 9)
    (words (limbs_of_number 9 (limbs_value numbers - group_order))) v_difference).
  forward_call (v_difference, Tsh, sizeof (tarray tulong 9)).
  { simpl. rep_lia. }
  forward_call (borrow_of (limbs_value numbers) group_order).
  { unfold borrow_of. destruct (_ <? _); [right | left]; reflexivity. }
  forward.
  sep_apply (data_at_memory_block Tsh (tarray tuchar (sizeof (tarray tulong 9)))
    (Zrepeat (Vint Int.zero) (sizeof (tarray tulong 9))) v_difference).
  change (sizeof (tarray tuchar (sizeof (tarray tulong 9)))) with (sizeof (tarray tulong 9)).
  rewrite memory_block_data_at_ by exact difference_compatible.
  entailer!.
  unfold borrow_of. destruct (_ <? _); reflexivity.
Qed.

(* ---- 66 bytes read as a scalar ---- *)

Lemma scalar_is_its_limbs : forall sh (limbs : list val) address,
  field_compatible scalar_type [] address ->
  data_at sh scalar_type limbs address = data_at sh (tarray tulong 9) limbs address.
Proof.
  intros sh limbs address is_compatible. unfold scalar_type in *.
  unfold_data_at (data_at sh (Tstruct _p521_scalar noattr) _ address).
  rewrite field_at_data_at, field_compatible_field_address by auto with field_compatible.
  change (nested_field_offset _ _) with 0.
  rewrite isptr_offset_val_zero by apply is_compatible. reflexivity.
Qed.

Lemma empty_scalar_is_empty_limbs : forall sh address,
  field_compatible scalar_type [] address ->
  data_at_ sh scalar_type address = data_at_ sh (tarray tulong 9) address.
Proof.
  intros sh address is_compatible. rewrite data_at__tarray.
  exact (scalar_is_its_limbs sh (Zrepeat Vundef 9) address is_compatible).
Qed.

Lemma masks_both : forall first second,
  Int64.and (Int64.repr (mask_of first)) (Int64.repr (mask_of second)) = Int64.repr (mask_of (andb first second)).
Proof. intros [] []; reflexivity. Qed.

(* The first byte is 0 or 1 and the limbs are below n exactly when the number is below n. *)
Lemma below_order_by_first_byte : forall numbers, Zlength numbers = 66 -> Forall fits_byte numbers ->
  andb (Znth 0 numbers / 2 =? 0) (limbs_value (limbs_of_number 9 (big_endian_value numbers)) <? group_order)
  = (big_endian_value numbers <? group_order).
Proof.
  intros numbers has_sixty_six all_fit.
  pose proof (big_endian_value_fits (sublist 1 66 numbers) (Forall_sublist _ _ _ _ all_fit)) as tail_fits.
  rewrite Zlength_sublist in tail_fits by lia. replace (66 - 1) with 65 in tail_fits by lia.
  pose proof (byte_at_fits numbers 0 all_fit ltac:(lia)) as first_fits. unfold fits_byte in first_fits.
  pose proof (big_endian_value_fits numbers all_fit) as value_fits. rewrite has_sixty_six in value_fits.
  rewrite limbs_of_number_value by lia. rewrite first_byte_split in * by assumption.
  set (first := Znth 0 numbers) in *. set (rest := big_endian_value (sublist 1 66 numbers)) in *.
  assert (order_bounds : 2 ^ 520 < group_order < 2 ^ 521) by (unfold group_order; split; vm_compute; reflexivity).
  change (2 ^ (limb_bits * 9)) with (2 ^ 522).
  change (2 ^ (8 * 65)) with (2 ^ 520) in tail_fits.
  destruct (Z.eqb_spec (first / 2) 0) as [first_small | first_large]; cbn [andb].
  - assert (first_bit : first <= 1) by (apply Z.div_small_iff in first_small; lia).
    rewrite Z.mod_small by lia. reflexivity.
  - assert (first_two : 2 <= first) by (destruct (Z_le_gt_dec 2 first); [assumption |];
      exfalso; apply first_large; apply Z.div_small; lia).
    symmetry. apply Z.ltb_ge. lia.
Qed.

Lemma body_scalar_from_bytes : semax_body Vprog Gprog f_p521_scalar_from_bytes scalar_from_bytes_spec.
Proof.
  start_function.
  rename H into has_sixty_six. rename H0 into all_fit.
  pose proof (byte_at_fits numbers 0 all_fit ltac:(lia)) as first_fits.
  pose proof (big_endian_value_fits numbers all_fit) as value_fits. rewrite has_sixty_six in value_fits.
  forward.
  { entailer!. rewrite Znth_byte_values by lia. apply byte_is_int; assumption. }
  rewrite Znth_byte_values by lia.
  forward_call (Znth 0 numbers / 2).
  { entailer!. unfold fits_byte in first_fits. rewrite Int.unsigned_repr by rep_lia. fold_constants.
    rewrite shift_right_word by rep_lia. reflexivity. }
  { unfold fits_word, fits_byte in *. split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia. }
  forward.
  assert_PROP (field_compatible scalar_type [] scalar) as scalar_compatible by entailer!.
  rewrite empty_scalar_is_empty_limbs by assumption.
  forward_call (scalar, bytes, scalar_share, bytes_share, 9, numbers).
  { entailer!. simpl. rewrite isptr_offset_val_zero by auto. rewrite has_sixty_six. reflexivity. }
  { rewrite has_sixty_six. cancel. }
  rewrite has_sixty_six.
  forward_call (scalar, scalar_share, limbs_of_number 9 (big_endian_value numbers), gv).
  { apply (limbs_of_number_fit 9). lia. }
  (* The two answers stay behind names: `entailer!` would compute the limbs of the number. *)
  pose proof (below_order_by_first_byte numbers has_sixty_six all_fit) as both_answers.
  set (first_is_small := Znth 0 numbers / 2 =? 0) in *.
  set (limbs_are_below := limbs_value (limbs_of_number 9 (big_endian_value numbers)) <? group_order) in *.
  clearbody first_is_small limbs_are_below.
  forward_call (andb first_is_small limbs_are_below).
  { entailer!. destruct first_is_small, limbs_are_below; reflexivity. }
  rewrite both_answers.
  forward_if.
  - destruct (Z.ltb_spec (big_endian_value numbers) group_order) as [is_below | is_not_below];
      [discriminate |].
    sep_apply (data_at_memory_block scalar_share (tarray tulong 9)
      (words (limbs_of_number 9 (big_endian_value numbers))) scalar).
    forward_call (scalar, scalar_share, sizeof scalar_type).
    all: try solve [simpl; cancel | simpl; rep_lia].
    forward.
    sep_apply (data_at_memory_block scalar_share (tarray tuchar (sizeof scalar_type))
      (Zrepeat (Vint Int.zero) (sizeof scalar_type)) scalar).
    change (sizeof (tarray tuchar (sizeof scalar_type))) with (sizeof scalar_type).
    rewrite memory_block_data_at_ by assumption.
    entailer!.
  - forward.
    destruct (Z.ltb_spec (big_endian_value numbers) group_order) as [is_below | is_not_below];
      [| exfalso; apply H; reflexivity].
    rewrite scalar_is_its_limbs by assumption.
    entailer!.
Qed.
