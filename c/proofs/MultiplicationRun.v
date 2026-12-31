(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The run of doublings of a multiplication in C, and s G - e P: from src/verify_multiply.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs SignedDigits
  ScalarSpecs DigitFacts MultiplicationFormulas MultiplicationSpecs Entries MultiplicationMemory.
Local Open Scope Z_scope.

(* 257 digits: the tactics of VST must not compute them. *)
Local Opaque signed_digits.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.
#[local] Transparent run_of generator_minus_point.

(* ---- The entry that a digit asks for ---- *)

Lemma Znth_is_entry : forall (value_type : Type) (first default : value_type) index (values : list value_type),
  0 <= index < Zlength values -> @Znth value_type first index values = entry_at default values index.
Proof.
  intros value_type first default index values is_index. unfold Znth, entry_at. destruct (Z_lt_dec index 0); [lia |].
  apply nth_indep. rewrite Zlength_correct in is_index. lia.
Qed.

(* The point at a place holds the number at this place. *)
Lemma entry_holds : forall (limbs_type numbers_type : Type) {first_limbs : Inhabitant limbs_type}
    (holds : limbs_type -> numbers_type -> Prop) (default : numbers_type) (limbs : list limbs_type) numbers index,
  Forall2 holds limbs numbers -> 0 <= index < Zlength limbs ->
  holds (Znth index limbs) (entry_at default numbers index).
Proof.
  intros limbs_type numbers_type first_limbs holds default limbs numbers index all_hold is_index.
  rewrite (Znth_is_entry limbs_type first_limbs first_limbs) by exact is_index. unfold entry_at.
  assert (is_place : (Z.to_nat index < length limbs)%nat) by (rewrite Zlength_correct in is_index; lia).
  revert is_place. generalize (Z.to_nat index). clear is_index.
  induction all_hold as [| limb number others other_numbers held others_hold they_hold]; intros place is_place;
    [cbn in is_place; lia |].
  destruct place as [| place]; [exact held |]. apply they_hold. cbn in is_place. lia.
Qed.

(* The address that the C computes for an entry. *)
Lemma address_of_multiple : forall index table, 0 <= index < 8 -> field_compatible multiples_type [ArraySubsc index] table ->
  force_val (sem_binary_operation' Oadd (tptr jacobian_type) tulong table (Vlong (Int64.repr index)))
  = entry_address jacobian_type 8 index table.
Proof.
  intros index table is_index is_there. rewrite entry_address_is by exact is_there.
  destruct is_there as [is_pointer _]. destruct table as [| | | | | block place]; try contradiction.
  change (Vptr block (Ptrofs.add place (Ptrofs.mul (Ptrofs.repr 216) (Ptrofs.of_int64 (Int64.repr index))))
          = Vptr block (Ptrofs.add place (Ptrofs.repr (216 * index)))).
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. rewrite ptrofs_mul_repr. reflexivity.
Qed.

Lemma address_of_point : forall count index table, 0 <= index < 256 -> field_compatible (tarray affine_type count) [ArraySubsc index] table ->
  force_val (sem_binary_operation' Oadd (tptr affine_type) tulong table (Vlong (Int64.repr index)))
  = entry_address affine_type count index table.
Proof.
  intros count index table is_index is_there. rewrite entry_address_is by exact is_there.
  destruct is_there as [is_pointer _]. destruct table as [| | | | | block place]; try contradiction.
  change (Vptr block (Ptrofs.add place (Ptrofs.mul (Ptrofs.repr 144) (Ptrofs.of_int64 (Int64.repr index))))
          = Vptr block (Ptrofs.add place (Ptrofs.repr (144 * index)))).
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. rewrite ptrofs_mul_repr. reflexivity.
Qed.

Lemma body_running_add_multiple :
  semax_body Vprog Gprog f_p521_running_add_multiple running_add_multiple_spec.
Proof.
  start_function.
  rename H into limbs_hold. rename H0 into multiples_hold. rename H1 into has_eight. rename H2 into is_small. rename H3 into is_index.
  digit_cut_to_its_size is_small.
  assert (digit_fits : Int.min_signed <= digit <= Int.max_signed) by (unfold is_small_digit in is_small; change (2 ^ 15) with 32768 in is_small; rep_lia).
  assert (words_length : Zlength (multiples_words multiples) = 8) by (unfold multiples_words; rewrite Zlength_map; exact has_eight).
  pose proof (entry_holds _ _ jacobian_holds (0, 0, 0) multiples multiple_numbers (odd_multiple_index digit) multiples_hold ltac:(lia)) as entry_is.
  set (index := odd_multiple_index digit) in *. set (entry_limbs := Znth index multiples) in *.
  fold jacobian_type.
  forward_if (PROP (digit <> 0)
    LOCAL (lvar _negated_entry jacobian_type v_negated_entry; gvars gv; temp _sum sum_address; temp _table table;
           temp _digit (Vint (Int.repr digit)); temp _mode (answer has_every_case))
    SEP (data_at_ Tsh jacobian_type v_negated_entry; sum_at sh limbs sum sum_address;
         data_at table_share multiples_type (multiples_words multiples) table; point_constants gv)).
  { forward. Exists limbs. entailer!. }
  { forward. entailer!. }
  Intros. rename H into is_not_zero.
  rewrite <- seq_assoc.
  forward_call digit.
  fold index.
  assert_PROP (field_compatible multiples_type [] table) as table_is_there by entailer!.
  assert (entry_is_there : field_compatible multiples_type [ArraySubsc index] table).
  { destruct table_is_there as (? & ? & ? & ? & ?). repeat split; auto; cbn; lia. }
  rewrite (multiples_are_entry_and_others table_share index) by assumption. Intros.
  replace (Znth index (multiples_words multiples)) with (jacobian_lists entry_limbs)
    by (unfold multiples_words, entry_limbs; rewrite Znth_map by lia; reflexivity).
  forward.
  fold jacobian_type. rewrite (address_of_multiple index table is_index entry_is_there).
  change (jacobian_lists entry_limbs) with (jacobian_words entry_limbs).
  assert (next_sum : sum_with_multiple has_every_case multiple_numbers sum digit
    = sum_with has_every_case sum (if 0 <? digit then entry_at (0, 0, 0) multiple_numbers index
                                   else jacobian_opposite (entry_at (0, 0, 0) multiple_numbers index))).
  { unfold sum_with_multiple. destruct (Z.eqb_spec digit 0); [contradiction | reflexivity]. }
  forward_if (PROP (digit < 0)
    LOCAL (temp _entry (entry_address jacobian_type 8 index table); lvar _negated_entry jacobian_type v_negated_entry;
           gvars gv; temp _sum sum_address; temp _mode (answer has_every_case))
    SEP (data_at_ Tsh jacobian_type v_negated_entry; sum_at sh limbs sum sum_address;
         jacobian_at table_share entry_limbs (entry_address jacobian_type 8 index table);
         other_multiples table_share index (multiples_words multiples) table; point_constants gv)).
  { forward_call (sum_address, entry_address jacobian_type 8 index table, sh, table_share, limbs, sum, entry_limbs,
                  entry_at (0, 0, 0) multiple_numbers index, has_every_case, gv).
    Intros result. forward. Exists result.
    rewrite next_sum. destruct (Z.ltb_spec 0 digit); [| lia].
    rewrite (multiples_are_entry_and_others table_share index (multiples_words multiples)) by assumption.
    replace (Znth index (multiples_words multiples)) with (jacobian_lists entry_limbs)
      by (unfold multiples_words, entry_limbs; rewrite Znth_map by lia; reflexivity).
    entailer!. }
  { forward. entailer!. }
  Intros. rename H into is_negative. destruct (Z.ltb_spec 0 digit); [lia |].
  forward_call (operand_apart table_share, v_negated_entry, entry_address jacobian_type 8 index table, Tsh, entry_limbs,
                entry_at (0, 0, 0) multiple_numbers index, gv).
  { cbn [value_before]. unfold point_constants. cancel. }
  Intros negated. rename H0 into negated_holds. cbn [kept_value].
  gather_SEP (field_constant gv _P521_FIELD_ZERO _) (field_constant gv _P521_FIELD_ONE _).
  replace_SEP 0 (point_constants gv) by (unfold point_constants; entailer!).
  forward_call (sum_address, v_negated_entry, sh, Tsh, limbs, sum, negated,
                jacobian_opposite (entry_at (0, 0, 0) multiple_numbers index), has_every_case, gv).
  Intros result. Exists result. rewrite next_sum.
  rewrite (multiples_are_entry_and_others table_share index (multiples_words multiples)) by assumption.
  replace (Znth index (multiples_words multiples)) with (jacobian_lists entry_limbs)
    by (unfold multiples_words, entry_limbs; rewrite Znth_map by lia; reflexivity).
  entailer!.
Qed.

(* A digit of a chunk, as the memory holds it: the default of the lists does not count. *)
Lemma digit_is_there : forall (no_digit : val) (no_row : list val) chunk place chunks,
  0 <= chunk < Zlength chunks -> 0 <= place < Zlength (Znth chunk chunks) ->
  @Znth val no_digit place (@Znth (list val) no_row chunk (chunk_digit_values chunks))
  = Vint (Int.repr (Znth place (Znth chunk chunks))).
Proof.
  intros no_digit no_row chunk place chunks is_chunk is_place. unfold chunk_digit_values.
  rewrite (Znth_any_default (list val) no_row (digit_values [])) by (rewrite Zlength_map; exact is_chunk).
  rewrite Znth_map by exact is_chunk. unfold digit_values.
  rewrite (Znth_any_default val no_digit (Vint (Int.repr 0))) by (rewrite Zlength_map; exact is_place).
  exact (Znth_map place (fun digit => Vint (Int.repr digit)) (Znth chunk chunks) is_place).
Qed.

(* The table of a chunk, and the two others. *)
Definition other_tables (gv : globals) (tables : table_limbs) (chunk : Z) : mpred :=
  if chunk =? 0 then (table_at gv tables 1 * table_at gv tables 2)%logic
  else if chunk =? 1 then (table_at gv tables 0 * table_at gv tables 2)%logic
  else (table_at gv tables 0 * table_at gv tables 1)%logic.

Lemma tables_are_one_and_others : forall gv tables chunk, 0 <= chunk < 3 ->
  tables_at gv tables = (table_at gv tables chunk * other_tables gv tables chunk)%logic.
Proof.
  intros gv tables chunk is_chunk. unfold tables_at, other_tables.
  assert (chunk = 0 \/ chunk = 1 \/ chunk = 2) as [-> | [-> | ->]] by lia; cbn [Z.eqb Pos.eqb];
    apply pred_ext; cancel.
Qed.

Lemma chunk_table_holds : forall tables numbers chunk, tables_hold tables numbers -> 0 <= chunk < 3 ->
  Zlength (chunk_limbs tables chunk) = chunk_entries chunk /\
  Forall2 affine_holds (chunk_limbs tables chunk) (Znth chunk numbers).
Proof.
  intros tables numbers chunk (lowest_length & middle_length & top_length & all_hold) is_chunk.
  inversion all_hold as [| lowest lowest_numbers others other_numbers lowest_holds others_hold]; subst.
  inversion others_hold as [| middle middle_numbers last last_numbers middle_holds last_holds]; subst.
  inversion last_holds as [| top top_numbers none no_numbers top_holds none_holds]; subst. inversion none_holds; subst.
  assert (chunk = 0 \/ chunk = 1 \/ chunk = 2) as [-> | [-> | ->]] by lia; split; assumption.
Qed.

(* What a digit adds: nothing when it is zero, otherwise the entry of the table, or its opposite. *)
Lemma sum_without_entry : forall has_every_case table sum digit, digit = 0 ->
  sum_with_entry has_every_case table sum digit = sum.
Proof. intros has_every_case table sum digit ->. reflexivity. Qed.

Lemma sum_with_one_entry : forall has_every_case table sum digit, digit <> 0 ->
  sum_with_entry has_every_case table sum digit
  = sum_with_affine has_every_case sum
      (if 0 <? digit then entry_at (0, 0) table (odd_multiple_index digit)
       else affine_opposite (entry_at (0, 0) table (odd_multiple_index digit))).
Proof.
  intros has_every_case table sum digit is_not_zero. unfold sum_with_entry.
  destruct (Z.eqb_spec digit 0); [contradiction | reflexivity].
Qed.

Lemma body_plan_add_chunk_term :
  semax_body Vprog Gprog f_p521_plan_add_chunk_term plan_add_chunk_term_spec.
Proof.
  start_function.
  rename H into limbs_hold. rename H0 into tables_are. rename H1 into is_chunk. rename H2 into is_place.
  rename H3 into has_chunks. rename H4 into digits_are.
  destruct digits_are as [has_digits digits_fit_all]. unfold digit_places in *.
  set (digit := Znth place (Znth chunk chunks)) in *.
  assert (digit_fits : is_small_digit digit /\ 0 <= odd_multiple_index digit < chunk_entries chunk).
  { rewrite Forall_Znth in digits_fit_all. apply digits_fit_all. lia. }
  fold affine_type.
  forward.
  { entailer!. cbn [plan_words fst snd]. unfold plan_words. rewrite digit_is_there by lia. fold digit.
    destruct digit_fits as [is_small _]. unfold is_small_digit in is_small. change (2 ^ 15) with 32768 in is_small.
    simpl. change (two_p (16 - 1)) with 32768. rewrite Int.signed_repr by rep_lia. lia. }
  unfold plan_words at 1. rewrite digit_is_there by lia. fold digit. fold (plan_words multiples digits chunks digit_count).
  destruct digit_fits as [is_small is_index]. pose proof is_small as in_range. unfold is_small_digit in in_range. change (2 ^ 15) with 32768 in in_range.
  forward.
  forward_if (PROP (digit <> 0)
    LOCAL (temp _digit (Vint (Int.repr digit)); lvar _negated_entry affine_type v_negated_entry; gvars gv; temp _plan plan;
           temp _sum sum_address; temp _chunk_index (Vlong (Int64.repr chunk)); temp _mode (answer has_every_case))
    SEP (data_at_ Tsh affine_type v_negated_entry;
         data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan;
         sum_at sh limbs sum sum_address; tables_at gv tables; point_constants gv)).
  { forward. Exists limbs. rewrite (sum_without_entry _ _ _ _ H). entailer!. }
  { forward. entailer!. }
  Intros. rename H into is_not_zero.
  rewrite <- !seq_assoc.
  forward_call (chunk, gv).
  forward_call digit.
  set (index := odd_multiple_index digit) in *.
  destruct (chunk_table_holds tables numbers chunk tables_are is_chunk) as [has_entries table_holds].
  set (table := chunk_table gv chunk) in *.
  rewrite (tables_are_one_and_others gv tables chunk) by exact is_chunk. unfold table_at at 1. fold table. Intros.
  assert (entries_fit : 0 <= chunk_entries chunk <= 256) by (unfold chunk_entries; destruct (chunk =? 2); lia).
  assert (has_words : Zlength (map affine_lists (chunk_limbs tables chunk)) = chunk_entries chunk)
    by (rewrite Zlength_map; exact has_entries).
  assert_PROP (field_compatible (tarray affine_type (chunk_entries chunk)) [] table) as table_is_there by entailer!.
  assert (entry_is_there : field_compatible (tarray affine_type (chunk_entries chunk)) [ArraySubsc index] table).
  { destruct table_is_there as (? & ? & ? & ? & ?). repeat split; auto; cbn; lia. }
  rewrite (points_are_entry_and_others Ers (chunk_entries chunk) index) by assumption. Intros.
  pose proof (entry_holds _ _ affine_holds (0, 0) (chunk_limbs tables chunk) (Znth chunk numbers) index table_holds
                ltac:(lia)) as entry_is.
  set (entry_limbs := Znth index (chunk_limbs tables chunk)) in *.
  replace (Znth index (map affine_lists (chunk_limbs tables chunk))) with (affine_lists entry_limbs)
    by (unfold entry_limbs; rewrite Znth_map by lia; reflexivity).
  forward.
  fold affine_type. rewrite (address_of_point (chunk_entries chunk) index table ltac:(lia) entry_is_there).
  change (affine_lists entry_limbs) with (affine_words entry_limbs).
  set (entry := entry_address affine_type (chunk_entries chunk) index table) in *.
  pose proof (sum_with_one_entry has_every_case (Znth chunk numbers) sum digit is_not_zero) as next_sum.
  fold index in next_sum.
  assert (table_again : (affine_at Ers entry_limbs entry *
      other_points Ers (chunk_entries chunk) index (map affine_lists (chunk_limbs tables chunk)) table *
      other_tables gv tables chunk |-- tables_at gv tables)%logic).
  { rewrite (tables_are_one_and_others gv tables chunk) by exact is_chunk. unfold table_at at 1. fold table.
    rewrite (points_are_entry_and_others Ers (chunk_entries chunk) index) by assumption.
    replace (Znth index (map affine_lists (chunk_limbs tables chunk))) with (affine_lists entry_limbs)
      by (unfold entry_limbs; rewrite Znth_map by lia; reflexivity).
    cancel. }
  forward_if (PROP (digit < 0)
    LOCAL (temp _entry entry; lvar _negated_entry affine_type v_negated_entry; gvars gv; temp _sum sum_address;
           temp _mode (answer has_every_case))
    SEP (data_at_ Tsh affine_type v_negated_entry;
         data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan;
         sum_at sh limbs sum sum_address; affine_at Ers entry_limbs entry;
         other_points Ers (chunk_entries chunk) index (map affine_lists (chunk_limbs tables chunk)) table;
         other_tables gv tables chunk; point_constants gv)).
  { forward_call (sum_address, entry, sh, Ers, limbs, sum, entry_limbs, entry_at (0, 0) (Znth chunk numbers) index,
                  has_every_case, gv).
    Intros result. forward. Exists result. rewrite next_sum. destruct (Z.ltb_spec 0 digit); [| lia].
    sep_apply table_again. entailer!. }
  { forward. entailer!. }
  Intros. rename H into is_negative. destruct (Z.ltb_spec 0 digit); [lia |].
  unfold point_constants. Intros.
  forward_call (operand_apart Ers, v_negated_entry, entry, Tsh, entry_limbs, entry_at (0, 0) (Znth chunk numbers) index, gv).
  { cbn [value_before]. cancel. }
  { cbn [placed_alone]. auto. }
  Intros negated. rename H0 into negated_holds. cbn [kept_value].
  gather_SEP (field_constant gv _P521_FIELD_ZERO _) (field_constant gv _P521_FIELD_ONE _).
  replace_SEP 0 (point_constants gv) by (unfold point_constants; entailer!).
  forward_call (sum_address, v_negated_entry, sh, Tsh, limbs, sum, negated,
                affine_opposite (entry_at (0, 0) (Znth chunk numbers) index), has_every_case, gv).
  Intros result. Exists result. rewrite next_sum. sep_apply table_again. entailer!.
  unfold point_constants. cancel.
Qed.

(* ---- The run, place by place ---- *)

(* The terms of the first chunks at one place, in the order of the loop. *)
Fixpoint chunks_done (has_every_case : bool) (tables : list (list affine_numbers)) (chunks : list (list Z)) (place : Z)
    (sum : running_sum) (count : nat) : running_sum :=
  match count with
  | O => sum
  | S earlier =>
    sum_with_entry has_every_case (Znth (Z.of_nat earlier) tables)
      (chunks_done has_every_case tables chunks place sum earlier) (Znth place (Znth (Z.of_nat earlier) chunks))
  end.

Lemma three_elements : forall (value_type : Type) (values : list value_type), Zlength values = 3 ->
  exists first second third, values = [first; second; third].
Proof.
  intros value_type values has_length. rewrite Zlength_correct in has_length.
  destruct values as [| first [| second [| third [| fourth others]]]]; cbn in has_length; try lia.
  now exists first, second, third.
Qed.

Lemma digit_at_place : forall digits place, 0 <= place < Zlength digits ->
  nth (Z.to_nat place) digits 0 = Znth place digits.
Proof. intros digits place is_place. symmetry. exact (Znth_is_entry Z _ 0 place digits is_place). Qed.

Lemma every_chunk_done : forall has_every_case tables chunks place sum,
  Zlength tables = 3 -> Zlength chunks = 3 -> 0 <= place ->
  (forall chunk, 0 <= chunk < 3 -> Zlength (Znth chunk chunks) = digit_places) -> place < digit_places ->
  sum_with_chunks has_every_case tables chunks place sum = chunks_done has_every_case tables chunks place sum 3.
Proof.
  intros has_every_case tables chunks place sum has_tables has_chunks is_natural have_digits is_place.
  destruct (three_elements _ tables has_tables) as (lowest & middle & top & ->).
  destruct (three_elements _ chunks has_chunks) as (first & second & third & ->).
  pose proof (have_digits 0 ltac:(lia)) as first_length. pose proof (have_digits 1 ltac:(lia)) as second_length.
  pose proof (have_digits 2 ltac:(lia)) as third_length.
  change (Zlength first = digit_places) in first_length. change (Zlength second = digit_places) in second_length.
  change (Zlength third = digit_places) in third_length.
  cbn [sum_with_chunks chunks_done]. rewrite !digit_at_place by lia. reflexivity.
Qed.

Lemma zero_past_the_end : forall digit_count digits place, ends_at digit_count digits -> Zlength digits = digit_places ->
  0 <= digit_count <= place -> place < digit_places -> nth (Z.to_nat place) digits 0 = 0.
Proof.
  intros digit_count digits place ends has_length is_past is_place. rewrite digit_at_place by lia.
  unfold ends_at in ends. rewrite Forall_Znth in ends. specialize (ends (place - digit_count)).
  rewrite Zlength_sublist, Znth_sublist in ends by lia. rewrite Z.sub_add in ends. apply ends. lia.
Qed.

(* Nothing is added before the highest digit that is not zero. *)
Lemma sum_before_the_digits : forall multiples digit_count tables plan has_every_case steps,
  plan_fits multiples digit_count tables plan -> Z.of_nat steps <= digit_places - digit_count ->
  sum_after has_every_case plan steps = None.
Proof.
  intros multiples digit_count tables plan has_every_case steps
    (_ & _ & _ & [digits_length _] & chunks_length & chunks_fit & count_fits & digits_end & chunks_end).
  induction steps as [| steps is_nothing]; intros is_before; [reflexivity |].
  cbn [sum_after]. rewrite is_nothing by lia. unfold sum_at_place. cbn [doubled_sum option_map].
  rewrite (zero_past_the_end digit_count) by (assumption || lia). cbn [sum_with_multiple Z.eqb].
  destruct (three_elements _ _ chunks_length) as (first & second & third & chunks_are).
  assert (all_end : Forall (fun chunk => ends_at digit_count chunk /\ Zlength chunk = digit_places) (plan_chunk_digits plan)).
  { rewrite chunks_are in *. inversion chunks_end as [| ? ? first_ends others_end]; subst.
    inversion others_end as [| ? ? second_ends last_ends]; subst. inversion last_ends as [| ? ? third_ends _]; subst.
    repeat constructor; try assumption;
      [exact (proj1 (chunks_fit 0 ltac:(lia))) | exact (proj1 (chunks_fit 1 ltac:(lia))) | exact (proj1 (chunks_fit 2 ltac:(lia)))]. }
  generalize dependent (plan_tables plan). intros some_tables.
  clear - all_end is_before count_fits. revert some_tables.
  induction all_end as [| chunk others [ends has_length] others_end they_add_nothing]; intros [| table other_tables];
    try reflexivity.
  cbn [sum_with_chunks]. rewrite (zero_past_the_end digit_count) by (assumption || lia). apply they_add_nothing.
Qed.

(* The sum of a run is a variable of the C: its point, its mark, and four bytes that nothing reads. *)
Lemma empty_sum_is_its_parts : forall sh address,
  data_at_ sh sum_type address
  = (data_at_ sh jacobian_type (point_of_sum_at address) *
     (field_at sh sum_type (DOT _is_started) Vundef address * spacer sh 220 224 address))%logic.
Proof.
  intros. change (data_at_ sh sum_type address) with (data_at sh sum_type (empty_jacobian, Vundef) address).
  unfold empty_jacobian. unfold_data_at (data_at sh sum_type _ address).
  rewrite (field_at_data_at sh sum_type (DOT _point)). reflexivity.
Qed.

Lemma body_plan_run : semax_body Vprog Gprog f_p521_plan_run plan_run_spec.
Proof.
  start_function. rename H into fits.
  pose proof fits as (multiples_hold & has_multiples & tables_are & [digits_length digits_fit_all] & chunks_length &
                      chunks_fit & count_fits & digits_end & chunks_end).
  set (digits := plan_digits plan_numbers) in *. set (chunks := plan_chunk_digits plan_numbers) in *.
  fold sum_type. rewrite empty_sum_is_its_parts. unfold point_constants. Intros.
  assert_PROP (field_compatible sum_type (DOT _point) v_sum) as point_is_there by entailer!.
  forward_call (point_of_sum_at v_sum, Tsh, gv).
  { entailer!. rewrite field_compatible_field_address by assumption. reflexivity. }
  forward.
  gather_SEP (field_constant gv _P521_FIELD_ZERO _) (field_constant gv _P521_FIELD_ONE _).
  replace_SEP 0 (point_constants gv) by (unfold point_constants; entailer!).
  gather_SEP (data_at Tsh jacobian_type _ (point_of_sum_at v_sum)) (field_at Tsh sum_type _ _ v_sum) (spacer Tsh 220 224 v_sum).
  replace_SEP 0 (sum_at Tsh (one_limbs, one_limbs, zero_limbs) None v_sum)
    by (rewrite sum_is_its_parts; unfold started_at; entailer!).
  forward.
  set (done := fun place : Z => sum_after has_every_case plan_numbers (Z.to_nat (digit_places - place))).
  forward_loop (EX place : Z, EX limbs : jacobian_limbs,
    PROP (0 <= place <= digit_count; sum_holds limbs (done place))
    LOCAL (temp _position (Vlong (Int64.repr place)); lvar _sum sum_type v_sum; gvars gv; temp _result result; temp _plan plan;
           temp _mode (answer has_every_case))
    SEP (sum_at Tsh limbs (done place) v_sum; point_constants gv; data_at_ result_share jacobian_type result;
         data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan; tables_at gv tables))%assert
    break: (EX limbs : jacobian_limbs,
    PROP (sum_holds limbs (done 0))
    LOCAL (lvar _sum sum_type v_sum; gvars gv; temp _result result; temp _plan plan; temp _mode (answer has_every_case))
    SEP (sum_at Tsh limbs (done 0) v_sum; point_constants gv; data_at_ result_share jacobian_type result;
         data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan; tables_at gv tables))%assert.
  - Exists digit_count (one_limbs, one_limbs, zero_limbs).
    assert (is_nothing : done digit_count = None)
      by (apply (sum_before_the_digits multiples digit_count tables); [exact fits | lia]).
    rewrite is_nothing. entailer!.
  - Intros place limbs. rename H into is_place. rename H0 into limbs_hold.
    forward. forward.
    assert (place_fits : 0 <= place <= 257) by (unfold digit_places in *; lia).
    forward_if (0 < place).
    { forward. entailer!. rewrite !Int64.unsigned_repr in H by rep_lia. lia. }
    { forward. rewrite !Int64.unsigned_repr in H by rep_lia. assert (place = 0) as -> by lia. Exists limbs. entailer!. }
    Intros. rename H into is_not_done.
    replace (Int64.sub (Int64.repr place) (Int64.repr (Int.signed (Int.repr 1)))) with (Int64.repr (place - 1))
      by (rewrite Int.signed_repr by rep_lia; now rewrite sub64_repr).
    set (before := place - 1) in *. assert (before_fits : 0 <= before < 257) by (unfold before; lia).
    assert (next_step : done before = sum_at_place has_every_case plan_numbers before (done place)).
    { unfold done. replace (Z.to_nat (digit_places - before)) with (S (Z.to_nat (digit_places - place)))
        by (unfold before, digit_places in *; lia).
      cbn [sum_after]. f_equal. unfold before, digit_places in *. lia. }
    set (digit := Znth before digits) in *.
    assert (digit_fits : is_small_digit digit /\ 0 <= odd_multiple_index digit < 8).
    { rewrite Forall_Znth in digits_fit_all. apply digits_fit_all. unfold digit_places in *. lia. }
    destruct digit_fits as [is_small is_index].
    pose proof is_small as in_range. unfold is_small_digit in in_range. change (2 ^ 15) with 32768 in in_range.
    forward_call (v_sum, Tsh, limbs, done place).
    Intros twice_limbs. rename H into twice_holds.
    assert (digit_read : forall no_digit : val, @Znth val no_digit before (digit_values digits) = Vint (Int.repr digit)).
    { intros no_digit. unfold digit_values, digit. unfold digit_places in *.
      rewrite (Znth_any_default val no_digit (Vint (Int.repr 0))) by (rewrite Zlength_map; lia).
      apply (Znth_map before (fun digit => Vint (Int.repr digit)) digits). lia. }
    forward.
    { entailer!. unfold plan_words. rewrite digit_read. simpl. change (two_p (16 - 1)) with 32768.
      rewrite Int.signed_repr by rep_lia. lia. }
    unfold plan_words at 1. rewrite digit_read.
    assert_PROP (field_compatible plan_type (DOT _point_table) plan) as multiples_are_there by entailer!.
    unfold plan_words. rewrite plan_is_its_parts. Intros.
    forward_call (v_sum, multiples_address plan, Tsh, plan_share, twice_limbs, doubled_sum (done place), multiples,
                  plan_multiples plan_numbers, digit, has_every_case, gv).
    { entailer!. rewrite field_compatible_field_address by exact multiples_are_there. simpl.
      rewrite digit_kept_by_cast by exact is_small. reflexivity. }
    Intros first_limbs. rename H into first_holds.
    set (first_sum := sum_with_multiple has_every_case (plan_multiples plan_numbers) (doubled_sum (done place)) digit) in *.
    gather_SEP (data_at plan_share multiples_type _ _) (data_at plan_share digits_type _ _) (rows_at _ _ _)
               (field_at plan_share plan_type (DOT _digit_count) _ _).
    replace_SEP 0 (data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan)
      by (unfold plan_words; rewrite plan_is_its_parts; entailer!).
    forward_for_simple_bound 3 (EX chunk : Z, EX chunk_sum : jacobian_limbs,
      PROP (sum_holds chunk_sum (chunks_done has_every_case (plan_tables plan_numbers) chunks before first_sum (Z.to_nat chunk)))
      LOCAL (temp _position (Vlong (Int64.repr before)); lvar _sum sum_type v_sum; gvars gv; temp _result result;
             temp _plan plan; temp _mode (answer has_every_case))
      SEP (data_at plan_share plan_type (plan_words multiples digits chunks digit_count) plan;
           sum_at Tsh chunk_sum
             (chunks_done has_every_case (plan_tables plan_numbers) chunks before first_sum (Z.to_nat chunk)) v_sum;
           point_constants gv; data_at_ result_share jacobian_type result; tables_at gv tables))%assert.
    { Exists first_limbs. entailer!. }
    { Intros. rename H0 into chunk_holds. rename H into is_chunk.
      forward_call (plan, v_sum, plan_share, Tsh, multiples, digits, chunks, digit_count, chunk_sum,
                    chunks_done has_every_case (plan_tables plan_numbers) chunks before first_sum (Z.to_nat i), tables,
                    plan_tables plan_numbers, i, before, has_every_case, gv).
      Intros next_limbs. Exists next_limbs.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. cbn [chunks_done]. rewrite Z2Nat.id by lia. entailer!. }
    Intros last_limbs. rename H into last_holds. Exists before last_limbs.
    assert (is_next : done before = chunks_done has_every_case (plan_tables plan_numbers) chunks before first_sum (Z.to_nat 3)).
    { rewrite next_step. unfold sum_at_place. fold digits chunks. rewrite digit_at_place by (unfold digit_places in *; lia).
      fold digit first_sum. apply every_chunk_done; [| exact chunks_length | lia | | exact (proj2 before_fits)].
      - destruct tables_are as (_ & _ & _ & all_hold). rewrite Zlength_correct, <- (Forall2_length all_hold). reflexivity.
      - intros chunk is_chunk. exact (proj1 (chunks_fit chunk is_chunk)). }
    rewrite is_next. entailer!.
  - Intros limbs. rename H into limbs_hold.
    rewrite sum_is_its_parts. unfold started_at. Intros.
    assert (point_holds : jacobian_holds limbs (point_of_sum (done 0))).
    { destruct (done 0) as [numbers |]; cbn [sum_holds point_of_sum] in *; [exact limbs_hold |].
      subst limbs. exact (conj one_holds (conj one_holds zero_holds)). }
    forward_call (operand_apart Tsh, result, point_of_sum_at v_sum, result_share, limbs, point_of_sum (done 0)).
    { entailer!. rewrite field_compatible_field_address by exact point_is_there. reflexivity. }
    { cbn [value_before]. cancel. }
    { cbn [placed_alone]. auto. }
    cbn [kept_value]. Exists limbs.
    replace (run_of has_every_case plan_numbers) with (point_of_sum (done 0)) by reflexivity.
    entailer!. fold sum_type. rewrite empty_sum_is_its_parts. cancel.
Qed.

(* ---- s G - e P ---- *)

(* The plan that `p521_plan_init` writes is one that a run can follow. *)
Lemma digits_of_window_fit : forall window value, 5 <= window <= 10 ->
  digits_fit (2 ^ (window - 2)) (signed_digits window value 256).
Proof.
  intros window value is_window. split; [rewrite Zlength_correct, length_signed_digits; reflexivity |].
  eapply Forall_impl; [| exact (signed_digits_fit window value 256 ltac:(lia))].
  intros digit [is_small is_index]. split; [| exact is_index]. unfold is_small_digit.
  pose proof (Z.pow_le_mono_r 2 (window - 1) 15 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma plan_of_fits : forall multiples digit_count tables table_numbers generator_value point_value point,
  Forall2 jacobian_holds multiples (odd_multiples (affine_opposite point)) -> tables_hold tables table_numbers ->
  0 <= digit_count <= digit_places -> ends_at digit_count (point_digits point_value) ->
  Forall (ends_at digit_count) (map (chunk_digits generator_value) [0; 1; 2]) ->
  plan_fits multiples digit_count tables (plan_of table_numbers generator_value point_value point).
Proof.
  intros multiples digit_count tables table_numbers generator_value point_value point multiples_hold tables_are count_fits
    digits_end chunks_end.
  unfold plan_fits, plan_of. cbn [plan_multiples plan_digits plan_chunk_digits plan_tables].
  split; [exact multiples_hold |]. split; [rewrite Zlength_correct, (Forall2_length multiples_hold); reflexivity |].
  split; [exact tables_are |]. split; [exact (digits_of_window_fit 5 point_value ltac:(lia)) |]. split; [reflexivity |].
  split; [| split; [exact count_fits | split; [exact digits_end | exact chunks_end]]].
  intros chunk is_chunk. assert (chunk = 0 \/ chunk = 1 \/ chunk = 2) as [-> | [-> | ->]] by lia.
  - exact (digits_of_window_fit 10 (chunk_of generator_value 0) ltac:(lia)).
  - exact (digits_of_window_fit 10 (chunk_of generator_value 1) ltac:(lia)).
  - exact (digits_of_window_fit 5 (chunk_of generator_value 2) ltac:(lia)).
Qed.

Lemma body_generator_minus_point :
  semax_body Vprog Gprog f_p521_generator_minus_point generator_minus_point_spec.
Proof.
  start_function. rename H into generator_fits. rename H0 into point_fits. rename H1 into point_holds. rename H2 into tables_are.
  fold plan_type.
  forward_call (v_plan, generator_scalar, point_scalar, point, Tsh, generator_share, scalar_share, point_share,
                generator_value, point_value, limbs, numbers, gv).
  Intros written. destruct written as [multiples digit_count]. cbn [fst snd] in *.
  pose proof (plan_of_fits multiples digit_count tables table_numbers generator_value point_value numbers H tables_are H0 H1 H2)
    as fits. clear H H0 H1 H2.
  set (plan_numbers := plan_of table_numbers generator_value point_value numbers) in *.
  change (point_digits point_value) with (plan_digits plan_numbers).
  change (map (chunk_digits generator_value) [0; 1; 2]) with (plan_chunk_digits plan_numbers).
  forward_call (result, v_plan, result_share, Tsh, multiples, digit_count, tables, plan_numbers, false, gv).
  Intros fast_limbs. rename H into fast_holds.
  forward_call (result, result_share, fast_limbs, run_of false plan_numbers).
  assert (is_result : generator_minus_point table_numbers generator_value point_value numbers
    = if is_infinity (run_of false plan_numbers) then run_of true plan_numbers else run_of false plan_numbers) by reflexivity.
  destruct (is_infinity (run_of false plan_numbers)).
  - forward_if; [| no_such_case].
    forward_call (result, v_plan, result_share, Tsh, multiples, digit_count, tables, plan_numbers, true, gv).
    Intros whole_limbs. Exists whole_limbs. rewrite is_result. entailer!.
  - forward_if; [no_such_case |]. forward. Exists fast_limbs. rewrite is_result. entailer!.
Qed.
