(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Keccak-f[1600] of src/keccak.h: the rotation, theta, rho and pi, chi, and the 24 rounds. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import SpecificationShake SpongeBytes Program Specs KeccakValues KeccakSteps.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Nat.modulo : simpl never.
Local Arguments Nat.div : simpl never.

(* The lanes of theta half done are read by their lemmas, never by computing their 25 cases. *)
Local Opaque theta_partial.

Lemma body_rotate_left : semax_body Vprog Gprog f_p521_rotate_left rotate_left_spec.
Proof.
  start_function.
  rename H into lane_fits, H0 into rotation_fits.
  assert (complement_fits : 0 <= (64 - rotation) mod 64 < 64) by (apply Z.mod_pos_bound; lia).
  forward.
  forward.
  - entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia.
  - entailer!. f_equal. try rewrite Int.unsigned_repr by rep_lia.
    rewrite shl64_lanes, shru64_lanes, or64_lanes by assumption.
    unfold rotate_left. replace (Z.of_nat (Z.to_nat rotation mod 64)) with rotation
      by (rewrite Nat.mod_small, Z2Nat.id by lia; reflexivity).
    rewrite <- repr64_mod. symmetry. rewrite <- repr64_mod. symmetry. f_equal.
    rewrite !lor_mod_lane, Z.mod_mod by (unfold lane_modulus; lia).
    destruct (Z.eq_dec rotation 0) as [is_zero | is_positive].
    + subst rotation. rewrite Z.mod_same by lia. rewrite Z.shiftl_0_r, Z.shiftr_0_r, Z.lor_diag.
      rewrite Z.shiftr_div_pow2, Z.div_small by (unfold fits_lane, lane_modulus in lane_fits; lia).
      now rewrite Zmod_0_l, Z.lor_0_r.
    + now rewrite (Z.mod_small (64 - rotation) 64) by lia.
Qed.

Lemma body_keccak_theta : semax_body Vprog Gprog f_p521_keccak_theta keccak_theta_spec.
Proof.
  start_function.
  rename SH into state_writable, SH0 into parities_writable, H into are_lanes.
  pose proof are_lanes as [has_25 all_fit].
  forward_for_simple_bound 5 (EX column : Z,
    PROP ()
    LOCAL (temp _state state; temp _column_parities parities)
    SEP (data_at state_share (tarray tulong 25) (words lanes) state;
         data_at parities_share (tarray tulong 5) (parities_upto lanes column ++ Zrepeat Vundef (5 - column))
           parities))%assert.
  - entailer!.
  - load_word. load_word. load_word. load_word. load_word.
    forward.
    entailer!. apply derives_refl'. f_equal.
    rewrite !Znth_words by lia. simpl force_val. rewrite !xor64_repr, <- column_parity_Znth by lia.
    pose proof (parities_upto_Zlength lanes i ltac:(lia)).
    rewrite parities_upto_next by lia. list_solve.
  - forward_for_simple_bound 5 (EX column : Z,
      PROP ()
      LOCAL (temp _state state; temp _column_parities parities)
      SEP (data_at state_share (tarray tulong 25) (words (theta_partial lanes column 0)) state;
           data_at parities_share (tarray tulong 5) (parities_upto lanes 5) parities))%assert.
    + entailer!. rewrite theta_partial_start by exact has_25. apply derives_refl.
    + assert (left_place : 0 <= (i + 5 - 1) mod 5 < 5) by (apply Z.mod_pos_bound; lia).
      assert (right_place : 0 <= (i + 1) mod 5 < 5) by (apply Z.mod_pos_bound; lia).
      forward. { entailer!. rewrite parities_upto_Znth by lia. exact I. }
      forward. { entailer!. rewrite parities_upto_Znth by lia. exact I. }
      rewrite !parities_upto_Znth by lia.
      forward_call (column_parity lanes (Z.to_nat ((i + 1) mod 5)), 1).
      { apply column_parity_fits. exact are_lanes. }
      forward.
      rewrite correction_value by lia.
      forward_for_simple_bound 5 (EX row : Z,
        PROP ()
        LOCAL (temp _correction (Vlong (Int64.repr (theta_correction lanes (Z.to_nat i))));
               temp _column__1 (Vint (Int.repr i)); temp _state state; temp _column_parities parities)
        SEP (data_at state_share (tarray tulong 25) (words (theta_partial lanes i row)) state;
             data_at parities_share (tarray tulong 5) (parities_upto lanes 5) parities))%assert.
      * entailer!.
      * forward. { rewrite Znth_words by (rewrite theta_partial_Zlength; lia). entailer!. }
        rewrite Znth_words, theta_partial_unchanged by (rewrite ?theta_partial_Zlength; lia).
        forward.
        entailer!. apply derives_refl'. f_equal.
        simpl force_val. rewrite xor64_repr, <- theta_lane_of_column by lia.
        rewrite words_upd, theta_partial_next_row by lia. reflexivity.
      * entailer!. rewrite theta_partial_next_column by lia. apply derives_refl.
    + rewrite theta_partial_end by exact has_25. entailer!.
Qed.

Local Opaque moved_partial.

(* The offset the library reads for a lane, as the specification computes it. *)
Lemma rho_offset_table_Znth (place : Z) :
  0 <= place < 25 ->
  Znth place rho_offset_table = Vint (Int.repr (Z.of_nat (rho_offset (Z.to_nat place mod 5) (Z.to_nat place / 5) mod 64))).
Proof.
  intros is_place. unfold rho_offset_table.
  rewrite Znth_map by (rewrite Zlength_correct, length_seq; lia).
  replace (Znth place (seq 0 25)) with (Z.to_nat place); [reflexivity |].
  unfold Znth. destruct (Z_lt_dec place 0); [lia |]. rewrite seq_nth by lia. reflexivity.
Qed.

Lemma rho_offset_fits (place : Z) :
  0 <= Z.of_nat (rho_offset (Z.to_nat place mod 5) (Z.to_nat place / 5) mod 64) < 64.
Proof. pose proof (Nat.mod_upper_bound (rho_offset (Z.to_nat place mod 5) (Z.to_nat place / 5)) 64). lia. Qed.

(* The place where the library writes a lane, computed on words of 32 bits. *)
Lemma destination_int (column row : Z) :
  0 <= column < 5 -> 0 <= row < 5 ->
  Int.add (Int.repr row) (Int.mul (Int.repr 5) (Int.modu (Int.add (Int.mul (Int.repr 2) (Int.repr column))
    (Int.mul (Int.repr 3) (Int.repr row))) (Int.repr 5))) = Int.repr (moved_place (column + 5 * row)).
Proof.
  intros is_column is_row. rewrite !mul_repr, add_repr. unfold Int.modu.
  rewrite !Int.unsigned_repr by rep_lia.
  rewrite mul_repr, add_repr, destination_value by lia. reflexivity.
Qed.

Lemma body_keccak_rho_pi : semax_body Vprog Gprog f_p521_keccak_rho_pi keccak_rho_pi_spec.
Proof.
  start_function.
  rename SH into moved_writable, SH0 into state_readable, H into are_lanes.
  pose proof are_lanes as [has_25 all_fit].
  unfold rho_offsets_at.
  forward_for_simple_bound 5 (EX column : Z,
    PROP ()
    LOCAL (temp _moved_lanes moved; temp _state state; gvars gv)
    SEP (data_at moved_share (tarray tulong 25) (moved_partial lanes column 0) moved;
         data_at state_share (tarray tulong 25) (words lanes) state;
         data_at Ers (tarray tuint 25) rho_offset_table (gv _P521_KECCAK_RHO_OFFSETS)))%assert.
  - entailer!.
  - forward_for_simple_bound 5 (EX row : Z,
      PROP ()
      LOCAL (temp _column (Vint (Int.repr i)); temp _moved_lanes moved; temp _state state; gvars gv)
      SEP (data_at moved_share (tarray tulong 25) (moved_partial lanes i row) moved;
           data_at state_share (tarray tulong 25) (words lanes) state;
           data_at Ers (tarray tuint 25) rho_offset_table (gv _P521_KECCAK_RHO_OFFSETS)))%assert.
    + entailer!.
    + forward. forward.
      load_word.
      forward. { rewrite rho_offset_table_Znth by lia. entailer!. }
      rewrite rho_offset_table_Znth, Znth_words by lia.
      forward_call (Znth (i + 5 * i0) lanes, Z.of_nat (rho_offset (Z.to_nat (i + 5 * i0) mod 5) (Z.to_nat (i + 5 * i0) / 5) mod 64)).
      { split; [apply (proj1 (Forall_Znth _ _) all_fit); lia | apply rho_offset_fits]. }
      rewrite destination_int by lia.
      pose proof (moved_place_bound (i + 5 * i0) ltac:(lia)).
      forward.
      rewrite Nat2Z.id, rotate_left_offset_mod, <- pi_rho_moved_place, moved_partial_next_row by lia.
      entailer!.
    + entailer!. rewrite moved_partial_next_column by lia. apply derives_refl.
  - rewrite moved_partial_end. entailer!.
Qed.

Local Opaque chi_partial.

(* The rounds are read by their lemmas: computing 24 rounds on symbols would never end. *)
Local Opaque rounds_done keccak_f.

Lemma body_keccak_chi : semax_body Vprog Gprog f_p521_keccak_chi keccak_chi_spec.
Proof.
  start_function.
  rename SH into state_writable, SH0 into moved_readable, H into are_lanes.
  pose proof are_lanes as [has_25 all_fit].
  assert_PROP (field_compatible (tarray tulong 25) [] moved) as moved_compatible by entailer!.
  forward_for_simple_bound 5 (EX row : Z,
    PROP ()
    LOCAL (temp _state state; temp _moved_lanes moved)
    SEP (data_at state_share (tarray tulong 25) (chi_partial lanes row 0) state;
         data_at moved_share (tarray tulong 25) (words lanes) moved))%assert.
  - entailer!.
  - forward.
    assert (row_address : force_val (sem_binary_operation' Oadd (tptr tulong) tuint moved
        (eval_binop Omul tuint tuint (Vint (Int.repr 5)) (Vint (Int.repr i)))) =
        field_address0 (tarray tulong 25) [ArraySubsc (5 * i)] moved).
    { rewrite field_address0_offset by auto with field_compatible.
      assert (moved_is_pointer : isptr moved) by auto with field_compatible.
      destruct moved; try contradiction. simpl. f_equal. f_equal.
      rewrite mul_repr. unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by rep_lia.
      rewrite ptrofs_mul_repr. f_equal; try lia. }
    rewrite row_address.
    assert (has_25_words : Zlength (words lanes) = 25) by (unfold words; rewrite Zlength_map; exact has_25).
    assert (has_25_values : @Zlength (reptype tulong) (words lanes) = 25) by exact has_25_words.
    rewrite (split3_data_at_Tarray moved_share tulong 25 (5 * i) (5 * i + 5) (words lanes) (words lanes)
      (sublist 0 (5 * i) (words lanes)) (sublist (5 * i) (5 * i + 5) (words lanes))
      (sublist (5 * i + 5) 25 (words lanes)) moved);
      [| solve [simpl; auto] | lia | lia | rewrite sublist_same by lia; reflexivity
       | reflexivity | reflexivity | reflexivity].
    replace (5 * i + 5 - 5 * i) with 5 by lia.
    forward_for_simple_bound 5 (EX column : Z,
      PROP ()
      LOCAL (temp _row_lanes (field_address0 (tarray tulong 25) [ArraySubsc (5 * i)] moved);
             temp _row (Vint (Int.repr i)); temp _state state; temp _moved_lanes moved)
      SEP (data_at state_share (tarray tulong 25) (chi_partial lanes i column) state;
           data_at moved_share (tarray tulong (5 * i)) (sublist 0 (5 * i) (words lanes)) moved;
           data_at moved_share (tarray tulong 5) (sublist (5 * i) (5 * i + 5) (words lanes))
             (field_address0 (tarray tulong 25) [ArraySubsc (5 * i)] moved);
           data_at moved_share (tarray tulong (25 - (5 * i + 5))) (sublist (5 * i + 5) 25 (words lanes))
             (field_address0 (tarray tulong 25) [ArraySubsc (5 * i + 5)] moved)))%assert.
    + entailer!.
    + assert (next_place : 0 <= (i0 + 1) mod 5 < 5) by (apply Z.mod_pos_bound; lia).
      assert (after_next_place : 0 <= (i0 + 2) mod 5 < 5) by (apply Z.mod_pos_bound; lia).
      forward. { entailer!. rewrite Znth_sublist, Znth_words by lia. exact I. }
      forward. { entailer!. rewrite Znth_sublist, Znth_words by lia. exact I. }
      forward. { entailer!. rewrite Znth_sublist, Znth_words by lia. exact I. }
      rewrite !Znth_sublist, !Znth_words by lia.
      forward.
      rewrite not64_repr, and64_lanes, xor64_repr, <- chi_lane_of_row, chi_partial_next_column by lia.
      entailer!.
    + rewrite chi_partial_next_row by lia.
      rewrite (split3_data_at_Tarray moved_share tulong 25 (5 * i) (5 * i + 5) (words lanes) (words lanes)
        (sublist 0 (5 * i) (words lanes)) (sublist (5 * i) (5 * i + 5) (words lanes))
        (sublist (5 * i + 5) 25 (words lanes)) moved);
        [| solve [simpl; auto] | lia | lia | rewrite sublist_same by lia; reflexivity
         | reflexivity | reflexivity | reflexivity].
      replace (5 * i + 5 - 5 * i) with 5 by lia.
      entailer!.
  - rewrite chi_partial_end. entailer!.
Qed.

(* ---- The 24 rounds ---- *)

Definition keccak_workspace_type : type := Tstruct _p521_keccak_workspace noattr.

(* The workspace of a permutation: the parities of the columns, then the moved lanes. *)
Lemma workspace_is_its_fields (sh : share) (workspace : val) :
  data_at_ sh keccak_workspace_type workspace =
  (field_at_ sh keccak_workspace_type (DOT _column_parities) workspace *
   field_at_ sh keccak_workspace_type (DOT _moved_lanes) workspace)%logic.
Proof.
  unfold data_at_ at 1, field_at_ at 1. unfold_field_at 1%nat.
  unfold field_at_. apply pred_ext; cancel.
Qed.

Lemma fields_are_the_workspace (sh : share) (workspace : val) :
  (data_at_ sh (tarray tulong 5) (field_address keccak_workspace_type (DOT _column_parities) workspace) *
   data_at_ sh (tarray tulong 25) (field_address keccak_workspace_type (DOT _moved_lanes) workspace)
  |-- data_at_ sh keccak_workspace_type workspace)%logic.
Proof.
  rewrite workspace_is_its_fields, !field_at__data_at_. simpl nested_field_type. cancel.
Qed.

Lemma round_constant_table_Znth (round : Z) :
  0 <= round < 24 -> Znth round round_constant_table = Vlong (Int64.repr (round_constant (Z.to_nat round))).
Proof.
  intros is_round. unfold round_constant_table.
  rewrite Znth_map by (rewrite Zlength_correct, length_seq; lia).
  replace (Znth round (seq 0 24)) with (Z.to_nat round); [reflexivity |].
  unfold Znth. destruct (Z_lt_dec round 0); [lia |]. rewrite seq_nth by lia. reflexivity.
Qed.

Lemma body_keccak_permute : semax_body Vprog Gprog f_p521_keccak_permute keccak_permute_spec.
Proof.
  start_function.
  rename SH into state_writable, H into are_lanes.
  unfold keccak_tables. Intros.
  change (data_at_ Tsh (Tstruct _p521_keccak_workspace noattr) v_workspace)
    with (data_at_ Tsh keccak_workspace_type v_workspace).
  assert_PROP (field_compatible keccak_workspace_type [] v_workspace) as workspace_compatible by entailer!.
  rewrite workspace_is_its_fields.
  assert_PROP (field_compatible keccak_workspace_type (DOT _column_parities) v_workspace /\
               field_compatible keccak_workspace_type (DOT _moved_lanes) v_workspace) as fields_compatible
    by entailer!.
  destruct fields_compatible as [parities_compatible moved_compatible].
  rewrite !field_at__data_at_. simpl nested_field_type.
  forward_for_simple_bound 24 (EX round : Z,
    PROP ()
    LOCAL (temp _state state; lvar _workspace keccak_workspace_type v_workspace; gvars gv)
    SEP (data_at sh (tarray tulong 25) (words (rounds_done lanes round)) state;
         data_at_ Tsh (tarray tulong 5) (field_address keccak_workspace_type (DOT _column_parities) v_workspace);
         data_at_ Tsh (tarray tulong 25) (field_address keccak_workspace_type (DOT _moved_lanes) v_workspace);
         rho_offsets_at gv;
         data_at Ers (tarray tulong 24) round_constant_table (gv _P521_KECCAK_ROUND_CONSTANTS)))%assert.
  - entailer!.
  - pose proof (rounds_done_fit lanes i are_lanes) as done_fit.
    forward_call (state, field_address keccak_workspace_type (DOT _column_parities) v_workspace, sh, Tsh,
      rounds_done lanes i).
    all: try field_argument.
    forward_call (field_address keccak_workspace_type (DOT _moved_lanes) v_workspace, state, Tsh, sh,
      theta (rounds_done lanes i), gv).
    all: try field_argument.
    { apply theta_fits. exact done_fit. }
    forward_call (state, field_address keccak_workspace_type (DOT _moved_lanes) v_workspace, sh, Tsh,
      pi (rho (theta (rounds_done lanes i)))).
    all: try field_argument.
    { apply pi_fits, rho_fits, theta_fits. exact done_fit. }
    pose proof (chi_fits _ (pi_fits _ (rho_fits _ (theta_fits _ done_fit)))) as [chi_25 _].
    forward.
    forward; try (entailer!; rewrite round_constant_table_Znth by lia; exact I).
    rewrite Znth_words, round_constant_table_Znth by lia.
    forward.
    rewrite xor64_repr, words_upd, <- iota_upd by exact chi_25.
    replace (iota (chi (pi (rho (theta (rounds_done lanes i))))) (Z.to_nat i)) with (rounds_done lanes (i + 1))
      by (rewrite rounds_done_next by lia; reflexivity).
    sep_apply (data_at_data_at_ Tsh (tarray tulong 25) (words (pi (rho (theta (rounds_done lanes i)))))
      (field_address keccak_workspace_type (DOT _moved_lanes) v_workspace)).
    entailer!.
  - rewrite rounds_done_all.
    sep_apply (fields_are_the_workspace Tsh v_workspace).
    rewrite data_at__memory_block. Intros.
    forward_call (v_workspace, Tsh, sizeof keccak_workspace_type).
    sep_apply (data_at_memory_block Tsh (tarray tuchar (sizeof keccak_workspace_type))
      (Zrepeat (Vint Int.zero) (sizeof keccak_workspace_type)) v_workspace).
    change (sizeof (tarray tuchar (sizeof keccak_workspace_type))) with (sizeof keccak_workspace_type).
    rewrite memory_block_data_at_ by assumption.
    unfold keccak_tables. entailer!.
Qed.
