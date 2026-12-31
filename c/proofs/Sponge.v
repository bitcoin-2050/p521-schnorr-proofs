(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The sponge of SHAKE256 in src/keccak.h: a byte XORed into the state, a byte read from it, the sponge made
   empty, absorbing bytes and squeezing the output. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import SpecificationShake SpongeBytes Program Specs KeccakValues KeccakSteps
  SpongeValues.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Nat.modulo : simpl never.
Local Arguments Nat.div : simpl never.

(* The lane and the place in it of a byte of the state, on words of 64 bits. *)
Lemma lane_of_position (position : Z) :
  0 <= position < 200 -> Z.of_nat (Z.to_nat position / 8) = position / 8.
Proof. intros is_position. rewrite Nat2Z.inj_div, Z2Nat.id by lia. reflexivity. Qed.

Lemma shift_of_position (position : Z) :
  0 <= position < 200 -> Z.of_nat (Z.to_nat position mod 8) = position mod 8.
Proof. intros is_position. rewrite Nat2Z.inj_mod, Z2Nat.id by lia. reflexivity. Qed.

(* The shift of a byte in its lane, as the library computes it. *)
Lemma shift_bits_value (position : Z) :
  0 <= position < 200 ->
  Int64.unsigned (Int64.mul (Int64.repr (Int.unsigned (Int.repr 8)))
    (Int64.modu (Int64.repr position) (Int64.repr (Int.unsigned (Int.repr 8))))) = 8 * (position mod 8).
Proof.
  intros is_position. assert (0 <= position mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  rewrite Int.unsigned_repr by rep_lia. unfold Int64.mul, Int64.modu.
  rewrite (Int64.unsigned_repr 8), (Int64.unsigned_repr position) by rep_lia.
  rewrite (Int64.unsigned_repr (position mod 8)) by rep_lia.
  rewrite Int64.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma body_keccak_xor_byte : semax_body Vprog Gprog f_p521_keccak_xor_byte keccak_xor_byte_spec.
Proof.
  start_function.
  rename SH into state_writable, H into are_lanes, H0 into position_fits, H1 into byte_fits.
  pose proof are_lanes as [has_25 all_fit].
  unfold shake_rate_bytes in position_fits.
  assert (lane_place : 0 <= position / 8 < 25) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  (* On some systems the translation first casts the byte to itself (CompCert on Linux): it is the same byte. *)
  lazymatch goal with
  | |- semax _ _ (Ssequence (Sset _byte (Ecast _ tuchar)) _) _ =>
      forward; rewrite (zero_ext_inrange 8 (Int.repr byte))
        by (unfold fits_byte in byte_fits; change (2 ^ 8) with 256 in byte_fits;
            rewrite Int.unsigned_repr by rep_lia; change (two_p 8) with 256; lia)
  | |- _ => idtac
  end.
  forward.
  rewrite shift_bits_value by lia.
  forward. { entailer!. rewrite Znth_words by lia. exact I. }
  rewrite Znth_words by lia.
  assert (shift_fits : 0 <= position mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  unfold fits_byte in byte_fits.
  forward.
  { entailer!. try rewrite Int.unsigned_repr by rep_lia. change (Int.unsigned Int64.iwordsize') with 64. lia. }
  rewrite (Int.unsigned_repr byte), (Int.unsigned_repr (8 * (position mod 8))) by rep_lia.
  rewrite shl64_lanes, xor64_repr by lia.
  rewrite xor_byte_upd by lia.
  rewrite <- words_upd, lane_of_position, shift_of_position by lia.
  replace (Z.lxor (Znth (position / 8) lanes) (Z.shiftl (byte mod lane_modulus) (8 * (position mod 8)) mod lane_modulus))
    with (Z.lxor (Znth (position / 8) lanes) (Z.shiftl byte (8 * (position mod 8))) mod lane_modulus).
  - rewrite repr64_mod. entailer!.
  - rewrite lxor_mod_lane, (Z.mod_small byte) by (unfold lane_modulus; lia).
    f_equal. apply fits_lane_mod. apply (proj1 (Forall_Znth _ _) all_fit). lia.
Qed.

Lemma body_keccak_byte : semax_body Vprog Gprog f_p521_keccak_byte keccak_byte_spec.
Proof.
  start_function.
  rename SH into state_readable, H into are_lanes, H0 into position_fits.
  pose proof are_lanes as [has_25 all_fit].
  unfold shake_rate_bytes in position_fits.
  assert (lane_place : 0 <= position / 8 < 25) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (shift_fits : 0 <= position mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  forward.
  rewrite shift_bits_value by lia.
  forward. { entailer!. rewrite Znth_words by lia. exact I. }
  rewrite Znth_words by lia.
  forward.
  { entailer!. try rewrite Int.unsigned_repr by rep_lia. change (Int.unsigned Int64.iwordsize') with 64. lia. }
  entailer!. f_equal.
  pose proof (proj1 (Forall_Znth _ _) all_fit (position / 8) ltac:(lia)) as lane_fits.
  pose proof (shiftr_fits _ (8 * (position mod 8)) lane_fits ltac:(lia)) as shifted_fits.
  unfold fits_lane, lane_modulus in lane_fits, shifted_fits.
  rewrite !Int64.Z_mod_modulus_eq, Int64.unsigned_repr by rep_lia.
  change Int64.modulus with (2 ^ 64).
  rewrite (Z.mod_small (8 * (position mod 8))), (Z.mod_small (Z.shiftr _ _)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Z.shiftr (Znth (position / 8) lanes) (8 * (position mod 8))) (2 ^ 8) ltac:(lia)).
  rewrite Z.mod_small by lia.
  rewrite !zero_ext_byte by lia.
  rewrite state_byte_Znth by lia. reflexivity.
Qed.

Lemma body_shake256_init : semax_body Vprog Gprog f_p521_shake256_init shake256_init_spec.
Proof.
  start_function.
  rename SH into sponge_writable.
  forward_for_simple_bound 25 (EX written : Z,
    PROP ()
    LOCAL (temp _sponge sponge)
    SEP (data_at sh shake256_type (Zrepeat (Vlong (Int64.repr 0)) written ++ Zrepeat Vundef (25 - written), Vundef)
           sponge))%assert.
  - entailer!.
  - forward. entailer!. apply derives_refl'. f_equal. f_equal. list_solve.
  - forward. entailer!.
Qed.

(* The sponge as its two fields: the state, and the place of the next byte. *)
Lemma sponge_is_its_fields (sh : share) (lanes_values : list val) (position_value : val) (sponge : val) :
  data_at sh shake256_type (lanes_values, position_value) sponge =
  (field_at sh shake256_type (DOT _state) lanes_values sponge *
   field_at sh shake256_type (DOT _block_position) position_value sponge)%logic.
Proof. unfold_data_at (data_at _ _ _ sponge). reflexivity. Qed.

(* The bytes absorbed so far, one more. *)
Lemma absorbed_one_more (message bytes : list Z) (read : Z) :
  0 <= read < Zlength bytes ->
  message ++ sublist 0 (read + 1) bytes = (message ++ sublist 0 read bytes) ++ [Znth read bytes].
Proof.
  intros is_read. rewrite <- app_assoc. f_equal.
  rewrite (sublist_split 0 read (read + 1)) by lia. rewrite sublist_len_1 by lia. reflexivity.
Qed.

(* The test of a full block, on words of 64 bits. *)
Lemma next_position_is_full (position : Z) :
  0 <= position < 136 ->
  Int64.eq (Int64.add (Int64.repr position) (Int64.repr 1)) (Int64.repr (Int.unsigned (Int.repr 136))) = true ->
  position + 1 = 136.
Proof.
  intros is_position is_equal. apply Int64.same_if_eq in is_equal.
  rewrite Int.unsigned_repr, add64_repr in is_equal by rep_lia.
  apply repr_inj_unsigned64 in is_equal; rep_lia.
Qed.

Lemma next_position_is_not_full (position : Z) :
  Int64.add (Int64.repr position) (Int64.repr 1) <> Int64.repr (Int.unsigned (Int.repr 136)) ->
  position + 1 <> 136.
Proof.
  intros is_different is_full. apply is_different.
  rewrite Int.unsigned_repr, add64_repr, is_full by rep_lia. reflexivity.
Qed.

Lemma body_shake256_absorb : semax_body Vprog Gprog f_p521_shake256_absorb shake256_absorb_spec.
Proof.
  start_function.
  rename SH into sponge_writable, SH0 into bytes_readable, H into bytes_fit, H0 into length_fits.
  forward_for_simple_bound (Zlength bytes) (EX read : Z,
    PROP ()
    LOCAL (temp _sponge sponge; temp _bytes bytes_address;
           temp _length_bytes (Vlong (Int64.repr (Zlength bytes))); gvars gv)
    SEP (data_at sh shake256_type (sponge_of (message ++ sublist 0 read bytes)) sponge;
         bytes_at bytes_share bytes bytes_address; keccak_tables gv))%assert.
  - entailer!. rewrite sublist_nil, app_nil_r. apply derives_refl.
  - unfold bytes_at. rewrite if_false by lia.
    set (absorbed := message ++ sublist 0 i bytes).
    pose proof (absorbed_state_fits absorbed) as absorbed_fit.
    assert (position_fits : 0 <= Z.of_nat (length absorbed mod shake_rate_bytes) < Z.of_nat shake_rate_bytes).
    { pose proof (Nat.mod_upper_bound (length absorbed) shake_rate_bytes ltac:(discriminate)). lia. }
    assert (byte_fits : fits_byte (Znth i bytes)) by (apply (proj1 (Forall_Znth _ _) bytes_fit); lia).
    unfold sponge_of. rewrite sponge_is_its_fields, field_at_data_at. Intros. simpl nested_field_type.
    assert_PROP (field_compatible shake256_type (DOT _state) sponge) as state_compatible by entailer!.
    forward.
    forward.
    { entailer!. unfold byte_values. rewrite Znth_map by lia. unfold fits_byte in byte_fits.
      red. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    unfold byte_values. rewrite Znth_map by lia.
    forward_call (field_address shake256_type (DOT _state) sponge, sh, absorbed_state absorbed,
      Z.of_nat (length absorbed mod shake_rate_bytes), Znth i bytes).
    { entailer!. simpl. unfold field_address. rewrite if_true by assumption.
      rewrite zero_ext_byte by (unfold fits_byte in byte_fits; lia). reflexivity. }
    rewrite Nat2Z.id.
    pose proof (Nat.mod_upper_bound (length absorbed) shake_rate_bytes ltac:(discriminate)) as position_below.
    assert (position_below_rate : 0 <= Z.of_nat (length absorbed mod shake_rate_bytes) < 136)
      by (change 136 with (Z.of_nat shake_rate_bytes); exact position_fits).
    forward.
    forward.
    forward.
    forward_if (PROP ()
      LOCAL (temp _i (Vlong (Int64.repr i)); temp _sponge sponge; temp _bytes bytes_address;
             temp _length_bytes (Vlong (Int64.repr (Zlength bytes))); gvars gv)
      SEP (data_at sh (tarray tulong 25) (words (absorbed_state (absorbed ++ [Znth i bytes])))
             (field_address shake256_type (DOT _state) sponge);
           field_at sh shake256_type (DOT _block_position)
             (Vlong (Int64.repr (Z.of_nat (length (absorbed ++ [Znth i bytes]) mod shake_rate_bytes)))) sponge;
           data_at bytes_share (tarray tuchar (Zlength bytes)) (byte_values bytes) bytes_address;
           keccak_tables gv)).
    + apply next_position_is_full in H0; [| lia].
      forward_call (field_address shake256_type (DOT _state) sponge, sh,
        xor_byte (absorbed_state absorbed) (length absorbed mod shake_rate_bytes) (Znth i bytes), gv).
      all: try field_argument.
      { split; [auto | apply xor_byte_fits; exact absorbed_fit]. }
      forward.
      assert (is_full : Nat.eqb (length absorbed mod shake_rate_bytes + 1) shake_rate_bytes = true)
        by (apply Nat.eqb_eq; unfold shake_rate_bytes in *; lia).
      rewrite absorbed_state_app_byte, is_full.
      replace (Z.of_nat (length (absorbed ++ [Znth i bytes]) mod shake_rate_bytes)) with 0.
      * entailer!.
      * rewrite length_app. cbn [length].
        rewrite Nat.Div0.add_mod, (Nat.mod_small 1) by (unfold shake_rate_bytes; lia).
        apply Nat.eqb_eq in is_full. rewrite is_full. reflexivity.
    + apply next_position_is_not_full in H0.
      forward.
      assert (is_not_full : Nat.eqb (length absorbed mod shake_rate_bytes + 1) shake_rate_bytes = false)
        by (apply Nat.eqb_neq; unfold shake_rate_bytes in *; lia).
      rewrite absorbed_state_app_byte, is_not_full.
      replace (Z.of_nat (length (absorbed ++ [Znth i bytes]) mod shake_rate_bytes))
        with (Z.of_nat (length absorbed mod shake_rate_bytes) + 1).
      * entailer!.
      * rewrite length_app. cbn [length].
        rewrite Nat.Div0.add_mod, (Nat.mod_small 1) by (unfold shake_rate_bytes; lia).
        rewrite (Nat.mod_small (length absorbed mod shake_rate_bytes + 1)) by (unfold shake_rate_bytes in *; lia).
        lia.
    + rewrite absorbed_one_more by lia. fold absorbed.
      unfold sponge_of. rewrite sponge_is_its_fields, field_at_data_at. simpl nested_field_type.
      unfold bytes_at. rewrite if_false by lia. entailer!.
  - rewrite sublist_same by lia. entailer!.
Qed.

(* The lanes after the padding and the first permutation: those of SHAKE256 for the message. *)
Definition padded_state (message : list Z) : list Z :=
  absorb_blocks zero_state (message ++ shake_padding (length message)).

(* Byte `written` of the output, as the squeezing loop reads it from the state. *)
Lemma output_byte (message : list Z) (output_length written : Z) (blocks : nat) (position : Z) :
  0 <= written < output_length -> 0 <= position < 136 -> written = 136 * Z.of_nat blocks + position ->
  Znth written (shake256 message (Z.to_nat output_length)) =
  state_byte (Nat.iter blocks keccak_f (padded_state message)) (Z.to_nat position).
Proof.
  intros is_written is_position is_place.
  assert (is_block : (Z.to_nat written / shake_rate_bytes)%nat = blocks).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_div, Z2Nat.id by lia. change (Z.of_nat shake_rate_bytes) with 136.
    rewrite is_place, Z.add_comm, Z.mul_comm, Z.div_add, Z.div_small by lia. lia. }
  assert (is_rest : (Z.to_nat written mod shake_rate_bytes)%nat = Z.to_nat position).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, !Z2Nat.id by lia. change (Z.of_nat shake_rate_bytes) with 136.
    rewrite is_place, Z.add_comm, Z.mul_comm, Z.mod_add, Z.mod_small by lia. reflexivity. }
  rewrite Znth_nth_lane by lia. rewrite shake256_nth by lia. unfold padded_state.
  rewrite is_block, is_rest. reflexivity.
Qed.

Lemma padded_state_iter_fits (message : list Z) (blocks : nat) :
  lanes_fit (Nat.iter blocks keccak_f (padded_state message)).
Proof.
  induction blocks as [| blocks is_fit]; simpl.
  - apply absorb_blocks_fits, zero_state_fits.
  - apply keccak_f_fits. exact is_fit.
Qed.

(* The test of a spent block in the squeezing loop, on words of 64 bits. *)
Lemma position_is_spent (position : Z) :
  0 <= position <= 136 ->
  Int64.eq (Int64.repr position) (Int64.repr (Int.unsigned (Int.repr 136))) = true -> position = 136.
Proof.
  intros is_position is_equal. apply Int64.same_if_eq in is_equal.
  rewrite Int.unsigned_repr in is_equal by rep_lia. apply repr_inj_unsigned64 in is_equal; rep_lia.
Qed.

Lemma position_is_not_spent (position : Z) :
  Int64.repr position <> Int64.repr (Int.unsigned (Int.repr 136)) -> position <> 136.
Proof. intros is_different is_spent. apply is_different. rewrite is_spent, Int.unsigned_repr by rep_lia. reflexivity. Qed.

(* The two fields of a sponge, whatever they hold, make a sponge whose content is not said. *)
Lemma fields_are_the_sponge (sh : share) (lanes_values : list val) (position_value : val) (sponge : val) :
  (data_at sh (tarray tulong 25) lanes_values (field_address shake256_type (DOT _state) sponge) *
   field_at sh shake256_type (DOT _block_position) position_value sponge
  |-- data_at_ sh shake256_type sponge)%logic.
Proof.
  rewrite data_at__eq. change (default_val shake256_type) with (Zrepeat Vundef 25, Vundef).
  rewrite sponge_is_its_fields, (field_at_data_at sh shake256_type (DOT _state)). simpl nested_field_type.
  apply sepcon_derives.
  - apply data_at_data_at_.
  - eapply derives_trans; [apply field_at_field_at_ |]. unfold field_at_. apply derives_refl.
Qed.

(* One more byte of the output written. *)
Lemma output_written_next (output_bytes : list Z) (output_length written : Z) :
  Zlength output_bytes = output_length -> 0 <= written < output_length ->
  upd_Znth written (byte_values (sublist 0 written output_bytes) ++ Zrepeat Vundef (output_length - written))
    (Vint (Int.repr (Znth written output_bytes))) =
  byte_values (sublist 0 (written + 1) output_bytes) ++ Zrepeat Vundef (output_length - (written + 1)).
Proof. intros has_length is_written. unfold byte_values. list_solve. Qed.

Lemma body_shake256_squeeze : semax_body Vprog Gprog f_p521_shake256_squeeze shake256_squeeze_spec.
Proof.
  start_function.
  rename SH into sponge_writable, SH0 into output_writable, H into length_fits.
  pose proof (absorbed_state_fits message) as absorbed_fit.
  pose proof (Nat.mod_upper_bound (length message) shake_rate_bytes ltac:(discriminate)) as position_below.
  assert (position_fits : 0 <= Z.of_nat (length message mod shake_rate_bytes) < Z.of_nat shake_rate_bytes) by lia.
  unfold sponge_of. rewrite sponge_is_its_fields, field_at_data_at. Intros. simpl nested_field_type.
  assert_PROP (field_compatible shake256_type (DOT _state) sponge) as state_compatible by entailer!.
  forward.
  forward_call (field_address shake256_type (DOT _state) sponge, sh, absorbed_state message,
    Z.of_nat (length message mod shake_rate_bytes), 31).
  all: try field_argument.
  { unfold fits_byte. lia. }
  rewrite Nat2Z.id.
  forward_call (field_address shake256_type (DOT _state) sponge, sh,
    xor_byte (absorbed_state message) (length message mod shake_rate_bytes) 31, 135, 128).
  all: try field_argument.
  { split; [apply xor_byte_fits; exact absorbed_fit | unfold fits_byte; split; [unfold shake_rate_bytes; lia | lia]]. }
  forward_call (field_address shake256_type (DOT _state) sponge, sh,
    xor_byte (xor_byte (absorbed_state message) (length message mod shake_rate_bytes) 31) (Z.to_nat 135) 128, gv).
  all: try field_argument.
  { apply xor_byte_fits, xor_byte_fits. exact absorbed_fit. }
  replace (keccak_f (xor_byte (xor_byte (absorbed_state message) (length message mod shake_rate_bytes) 31)
    (Z.to_nat 135) 128)) with (padded_state message)
    by (unfold padded_state; rewrite absorb_blocks_padded; reflexivity).
  set (output_bytes := shake256 message (Z.to_nat output_length)).
  assert (output_length_is : Zlength output_bytes = output_length).
  { unfold output_bytes. rewrite Zlength_correct, shake256_length. lia. }
  forward.
  forward_for_simple_bound output_length (EX written : Z, EX blocks : nat, EX position : Z,
    PROP ((written = 136 * Z.of_nat blocks + position)%Z; (0 <= position <= 136)%Z)
    LOCAL (temp _position (Vlong (Int64.repr position)); temp _sponge sponge; temp _output output;
           temp _output_length_bytes (Vlong (Int64.repr output_length)); gvars gv)
    SEP (data_at sh (tarray tulong 25) (words (Nat.iter blocks keccak_f (padded_state message)))
           (field_address shake256_type (DOT _state) sponge);
         keccak_tables gv;
         field_at sh shake256_type (DOT _block_position)
           (Vlong (Int64.repr (Z.of_nat (length message mod shake_rate_bytes)))) sponge;
         data_at output_share (tarray tuchar output_length)
           (byte_values (sublist 0 written output_bytes) ++ Zrepeat Vundef (output_length - written)) output))%assert.
  - Exists 0%nat 0. entailer!. rewrite sublist_nil. unfold data_at_, field_at_. simpl app. apply derives_refl.
  - Intros. rename H0 into is_written, H1 into position_fits_now.
    forward_if (EX next_blocks : nat, EX next_position : Z,
      PROP ((i = 136 * Z.of_nat next_blocks + next_position)%Z; (0 <= next_position < 136)%Z)
      LOCAL (temp _i (Vlong (Int64.repr i)); temp _position (Vlong (Int64.repr next_position));
             temp _sponge sponge; temp _output output;
             temp _output_length_bytes (Vlong (Int64.repr output_length)); gvars gv)
      SEP (data_at sh (tarray tulong 25) (words (Nat.iter next_blocks keccak_f (padded_state message)))
             (field_address shake256_type (DOT _state) sponge);
           keccak_tables gv;
           field_at sh shake256_type (DOT _block_position)
             (Vlong (Int64.repr (Z.of_nat (length message mod shake_rate_bytes)))) sponge;
           data_at output_share (tarray tuchar output_length)
             (byte_values (sublist 0 i output_bytes) ++ Zrepeat Vundef (output_length - i)) output))%assert.
    + apply position_is_spent in H0; [| lia]. subst position.
      forward_call (field_address shake256_type (DOT _state) sponge, sh,
        Nat.iter blocks keccak_f (padded_state message), gv).
      all: try field_argument.
      { apply padded_state_iter_fits. }
      forward.
      Exists (S blocks) 0. entailer!.
    + apply position_is_not_spent in H0.
      forward.
      Exists blocks position. entailer!.
    + Intros blocks_now position_now.
      rename H0 into is_written_now, H1 into position_now_fits.
      forward_call (field_address shake256_type (DOT _state) sponge, sh,
        Nat.iter blocks_now keccak_f (padded_state message), position_now).
      all: try field_argument.
      { apply padded_state_iter_fits. }
      forward.
      forward.
      Exists blocks_now (position_now + 1).
      rewrite <- (output_byte message output_length i blocks_now position_now) by lia. fold output_bytes.
      assert (byte_fits : 0 <= Znth i output_bytes < 2 ^ 8).
      { unfold output_bytes. rewrite (output_byte message output_length i blocks_now position_now) by lia.
        unfold state_byte. apply Z.mod_pos_bound. lia. }
      rewrite zero_ext_byte, output_written_next by lia.
      entailer!.
  - Intros blocks position.
    rewrite sublist_same, Z.sub_diag by lia. simpl Zrepeat. rewrite app_nil_r.
    sep_apply (fields_are_the_sponge sh (words (Nat.iter blocks keccak_f (padded_state message)))
      (Vlong (Int64.repr (Z.of_nat (length message mod shake_rate_bytes)))) sponge).
    rewrite data_at__memory_block. Intros.
    forward_call (sponge, sh, sizeof shake256_type).
    sep_apply (data_at_memory_block sh (tarray tuchar (sizeof shake256_type))
      (Zrepeat (Vint Int.zero) (sizeof shake256_type)) sponge).
    change (sizeof (tarray tuchar (sizeof shake256_type))) with (sizeof shake256_type).
    rewrite memory_block_data_at_ by assumption.
    entailer!.
Qed.
