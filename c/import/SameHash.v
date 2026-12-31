(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* SHAKE256 and the challenge: the texts that the C is proved against, in `SpecificationShake.v`, are what Lean proves
   to be SHAKE256 and the hashes of the draft. *)

From Stdlib Require Import List ZArith Lia Bool.
From P521SchnorrC Require Import Specification SpecificationShake PointFormulas KeccakValues SpongeValues.
Require Import ImportSpecification SameNumbers SameLists SamePoints SameEncodings.
Import ListNotations.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.mul : simpl never.

(* ---- Lanes ---- *)

(* A number of Lean and a lane of Rocq that are the same. *)
Definition lane_stands (value : Lean.Nat) (lane : Z) : Prop := integer value = lane /\ fits_lane lane.

Lemma bit_is : forall value place,
  number (P521Schnorr_Export_bitOf value place) = Nat.b2n (Z.testbit (integer value) (integer place)).
Proof.
  intros value place. apply Nat2Z.inj. unfold P521Schnorr_Export_bitOf.
  rewrite integer_mod, integer_div, integer_pow by (numerals; lia). numerals.
  rewrite <- Z.testbit_spec' by lia. destruct (Z.testbit _ _); reflexivity.
Qed.

(* One more bit of a number, from the highest. *)
Lemma bit_after_bits : forall lane steps, (steps < 64)%nat ->
  2 * Z.shiftr lane (64 - Z.of_nat steps) + Z.b2z (Z.testbit lane (Z.of_nat (63 - steps)))
  = Z.shiftr lane (64 - Z.of_nat (S steps)).
Proof.
  intros lane steps inside. set (place := Z.of_nat (63 - steps)).
  replace (64 - Z.of_nat steps) with (place + 1) by lia. replace (64 - Z.of_nat (S steps)) with place by lia.
  rewrite <- Z.shiftr_shiftr by lia. rewrite <- (Z.add_0_l place) at 2. rewrite <- Z.shiftr_spec by lia.
  rewrite Z.bit0_odd, <- Z.div2_spec. symmetry. apply Z.div2_odd.
Qed.

(* A lane is the number that its bits write. *)
Lemma lane_of_bits : forall bit lane, fits_lane lane ->
  (forall place, (number place < 64)%nat -> number (bit place) = Nat.b2n (Z.testbit lane (integer place))) ->
  lane_stands (P521Schnorr_Export_laneOfBits bit) lane.
Proof.
  intros bit lane lane_fits bits_are. split; [| exact lane_fits]. unfold P521Schnorr_Export_laneOfBits.
  rewrite (same_foldl _ _ _ _ (fun value => integer value) number _
    (fun value step => 2 * value + Z.b2z (Z.testbit lane (Z.of_nat (63 - step))))).
  - rewrite same_range. literal_numbers. change (Z.of_nat 0) with 0.
    assert (after_steps : forall steps, (steps <= 64)%nat ->
        fold_left (fun value step => 2 * value + Z.b2z (Z.testbit lane (Z.of_nat (63 - step)))) (seq 0 steps) 0
        = Z.shiftr lane (64 - Z.of_nat steps)).
    { induction steps as [| steps same]; intros enough.
      - symmetry. apply Z.shiftr_eq_0; unfold fits_lane, lane_modulus in lane_fits; [lia |].
        destruct (Z.eq_dec lane 0) as [-> | some]; [reflexivity | apply Z.log2_lt_pow2; lia].
      - rewrite seq_S, fold_left_app, same by lia. cbn [fold_left Nat.add]. apply bit_after_bits. lia. }
    rewrite after_steps by lia. apply Z.shiftr_0_r.
  - intros held step. rewrite integer_add, integer_mul. numerals. f_equal.
    rewrite bits_are by (into_numbers; lia). into_numbers. destruct (Z.testbit _ _); reflexivity.
Qed.

Lemma xor_stands : forall x y a b, lane_stands x a -> lane_stands y b ->
  lane_stands (P521Schnorr_Export_xorLanes x y) (Z.lxor a b).
Proof.
  intros x y a b [<- a_fits] [<- b_fits]. apply lane_of_bits; [now apply fits_lxor |]. intros place _.
  into_numbers. rewrite !bit_is, Z.lxor_spec. destruct (Z.testbit _ _), (Z.testbit _ _); reflexivity.
Qed.

Lemma and_stands : forall x y a b, lane_stands x a -> lane_stands y b ->
  lane_stands (P521Schnorr_Export_andLanes x y) (Z.land a b).
Proof.
  intros x y a b [<- a_fits] [<- b_fits]. apply lane_of_bits; [now apply fits_land |]. intros place _.
  into_numbers. rewrite !bit_is, Z.land_spec. destruct (Z.testbit _ _), (Z.testbit _ _); reflexivity.
Qed.

Lemma not_stands : forall x a, lane_stands x a -> lane_stands (P521Schnorr_Export_notLane x) (lane_not a).
Proof.
  intros x a [<- a_fits]. apply lane_of_bits; [now apply fits_lane_not |]. intros place inside.
  into_numbers. rewrite bit_is. unfold lane_not. change (lane_modulus - 1) with (Z.ones 64).
  rewrite Z.lxor_spec, Z.ones_spec_low by lia. destruct (Z.testbit _ _); reflexivity.
Qed.

Lemma rotation_stands : forall x count a bits, lane_stands x a -> number count = bits -> (bits < 64)%nat ->
  lane_stands (P521Schnorr_Export_rotateLane x count) (rotate_left a bits).
Proof.
  intros x count a bits [<- a_fits] <- short. apply lane_of_bits; [now apply fits_rotate_left |].
  intros place inside. rewrite bit_is. into_numbers. f_equal. unfold rotate_left, lane_modulus.
  rewrite (Nat.mod_small (number count)) by lia.
  rewrite Z.lor_spec, Z.mod_pow2_bits_low, Z.shiftl_spec, Z.shiftr_spec by lia.
  assert (above : forall high, 64 <= high -> Z.testbit (integer x) high = false).
  { intros high is_high. rewrite <- (Z.mod_small (integer x) (2 ^ 64)) by exact a_fits.
    apply Z.mod_pow2_bits_high. lia. }
  destruct (Nat.lt_ge_cases (number place) (number count)) as [wraps | stays].
  - rewrite (Z.testbit_neg_r _ (integer place - integer count)), Nat.mod_small by lia. cbn [orb]. f_equal. lia.
  - rewrite (above (integer place + _)), orb_false_r by lia. f_equal.
    replace (number place + (64 - number count))%nat with (number place - number count + 1 * 64)%nat by lia.
    rewrite Nat.Div0.mod_add, Nat.mod_small by lia. lia.
Qed.

(* From here on the operations are known by these facts: nothing has to compute them. *)
Local Opaque P521Schnorr_Export_xorLanes P521Schnorr_Export_andLanes P521Schnorr_Export_notLane
  P521Schnorr_Export_rotateLane.

(* ---- The state, and the five steps ---- *)

Lemma same_element : forall values place,
  integer (P521Schnorr_Export_elementAt values place) = nth (number place) (integers values) 0.
Proof.
  induction values as [| first others same]; intros place; [destruct place; reflexivity |].
  destruct place as [| place]; [reflexivity | exact (same place)].
Qed.

Lemma same_lane_in : forall state x y,
  integer (P521Schnorr_Export_laneIn state x y) = lane_at (integers state) (number x) (number y).
Proof. intros. unfold P521Schnorr_Export_laneIn, lane_at. rewrite same_element. into_numbers. reflexivity. Qed.

Lemma lane_in_stands : forall state x y a b, lanes_fit (integers state) -> number x = a -> number y = b ->
  lane_stands (P521Schnorr_Export_laneIn state x y) (lane_at (integers state) a b).
Proof. intros state x y a b are_lanes <- <-. split; [apply same_lane_in | now apply lane_at_fits]. Qed.

(* A step, given lane by lane. *)
Lemma same_state_of : forall lane_of known,
  (forall x y, lane_stands (lane_of x y) (known (number x) (number y))) ->
  integers (P521Schnorr_Export_stateOf lane_of) = state_of_lanes known.
Proof.
  intros lane_of known same. unfold P521Schnorr_Export_stateOf, state_of_lanes.
  rewrite (same_map _ _ _ _ number (fun lane => integer lane) _
    (fun place => known (place mod 5)%nat (place / 5)%nat)).
  - rewrite same_range. literal_numbers. reflexivity.
  - intros place. rewrite (proj1 (same _ _)). into_numbers. reflexivity.
Qed.

Ltac places := into_numbers; reflexivity.
Ltac lanes_stand := repeat first [apply xor_stands | apply and_stands | apply not_stands
  | apply lane_in_stands; [assumption | places | places]].

Lemma parity_stands : forall state x a, lanes_fit (integers state) -> number x = a ->
  lane_stands (P521Schnorr_Export_parityOfColumn state x) (column_parity (integers state) a).
Proof.
  intros state x a are_lanes <-. unfold P521Schnorr_Export_parityOfColumn, column_parity. lanes_stand.
Qed.

Local Opaque P521Schnorr_Export_parityOfColumn column_parity.

Lemma same_theta : forall state, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_thetaStep state) = theta (integers state).
Proof.
  intros state are_lanes. apply same_state_of. intros x y. cbv beta.
  unfold P521Schnorr_Export_correctionOfTheta, theta_correction. lanes_stand.
  - apply parity_stands; [assumption | places].
  - apply rotation_stands; [apply parity_stands; [assumption | places] | places | lia].
Qed.

(* The offsets of the table are those of Algorithm 2, modulo 64. *)
Lemma same_offsets : forall x y,
  number (P521Schnorr_Export_laneIn P521Schnorr_Export_rhoOffsets x y) = (rho_offset (number x) (number y) mod 64)%nat.
Proof.
  intros x y. apply Nat2Z.inj. rewrite same_lane_in. unfold lane_at, rho_offset.
  set (offsets := integers P521Schnorr_Export_rhoOffsets). vm_compute in offsets. subst offsets.
  pose proof (Nat.mod_upper_bound (number x) 5 ltac:(lia)) as x_inside.
  pose proof (Nat.mod_upper_bound (number y) 5 ltac:(lia)) as y_inside.
  destruct (number x mod 5)%nat as [| [| [| [| [|]]]]]; [| | | | | lia];
    (destruct (number y mod 5)%nat as [| [| [| [| [|]]]]]; [| | | | | lia]); vm_compute; reflexivity.
Qed.

Lemma rotation_by_the_rest : forall lane bits, rotate_left lane (bits mod 64)%nat = rotate_left lane bits.
Proof. intros. unfold rotate_left. rewrite Nat.Div0.mod_mod. reflexivity. Qed.

Lemma same_rho : forall state, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_rhoStep state) = rho (integers state).
Proof.
  intros state are_lanes. apply same_state_of. intros x y. cbv beta. rewrite <- rotation_by_the_rest.
  apply rotation_stands; [lanes_stand | apply same_offsets | apply Nat.mod_upper_bound; lia].
Qed.

Lemma same_pi : forall state, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_piStep state) = pi (integers state).
Proof. intros state are_lanes. apply same_state_of. intros x y. cbv beta. lanes_stand. Qed.

Lemma same_chi : forall state, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_chiStep state) = chi (integers state).
Proof. intros state are_lanes. apply same_state_of. intros x y. cbv beta. lanes_stand. Qed.

(* The constants of the table are those of Algorithms 5 and 6. *)
Lemma same_round_constants : integers P521Schnorr_Export_roundConstants = map round_constant (seq 0 24).
Proof.
  unfold P521Schnorr_Export_roundConstants.
  rewrite (same_map _ _ _ _ integers (fun constant => integer constant) _ big_endian_value) by apply same_number_of.
  vm_compute. reflexivity.
Qed.

Lemma lane_of_choice : forall choice question yes no a b, truth choice = question ->
  lane_stands yes a -> lane_stands no b -> lane_stands (cond _ choice yes no) (if question then a else b).
Proof. intros [] question yes no a b <- yes_stands no_stands; assumption. Qed.

Lemma same_iota : forall state constant round, lanes_fit (integers state) ->
  integer constant = round_constant round ->
  integers (P521Schnorr_Export_iotaStep state constant) = iota (integers state) round.
Proof.
  intros state constant round are_lanes is_constant. apply same_state_of. intros x y. cbv beta. apply lane_of_choice.
  - rewrite same_and, !same_beq. literal_numbers. reflexivity.
  - apply xor_stands; [lanes_stand | split; [exact is_constant | apply round_constant_fits]].
  - lanes_stand.
Qed.

Lemma same_round : forall state constant round, lanes_fit (integers state) ->
  integer constant = round_constant round ->
  integers (P521Schnorr_Export_roundStep state constant) = keccak_round (integers state) round.
Proof.
  intros state constant round are_lanes is_constant. unfold P521Schnorr_Export_roundStep, keccak_round.
  assert (after_theta := theta_fits _ are_lanes). assert (after_rho := rho_fits _ after_theta).
  assert (after_pi := pi_fits _ after_rho). assert (after_chi := chi_fits _ after_pi).
  assert (theta_is := same_theta _ are_lanes). rewrite <- theta_is in after_theta.
  assert (rho_is := same_rho _ after_theta). rewrite <- theta_is, <- rho_is in after_rho.
  assert (pi_is := same_pi _ after_rho). rewrite <- theta_is, <- rho_is, <- pi_is in after_pi.
  assert (chi_is := same_chi _ after_pi). rewrite <- theta_is, <- rho_is, <- pi_is, <- chi_is in after_chi.
  rewrite (same_iota _ _ round after_chi is_constant), chi_is, pi_is, rho_is, theta_is. reflexivity.
Qed.

Lemma same_rounds : forall constants rounds state, lanes_fit (integers state) ->
  integers constants = map round_constant rounds ->
  integers (List_foldl_inst3 _ _ P521Schnorr_Export_roundStep state constants)
  = fold_left keccak_round rounds (integers state).
Proof.
  induction constants as [| constant constants same]; intros [| round rounds] state are_lanes are_constants;
    try discriminate are_constants; [reflexivity |].
  cbn [list_of map] in are_constants. injection are_constants as is_constant are_others.
  cbn [fold_left]. pose proof (same_round _ _ _ are_lanes is_constant) as same_step. rewrite <- same_step.
  apply (same rounds (P521Schnorr_Export_roundStep state constant)); [| exact are_others].
  rewrite same_step. now apply keccak_round_fits.
Qed.

(* Keccak-f[1600]. *)
Lemma same_permutation : forall state, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_permuted state) = keccak_f (integers state).
Proof. intros state are_lanes. exact (same_rounds _ (seq 0 24) state are_lanes same_round_constants). Qed.

(* ---- The sponge ---- *)

Local Opaque P521Schnorr_Export_permuted keccak_f.

Lemma byte_as_lane : forall byte,
  integer (HMod_hMod_inst7 _ _ _ (instHMod_inst1 Lean.Nat Nat_instMod) byte
    (HPow_hPow_inst7 _ _ _ (instHPow_inst3 Lean.Nat Lean.Nat (instPowNat_inst1 Lean.Nat instNatPowNat))
      (OfNat_ofNat_inst1 Lean.Nat (lean_number 2) (instOfNatNat (lean_number 2)))
      (OfNat_ofNat_inst1 Lean.Nat (lean_number 64) (instOfNatNat (lean_number 64)))))
  = integer byte mod lane_modulus.
Proof. intros. rewrite integer_mod, integer_pow by (rewrite integer_pow; numerals; lia). numerals. reflexivity. Qed.

Lemma same_byte_in : forall state position byte, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_withByte state position byte)
  = xor_byte (integers state) (number position) (integer byte).
Proof.
  intros state position byte are_lanes. unfold P521Schnorr_Export_withByte, xor_byte.
  rewrite (same_map _ _ _ _ number (fun lane => integer lane) _ (fun place =>
    if Nat.eqb place (number position / 8)%nat
    then Z.lxor (nth place (integers state) 0)
      (Z.shiftl (integer byte mod lane_modulus) (8 * Z.of_nat (number position mod 8)) mod lane_modulus)
    else nth place (integers state) 0)).
  - rewrite same_range. literal_numbers. reflexivity.
  - intros place. rewrite <- same_element.
    assert (element_fits : fits_lane (integer (P521Schnorr_Export_elementAt state place))).
    { rewrite same_element. destruct are_lanes as [_ all_fit].
      destruct (nth_in_or_default (number place) (integers state) 0) as [is_in | ->];
        [exact (proj1 (Forall_forall _ _) all_fit _ is_in) | unfold fits_lane, lane_modulus; lia]. }
    refine (proj1 (lane_of_choice _ _ _ _ _ _ _ _ _)).
    + rewrite same_beq. into_numbers. reflexivity.
    + apply xor_stands; [split; [reflexivity | exact element_fits] |]. split.
      * rewrite integer_mod by (rewrite integer_pow; numerals; lia). rewrite integer_mul, integer_pow, integer_pow.
        rewrite integer_mod by (rewrite integer_pow; numerals; lia).
        rewrite integer_mul, integer_mod by (numerals; lia).
        rewrite integer_pow. numerals. rewrite Z.shiftl_mul_pow2 by lia. rewrite Nat2Z.inj_mod. reflexivity.
      * apply fits_lane_mod, Z.mod_mod. unfold lane_modulus. lia.
    + split; [reflexivity | exact element_fits].
Qed.

Lemma same_block_in : forall state block, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_withBlock state block) = xor_block (integers state) (integers block).
Proof.
  intros state block are_lanes. unfold P521Schnorr_Export_withBlock, xor_block.
  refine (eq_trans (proj1 (same_foldl_inside _ _ _ _ integers number lanes_fit _
    (fun lanes position => xor_byte lanes position (nth position (integers block) 0)) _ state _ are_lanes)) _).
  - intros held position held_fits. split; [| now apply xor_byte_fits].
    rewrite same_byte_in by exact held_fits. now rewrite same_element.
  - rewrite same_range. literal_numbers. reflexivity.
Qed.

Lemma same_byte_of_state : forall state position,
  integer (P521Schnorr_Export_byteOfState state position) = state_byte (integers state) (number position).
Proof.
  intros state position. unfold P521Schnorr_Export_byteOfState, state_byte.
  rewrite integer_mod by (rewrite integer_pow; numerals; lia).
  rewrite integer_div, integer_pow, integer_pow, integer_mul, integer_mod by (numerals; lia).
  rewrite same_element. into_numbers. numerals. rewrite Z.shiftr_div_pow2, Nat2Z.inj_mod by lia. reflexivity.
Qed.

Lemma bytes_of_choice : forall choice question yes no a b, truth choice = question ->
  integers yes = a -> integers no = b -> integers (cond _ choice yes no) = if question then a else b.
Proof. intros [] question yes no a b <- yes_is no_is; assumption. Qed.

Lemma same_padding : forall missing message_length, number missing = (136 - message_length mod 136)%nat ->
  integers (P521Schnorr_Export_paddingOf missing) = shake_padding message_length.
Proof.
  intros missing message_length is_missing. unfold P521Schnorr_Export_paddingOf, shake_padding, shake_rate_bytes.
  cbv zeta. rewrite <- is_missing. apply bytes_of_choice; [now rewrite same_beq | reflexivity |].
  rewrite !append_is, same_replicate. into_numbers. reflexivity.
Qed.

Lemma same_pieces : forall size count elements,
  list_of integers (P521Schnorr_pieces Lean.Nat size elements count)
  = pieces (number size) (integers elements) (number count).
Proof.
  intros size. induction count as [| count same]; intros elements; [reflexivity |].
  cbn [number pieces]. rewrite <- same_take, <- same_drop, <- same. reflexivity.
Qed.

Lemma same_absorbed : forall state padded, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_stateAfter state padded) = absorb_blocks (integers state) (integers padded).
Proof.
  intros state padded are_lanes. unfold P521Schnorr_Export_stateAfter, absorb_blocks.
  refine (eq_trans (proj1 (same_foldl_inside _ _ _ _ integers integers lanes_fit _
    (fun lanes block => keccak_f (xor_block lanes block)) _ state _ are_lanes)) _).
  - intros held block held_fits. pose proof (xor_block_fits _ (integers block) held_fits) as block_fits.
    split; [| now apply keccak_f_fits]. rewrite <- same_block_in in block_fits |- * by exact held_fits.
    now apply same_permutation.
  - rewrite same_pieces. into_numbers. rewrite (same_length _ _ (fun byte => integer byte)). reflexivity.
Qed.

Definition block_length : Lean.Nat := OfNat_ofNat_inst1 Lean.Nat (lean_number 136) (instOfNatNat (lean_number 136)).

Lemma same_first_block : forall state,
  integers (List_map_inst3 _ _ (P521Schnorr_Export_byteOfState state) (List_range block_length))
  = map (state_byte (integers state)) (seq 0 shake_rate_bytes).
Proof.
  intros state. rewrite (same_map _ _ _ _ number (fun byte => integer byte) _ (state_byte (integers state)))
    by apply same_byte_of_state.
  rewrite same_range. unfold block_length. literal_numbers. reflexivity.
Qed.

Lemma same_squeezed : forall count state, lanes_fit (integers state) ->
  integers (P521Schnorr_Export_bytesFrom state count) = squeeze_blocks (integers state) (number count).
Proof.
  induction count as [| count same]; intros state are_lanes; [reflexivity |].
  cbn [number squeeze_blocks]. pose proof (keccak_f_fits _ are_lanes) as next_fits.
  rewrite <- same_permutation in next_fits |- * by exact are_lanes. rewrite <- same by exact next_fits.
  rewrite <- same_first_block. exact (append_is _ (fun byte => integer byte) _ _).
Qed.

(* SHAKE256. *)
Theorem same_shake256 : forall message output_length,
  integers (P521Schnorr_Export_shake message output_length) = shake256 (integers message) (number output_length).
Proof.
  intros message output_length. unfold P521Schnorr_Export_shake, shake256. cbv zeta. rewrite same_take.
  assert (start_is : integers (List_replicate_inst1 _ (OfNat_ofNat_inst1 Lean.Nat (lean_number 25)
      (instOfNatNat (lean_number 25))) (OfNat_ofNat_inst1 Lean.Nat Lean.Nat_zero (instOfNatNat Lean.Nat_zero)))
      = zero_state) by reflexivity.
  assert (start_fits := zero_state_fits). rewrite <- start_is in start_fits |- *.
  pose proof (absorb_blocks_fits _ (integers message ++ shake_padding (length (integers message))) start_fits)
    as absorbed_fits.
  rewrite <- (same_padding (HSub_hSub_inst7 _ _ _ (instHSub_inst1 Lean.Nat instSubNat)
    (OfNat_ofNat_inst1 Lean.Nat (lean_number 136) (instOfNatNat (lean_number 136)))
    (HMod_hMod_inst7 _ _ _ (instHMod_inst1 Lean.Nat Nat_instMod) (List_length_inst1 _ message)
      (OfNat_ofNat_inst1 Lean.Nat (lean_number 136) (instOfNatNat (lean_number 136)))))) in absorbed_fits |- *
    by (into_numbers; rewrite (same_length _ _ (fun byte => integer byte)); reflexivity).
  rewrite <- append_is, <- same_absorbed in absorbed_fits |- * by exact start_fits.
  rewrite same_squeezed by exact absorbed_fits. into_numbers. reflexivity.
Qed.

(* ---- The hashes of the draft ---- *)

Local Opaque P521Schnorr_Export_shake shake256.

Lemma same_u64 : forall value, integers (P521Schnorr_u64Bytes value) = u64_bytes (integer value).
Proof.
  intros value. unfold P521Schnorr_u64Bytes, u64_bytes.
  rewrite (same_map _ _ _ _ number (fun byte => integer byte) _
    (fun position => integer value / 2 ^ (8 * Z.of_nat position) mod 2 ^ 8)).
  - rewrite same_reverse, same_range. literal_numbers. reflexivity.
  - intros position. rewrite integer_mod by (rewrite integer_pow; numerals; lia).
    rewrite integer_div, integer_pow, integer_pow, integer_mul. numerals. reflexivity.
Qed.

Lemma same_frame : forall field, integers (P521Schnorr_framedField field) = framed_field (integers field).
Proof.
  intros field. unfold P521Schnorr_framedField, framed_field.
  rewrite append_is, same_u64, (same_length _ _ (fun byte => integer byte)). reflexivity.
Qed.

Theorem same_draft_hash : forall output_length tag fields,
  integers (P521Schnorr_Export_hashOfDraft output_length tag fields)
  = draft_hash (number output_length) (integers tag) (list_of integers fields).
Proof.
  intros output_length tag fields. unfold P521Schnorr_Export_hashOfDraft, draft_hash.
  rewrite same_shake256, !append_is, !same_frame, same_u64, same_flatten.
  rewrite (same_map _ _ _ _ integers integers _ framed_field) by apply same_frame.
  rewrite <- !app_assoc. reflexivity.
Qed.

(* The challenge of a signature. *)
Theorem same_challenge : forall nonce_point public_key message,
  integers (P521Schnorr_Export_challengeOf nonce_point public_key message)
  = challenge_bytes (integers nonce_point) (integers public_key) (integers message).
Proof. intros. unfold P521Schnorr_Export_challengeOf, challenge_bytes. rewrite same_draft_hash. reflexivity. Qed.
