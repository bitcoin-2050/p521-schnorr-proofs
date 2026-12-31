(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The bytes of an encoding, in whole numbers: what the masks of the C keep of a byte, and that 66 bytes are known by
   their number. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs FieldBytes PointFormulas PointMemory PointSpecs
  EncodingSpecs.
Local Open Scope Z_scope.
Local Arguments Z.pow : simpl never.
Local Arguments Z.modulo : simpl never.
Local Arguments Z.div : simpl never.
Local Arguments Z.mul : simpl never.

(* ---- The masks: a byte has 256 values, and each one is looked at ---- *)

Lemma every_byte : forall check : Z -> bool,
  forallb check (map Z.of_nat (seq 0 256)) = true -> forall byte, fits_byte byte -> check byte = true.
Proof.
  intros check all_checked byte is_byte. apply (proj1 (forallb_forall _ _) all_checked).
  apply in_map_iff. exists (Z.to_nat byte). unfold fits_byte in is_byte. split; [lia | apply in_seq; lia].
Qed.

Lemma reserved_bits_of_byte : forall byte, fits_byte byte ->
  Int.eq (Int.and (Int.repr byte) (Int.repr 126)) (Int.repr 0) = (byte mod 128 / 2 =? 0).
Proof.
  intros byte is_byte. apply Bool.eqb_prop.
  now apply (every_byte (fun byte => Bool.eqb (Int.eq (Int.and (Int.repr byte) (Int.repr 126)) (Int.repr 0))
                                       (byte mod 128 / 2 =? 0))).
Qed.

Lemma parity_of_byte : forall byte, fits_byte byte ->
  Vint (Int.repr (Z.b2z (negb (Int.eq (Int.repr (Z.land byte 128)) (Int.repr 0))))) = answer (byte / 128 =? 1).
Proof.
  intros byte is_byte. unfold answer. f_equal. apply Int.same_if_eq.
  now apply (every_byte (fun byte => Int.eq (Int.repr (Z.b2z (negb (Int.eq (Int.repr (Z.land byte 128)) (Int.repr 0)))))
                                       (Int.repr (if byte / 128 =? 1 then 1 else 0)))).
Qed.

Lemma byte_without_parity : forall byte, fits_byte byte ->
  Int.zero_ext 8 (Int.and (Int.repr byte) (Int.not (Int.repr 128))) = Int.repr (byte mod 128).
Proof.
  intros byte is_byte. apply Int.same_if_eq.
  now apply (every_byte (fun byte => Int.eq (Int.zero_ext 8 (Int.and (Int.repr byte) (Int.not (Int.repr 128))))
                                       (Int.repr (byte mod 128)))).
Qed.

Lemma byte_with_parity : forall byte (is_odd : bool), 0 <= byte < 128 ->
  Int.zero_ext 8 (Int.zero_ext 8 (Int.repr (Z.lor byte ((if is_odd then 1 else 0) * 128))))
  = Int.repr (byte + 128 * (if is_odd then 1 else 0)).
Proof.
  intros byte is_odd is_small. apply Int.same_if_eq.
  assert (checked : ((128 <=? byte) || Int.eq
      (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr (Z.lor byte ((if is_odd then 1 else 0) * 128)))))
      (Int.repr (byte + 128 * (if is_odd then 1 else 0))))%bool = true).
  { apply (every_byte (fun byte => (128 <=? byte) || Int.eq
      (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr (Z.lor byte ((if is_odd then 1 else 0) * 128)))))
      (Int.repr (byte + 128 * (if is_odd then 1 else 0))))%bool);
      [destruct is_odd; vm_compute; reflexivity | unfold fits_byte; lia]. }
  replace (128 <=? byte) with false in checked by lia. exact checked.
Qed.

Lemma point_bits_of_byte : forall byte, fits_byte byte ->
  Int.zero_ext 8 (Int.and (Int.repr byte) (Int.repr 129)) = Int.repr (128 * (byte / 128) + byte mod 2).
Proof.
  intros byte is_byte. apply Int.same_if_eq.
  now apply (every_byte (fun byte => Int.eq (Int.zero_ext 8 (Int.and (Int.repr byte) (Int.repr 129)))
                                       (Int.repr (128 * (byte / 128) + byte mod 2)))).
Qed.

Lemma response_bit_of_byte : forall byte, fits_byte byte ->
  Int.zero_ext 8 (Int.shru (Int.and (Int.repr byte) (Int.repr 2)) (Int.repr 1)) = Int.repr (byte / 2 mod 2).
Proof.
  intros byte is_byte. apply Int.same_if_eq.
  now apply (every_byte (fun byte => Int.eq (Int.zero_ext 8 (Int.shru (Int.and (Int.repr byte) (Int.repr 2))
    (Int.repr 1)))
                                       (Int.repr (byte / 2 mod 2)))).
Qed.

(* The bit of s falls on a bit that is zero. *)
Lemma joined_byte : forall byte high_bit, fits_byte byte -> byte mod 128 / 2 = 0 -> 0 <= high_bit <= 1 ->
  Int.zero_ext 8 (Int.or (Int.repr byte) (Int.shl (Int.repr high_bit) (Int.repr 1))) = Int.repr (byte + 2 * high_bit).
Proof.
  intros byte high_bit is_byte no_reserved is_bit. apply Int.same_if_eq.
  assert (is_known : byte = 0 \/ byte = 1 \/ byte = 128 \/ byte = 129) 
    by (unfold fits_byte in is_byte; Z.to_euclidean_division_equations; lia).
  assert (high_bit = 0 \/ high_bit = 1) as [->| ->] by lia; destruct is_known as [->|[->|[->| ->]]]; reflexivity.
Qed.

(* What a test of the first byte tells. *)
Lemma reserved_bits_are_set : forall bytes, fits_byte (Znth 0 bytes) ->
  Int.and (Int.repr (Znth 0 bytes)) (Int.repr 126) <> Int.repr 0 -> has_reserved_bits bytes = true.
Proof.
  intros bytes is_byte not_zero. unfold has_reserved_bits. rewrite <- (reserved_bits_of_byte _ is_byte).
  now rewrite Int.eq_false.
Qed.

Lemma reserved_bits_are_clear : forall bytes, fits_byte (Znth 0 bytes) ->
  Int.and (Int.repr (Znth 0 bytes)) (Int.repr 126) = Int.repr 0 -> has_reserved_bits bytes = false.
Proof.
  intros bytes is_byte is_zero. unfold has_reserved_bits. rewrite <- (reserved_bits_of_byte _ is_byte), is_zero.
  reflexivity.
Qed.

(* A first byte in the place of another one. *)
Lemma first_byte_replaced : forall bytes count first, Zlength bytes = count -> 1 <= count ->
  upd_Znth 0 (byte_values bytes) (Vint (Int.repr first)) = byte_values (first :: sublist 1 count bytes).
Proof.
  intros bytes count first has_count not_empty. destruct bytes as [|old tail]; [rewrite Zlength_nil in has_count; lia|].
  rewrite Zlength_cons in has_count. rewrite sublist_1_cons, sublist_same by lia.
  change (byte_values (old :: tail)) with (byte_values [old] ++ byte_values tail).
  rewrite upd_Znth_app1 by (unfold byte_values; rewrite Zlength_map; change (Zlength [old]) with 1; lia). reflexivity.
Qed.

Lemma coordinate_bytes_fit : forall bytes, Zlength bytes = 66 -> Forall fits_byte bytes ->
  Zlength (Znth 0 bytes mod 128 :: sublist 1 66 bytes) = 66 /\
  Forall fits_byte (Znth 0 bytes mod 128 :: sublist 1 66 bytes).
Proof.
  intros bytes has_sixty_six all_fit. split.
  - rewrite Zlength_cons, Zlength_sublist by lia. reflexivity.
  - constructor; [|now apply Forall_sublist]. unfold fits_byte.
    pose proof (Z.mod_pos_bound (Znth 0 bytes) 128 ltac:(lia)). lia.
Qed.

(* ---- 66 bytes and their number ---- *)

Lemma bytes_of_their_number : forall bytes, Forall fits_byte bytes ->
  bytes_of_number (Zlength bytes) (big_endian_value bytes) = bytes.
Proof.
  induction bytes as [|byte front IH] using rev_ind; intros all_fit; [reflexivity|].
  apply Forall_app in all_fit as [front_fits last_fits]. inversion last_fits as [|? ? byte_fits]; subst.
  rewrite Zlength_app, big_endian_value_app. change (Zlength [byte]) with 1. change (8 * 1) with 8.
  replace (big_endian_value [byte]) with byte by reflexivity.
  rewrite bytes_of_number_successor by apply Zlength_nonneg. unfold fits_byte in byte_fits.
  rewrite Z.div_add_l, Z.div_small, Z.add_0_r by lia.
  rewrite Z.add_comm, Z.mod_add, Z.mod_small by lia. now rewrite IH.
Qed.

Lemma value_with_first_byte : forall first tail, Zlength tail = 65 ->
  big_endian_value (first :: tail) = first * 2 ^ 520 + big_endian_value tail.
Proof.
  intros first tail has_sixty_five. change (first :: tail) with ([first] ++ tail).
  rewrite big_endian_value_app, has_sixty_five. reflexivity.
Qed.

Lemma prime_is_below : field_prime < 2 ^ 521.
Proof. reflexivity. Qed.

(* The bytes of x with the parity of y in the first one are the encoding. *)
Lemma encoding_from_coordinate : forall numbers x y,
  Zlength numbers = 66 -> Forall fits_byte numbers -> big_endian_value numbers = x mod field_prime ->
  Znth 0 numbers < 2 /\
  upd_Znth 0 (byte_values numbers) (Vint (Int.repr (Znth 0 numbers + 128 * (if is_odd y then 1 else 0))))
  = byte_values (point_encoding (x, y)).
Proof.
  intros numbers x y has_sixty_six all_fit is_x.
  destruct numbers as [|first tail]; [discriminate has_sixty_six|]. rewrite Zlength_cons in has_sixty_six.
  inversion all_fit as [|? ? first_fits tail_fits]; subst. unfold fits_byte in first_fits.
  change (Znth 0 (first :: tail)) with first.
  rewrite value_with_first_byte in is_x by lia.
  pose proof (big_endian_value_fits tail tail_fits) as tail_value_fits.
  replace (Zlength tail) with 65 in tail_value_fits by lia. change (2 ^ (8 * 65)) with (2 ^ 520) in tail_value_fits.
  assert (x_fits : 0 <= x mod field_prime < field_prime) by (apply Z.mod_pos_bound; reflexivity).
  pose proof prime_is_below as below. change (2 ^ 521) with (2 * 2 ^ 520) in below.
  assert (0 < 2 ^ 520) by reflexivity.
  assert (first_is_small : first < 2) by nia.
  split; [exact first_is_small|].
  set (parity := if is_odd y then 1 else 0).
  assert (parity_is : y mod field_prime mod 2 = parity).
  { unfold parity, is_odd. pose proof (Z.mod_pos_bound (y mod field_prime) 2 ltac:(lia)).
    destruct (Z.eqb_spec (y mod field_prime mod 2) 1); lia. }
  assert (0 <= parity <= 1) by (unfold parity; destruct (is_odd y); lia).
  change (upd_Znth 0 (byte_values (first :: tail)) (Vint (Int.repr (first + 128 * parity))))
    with (upd_Znth 0 (byte_values [first] ++ byte_values tail) (Vint (Int.repr (first + 128 * parity)))).
  rewrite upd_Znth_app1 by (unfold byte_values; rewrite Zlength_map; change (Zlength [first]) with 1; lia).
  change (upd_Znth 0 (byte_values [first]) (Vint (Int.repr (first + 128 * parity))) ++ byte_values tail)
    with (byte_values ((first + 128 * parity) :: tail)).
  f_equal. unfold point_encoding. cbn [fst snd]. rewrite parity_is.
  assert (new_fits : Forall fits_byte ((first + 128 * parity) :: tail))
    by (constructor; [unfold fits_byte; lia | exact tail_fits]).
  rewrite <- (bytes_of_their_number _ new_fits), Zlength_cons.
  replace (Z.succ (Zlength tail)) with 66 by lia. f_equal.
  rewrite value_with_first_byte by lia. rewrite <- is_x.
  change (2 ^ 527) with (128 * 2 ^ 520). ring.
Qed.
