(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The lanes of theta while the library computes it in place, column after column and row after row. *)

Require Import VST.floyd.proofauto.
From P521SchnorrC Require Import SpecificationShake SpongeBytes Program KeccakValues.
Local Open Scope Z_scope.

Local Arguments Z.pow : simpl never.

Lemma column_parity_mod (lanes : list Z) (x : nat) : column_parity lanes (x mod 5) = column_parity lanes x.
Proof. unfold column_parity, lane_at. now rewrite !Nat.mod_mod by lia. Qed.

(* The parity of column x of 25 lanes, as the library reads it: places x, x + 5, ..., x + 20. *)
Lemma column_parity_Znth (lanes : list Z) (x : Z) :
  0 <= x < 5 ->
  column_parity lanes (Z.to_nat x) = Z.lxor (Z.lxor (Z.lxor (Z.lxor (Znth x lanes) (Znth (x + 5) lanes))
    (Znth (x + 10) lanes)) (Znth (x + 15) lanes)) (Znth (x + 20) lanes).
Proof.
  intros is_column. unfold column_parity. rewrite !lane_at_Znth.
  rewrite Nat.mod_small by lia. simpl Nat.modulo.
  repeat f_equal; lia.
Qed.

(* Place column + 5 row is in this column and this row. *)
Lemma place_of_column_row (column row : Z) :
  0 <= column < 5 -> (column + 5 * row) mod 5 = column /\ (column + 5 * row) / 5 = row.
Proof.
  intros is_column. split.
  - rewrite Z.mul_comm, Z.mod_add, Z.mod_small; lia.
  - rewrite Z.mul_comm, Z.div_add, Z.div_small; lia.
Qed.

(* The lanes once theta has corrected the columns below `columns`, and the rows below `rows` of the
   next one. *)
Definition theta_partial (lanes : list Z) (columns rows : Z) : list Z :=
  map (fun place => let at_place := Z.of_nat place in
    if ((at_place mod 5 <? columns) || ((at_place mod 5 =? columns) && (at_place / 5 <? rows)))%bool
    then Znth at_place (theta lanes) else Znth at_place lanes) (seq 0 25).

Lemma theta_partial_Zlength (lanes : list Z) (columns rows : Z) : Zlength (theta_partial lanes columns rows) = 25.
Proof. unfold theta_partial. now rewrite Zlength_map, Zlength_correct, length_seq. Qed.

Lemma theta_partial_Znth (lanes : list Z) (columns rows place : Z) :
  0 <= place < 25 ->
  Znth place (theta_partial lanes columns rows) =
  if ((place mod 5 <? columns) || ((place mod 5 =? columns) && (place / 5 <? rows)))%bool
  then Znth place (theta lanes) else Znth place lanes.
Proof.
  intros is_place. unfold theta_partial. rewrite Znth_nth_lane by lia. rewrite nth_map_seq by lia.
  now rewrite Z2Nat.id by lia.
Qed.

Lemma theta_partial_start (lanes : list Z) : Zlength lanes = 25 -> theta_partial lanes 0 0 = lanes.
Proof.
  intros has_length. apply Znth_eq_ext; [now rewrite theta_partial_Zlength |].
  intros place is_place. rewrite theta_partial_Zlength in is_place.
  rewrite theta_partial_Znth by exact is_place.
  replace ((place mod 5 <? 0) || ((place mod 5 =? 0) && (place / 5 <? 0)))%bool with false; [reflexivity |].
  symmetry. apply orb_false_intro; [apply Z.ltb_ge; apply Z.mod_pos_bound; lia |].
  apply andb_false_intro2, Z.ltb_ge, Z.div_pos; lia.
Qed.

Lemma theta_partial_end (lanes : list Z) : Zlength lanes = 25 -> theta_partial lanes 5 0 = theta lanes.
Proof.
  intros has_length. apply Znth_eq_ext.
  - rewrite theta_partial_Zlength. unfold theta, state_of_lanes. now rewrite Zlength_map, Zlength_correct, length_seq.
  - intros place is_place. rewrite theta_partial_Zlength in is_place.
    rewrite theta_partial_Znth by exact is_place.
    replace (place mod 5 <? 5) with true; [reflexivity |].
    symmetry. apply Z.ltb_lt, Z.mod_pos_bound. lia.
Qed.

Lemma theta_partial_next_column (lanes : list Z) (column : Z) :
  0 <= column < 5 -> theta_partial lanes column 5 = theta_partial lanes (column + 1) 0.
Proof.
  intros is_column. apply Znth_eq_ext; [now rewrite !theta_partial_Zlength |].
  intros place is_place. rewrite theta_partial_Zlength in is_place.
  rewrite !theta_partial_Znth by exact is_place. f_equal.
  assert (place / 5 < 5) by (apply Z.div_lt_upper_bound; lia).
  assert (place / 5 >= 0) by (apply Z.le_ge, Z.div_pos; lia).
  destruct (Z.lt_trichotomy (place mod 5) column) as [is_below | [is_here | is_above]].
  - rewrite (proj2 (Z.ltb_lt _ _) is_below), (proj2 (Z.ltb_lt (place mod 5) (column + 1))) by lia. reflexivity.
  - rewrite is_here, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_lt (place / 5) 5)), (proj2 (Z.ltb_lt column (column + 1)))
      by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (place mod 5) column)), (proj2 (Z.eqb_neq (place mod 5) column)) by lia.
    destruct (Z.eq_dec (place mod 5) (column + 1)) as [is_next | is_further].
    + rewrite is_next, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_ge (place / 5) 0)) by lia. reflexivity.
    + rewrite (proj2 (Z.ltb_ge (place mod 5) (column + 1))), (proj2 (Z.eqb_neq (place mod 5) (column + 1))) by lia.
      reflexivity.
Qed.

(* One more lane of the column, corrected. *)
Lemma theta_partial_next_row (lanes : list Z) (column row : Z) :
  0 <= column < 5 -> 0 <= row < 5 ->
  upd_Znth (column + 5 * row) (theta_partial lanes column row) (Znth (column + 5 * row) (theta lanes)) =
  theta_partial lanes column (row + 1).
Proof.
  intros is_column is_row. apply Znth_eq_ext.
  - now rewrite upd_Znth_Zlength, !theta_partial_Zlength by (rewrite theta_partial_Zlength; lia).
  - intros place is_place. rewrite upd_Znth_Zlength, theta_partial_Zlength in is_place
      by (rewrite theta_partial_Zlength; lia).
    destruct (Z.eq_dec place (column + 5 * row)) as [is_written | is_other].
    + subst place. rewrite upd_Znth_same by (rewrite theta_partial_Zlength; lia).
      rewrite theta_partial_Znth by lia.
      destruct (place_of_column_row column row is_column) as [is_in_column is_in_row].
      rewrite is_in_column, is_in_row.
      rewrite Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_lt row (row + 1))) by lia. reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?theta_partial_Zlength; lia).
      rewrite !theta_partial_Znth by exact is_place. f_equal.
      destruct (Z.eq_dec (place mod 5) column) as [is_here | is_elsewhere].
      * rewrite is_here, Z.ltb_irrefl, Z.eqb_refl, !orb_false_l, !andb_true_l.
        assert (place / 5 <> row).
        { intros is_row_too. apply is_other. rewrite (Z.div_mod place 5) by lia. lia. }
        destruct (Z.lt_ge_cases (place / 5) row).
        -- rewrite (proj2 (Z.ltb_lt (place / 5) row)), (proj2 (Z.ltb_lt (place / 5) (row + 1))) by lia. reflexivity.
        -- rewrite (proj2 (Z.ltb_ge (place / 5) row)), (proj2 (Z.ltb_ge (place / 5) (row + 1))) by lia. reflexivity.
      * rewrite (proj2 (Z.eqb_neq (place mod 5) column)) by exact is_elsewhere. reflexivity.
Qed.

(* The lane that is corrected next has not changed yet. *)
Lemma theta_partial_unchanged (lanes : list Z) (column row : Z) :
  0 <= column < 5 -> 0 <= row < 5 ->
  Znth (column + 5 * row) (theta_partial lanes column row) = Znth (column + 5 * row) lanes.
Proof.
  intros is_column is_row. rewrite theta_partial_Znth by lia.
  destruct (place_of_column_row column row is_column) as [is_in_column is_in_row].
  rewrite is_in_column, is_in_row.
  rewrite Z.ltb_irrefl, Z.eqb_refl, Z.ltb_irrefl. reflexivity.
Qed.

(* The corrected lane, as the library computes it. *)
Lemma theta_lane_of_column (lanes : list Z) (column row : Z) :
  0 <= column < 5 -> 0 <= row < 5 ->
  Znth (column + 5 * row) (theta lanes) = Z.lxor (Znth (column + 5 * row) lanes) (theta_correction lanes (Z.to_nat column)).
Proof.
  intros is_column is_row. rewrite theta_Znth by lia. do 2 f_equal.
  apply Nat2Z.inj. rewrite Nat2Z.inj_mod, !Z2Nat.id by lia.
  now destruct (place_of_column_row column row is_column).
Qed.

(* The parities of the columns below `count`, as the library writes them. *)
Definition parities_upto (lanes : list Z) (count : Z) : list val :=
  map (fun column => Vlong (Int64.repr (column_parity lanes column))) (seq 0 (Z.to_nat count)).

Lemma parities_upto_Zlength (lanes : list Z) (count : Z) : 0 <= count -> Zlength (parities_upto lanes count) = count.
Proof. intros is_count. unfold parities_upto. rewrite Zlength_map, Zlength_correct, length_seq. lia. Qed.

Lemma parities_upto_next (lanes : list Z) (count : Z) :
  0 <= count ->
  parities_upto lanes (count + 1) = parities_upto lanes count ++ [Vlong (Int64.repr (column_parity lanes (Z.to_nat count)))].
Proof.
  intros is_count. unfold parities_upto. rewrite Z2Nat.inj_add, seq_app, map_app by lia. reflexivity.
Qed.

Lemma parities_upto_Znth (lanes : list Z) (count column : Z) :
  0 <= column < count ->
  Znth column (parities_upto lanes count) = Vlong (Int64.repr (column_parity lanes (Z.to_nat column))).
Proof.
  intros is_column. unfold parities_upto. rewrite Znth_map by (rewrite Zlength_correct, length_seq; lia).
  do 3 f_equal. unfold Znth. destruct (Z_lt_dec column 0); [lia |]. rewrite seq_nth by lia. reflexivity.
Qed.

(* The natural number of a place below 5, as the library computes it on words. *)
Lemma nat_of_place (column shift : Z) :
  0 <= column < 5 -> 0 <= shift ->
  Z.to_nat ((column + shift) mod 5) = ((Z.to_nat column + Z.to_nat shift) mod 5)%nat.
Proof.
  intros is_column is_shift. apply Nat2Z.inj.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_add, !Z2Nat.id by (try apply Z.mod_pos_bound; lia). reflexivity.
Qed.

(* The correction of a column, as the library computes it from the parities. *)
Lemma correction_value (lanes : list Z) (column : Z) :
  0 <= column < 5 ->
  Int64.xor (Int64.repr (column_parity lanes (Z.to_nat ((column + 5 - 1) mod 5))))
    (Int64.repr (rotate_left (column_parity lanes (Z.to_nat ((column + 1) mod 5))) (Z.to_nat 1))) =
  Int64.repr (theta_correction lanes (Z.to_nat column)).
Proof.
  intros is_column. rewrite xor64_repr. unfold theta_correction.
  replace (column + 5 - 1) with (column + 4) by lia.
  rewrite !nat_of_place, !column_parity_mod by lia. reflexivity.
Qed.

(* A word written in the memory is a number written in the list. *)
Lemma words_upd (numbers : list Z) (place value : Z) :
  upd_Znth place (words numbers) (Vlong (Int64.repr value)) = words (upd_Znth place numbers value).
Proof.
  unfold words. change (Vlong (Int64.repr value)) with ((fun number : Z => Vlong (Int64.repr number)) value).
  apply upd_Znth_map.
Qed.

(* ---- Rho and pi ---- *)

(* A property of every place of the state, checked place by place. *)
Lemma every_place (property : Z -> Prop) :
  Forall property (map Z.of_nat (seq 0 25)) -> forall place, 0 <= place < 25 -> property place.
Proof.
  intros all_places place is_place.
  rewrite Forall_forall in all_places. apply all_places.
  apply in_map_iff. exists (Z.to_nat place). split; [lia |]. apply in_seq. lia.
Qed.

(* Where the library writes the lane at `place`: lane (x, y) goes to (y, 2 x + 3 y). *)
Definition moved_place (place : Z) : Z := place / 5 + 5 * ((2 * (place mod 5) + 3 * (place / 5)) mod 5).

(* The lane that lands at `destination`. *)
Definition source_place (destination : Z) : Z := (destination mod 5 + 3 * (destination / 5)) mod 5 + 5 * (destination mod 5).

(* A test of every place, computed. *)
Lemma every_place_test (test : Z -> bool) :
  forallb test (map Z.of_nat (seq 0 25)) = true -> forall place, 0 <= place < 25 -> test place = true.
Proof.
  intros all_pass. apply every_place. rewrite Forall_forall. intros place is_in.
  rewrite forallb_forall in all_pass. exact (all_pass place is_in).
Qed.

Lemma moved_place_bound (place : Z) : 0 <= place < 25 -> 0 <= moved_place place < 25.
Proof.
  intros is_place. pose proof (every_place_test (fun place => (0 <=? moved_place place) && (moved_place place <? 25))%bool
    ltac:(vm_compute; reflexivity) place is_place) as passes.
  apply andb_prop in passes. destruct passes as [is_above is_below]. apply Z.leb_le in is_above. apply Z.ltb_lt in is_below.
  lia.
Qed.

Lemma source_place_bound (place : Z) : 0 <= place < 25 -> 0 <= source_place place < 25.
Proof.
  intros is_place. pose proof (every_place_test (fun place => (0 <=? source_place place) && (source_place place <? 25))%bool
    ltac:(vm_compute; reflexivity) place is_place) as passes.
  apply andb_prop in passes. destruct passes as [is_above is_below]. apply Z.leb_le in is_above. apply Z.ltb_lt in is_below.
  lia.
Qed.

Lemma source_of_moved_place (place : Z) : 0 <= place < 25 -> source_place (moved_place place) = place.
Proof.
  intros is_place. apply Z.eqb_eq.
  exact (every_place_test (fun place => source_place (moved_place place) =? place) ltac:(vm_compute; reflexivity)
    place is_place).
Qed.

Lemma moved_of_source_place (place : Z) : 0 <= place < 25 -> moved_place (source_place place) = place.
Proof.
  intros is_place. apply Z.eqb_eq.
  exact (every_place_test (fun place => moved_place (source_place place) =? place) ltac:(vm_compute; reflexivity)
    place is_place).
Qed.

(* The lane of pi (rho lanes) where the lane at `place` lands: that lane, rotated by its offset. *)
Lemma pi_rho_moved_place (lanes : list Z) (place : Z) :
  0 <= place < 25 ->
  Znth (moved_place place) (pi (rho lanes)) =
  rotate_left (Znth place lanes) (rho_offset (Z.to_nat place mod 5) (Z.to_nat place / 5)).
Proof.
  intros is_place. unfold pi.
  rewrite Znth_state_of_lanes by (apply moved_place_bound; exact is_place).
  revert place is_place. apply every_place.
  cbn [map seq Z.of_nat Pos.of_succ_nat Pos.succ].
  repeat (apply Forall_cons; [reflexivity |]). apply Forall_nil.
Qed.

(* The memory of the moved lanes, once the columns below `columns`, and the rows below `rows` of the
   next one, are written. *)
Definition is_written (columns rows place : Z) : bool :=
  ((place mod 5 <? columns) || ((place mod 5 =? columns) && (place / 5 <? rows)))%bool.

Definition moved_partial (lanes : list Z) (columns rows : Z) : list val :=
  map (fun destination => let at_destination := Z.of_nat destination in
    if is_written columns rows (source_place at_destination)
    then Vlong (Int64.repr (Znth at_destination (pi (rho lanes)))) else Vundef) (seq 0 25).

Lemma moved_partial_Zlength (lanes : list Z) (columns rows : Z) : Zlength (moved_partial lanes columns rows) = 25.
Proof. unfold moved_partial. now rewrite Zlength_map, Zlength_correct, length_seq. Qed.

Lemma moved_partial_Znth (lanes : list Z) (columns rows destination : Z) :
  0 <= destination < 25 ->
  Znth destination (moved_partial lanes columns rows) =
  if is_written columns rows (source_place destination)
  then Vlong (Int64.repr (Znth destination (pi (rho lanes)))) else Vundef.
Proof.
  intros is_destination. unfold moved_partial.
  rewrite Znth_map by (rewrite Zlength_correct, length_seq; lia).
  replace (Znth destination (seq 0 25)) with (Z.to_nat destination).
  - now rewrite Z2Nat.id by lia.
  - unfold Znth. destruct (Z_lt_dec destination 0); [lia |]. rewrite seq_nth by lia. reflexivity.
Qed.

Lemma moved_partial_start (lanes : list Z) : moved_partial lanes 0 0 = Zrepeat Vundef 25.
Proof.
  apply Znth_eq_ext; [now rewrite moved_partial_Zlength |].
  intros destination is_destination. rewrite moved_partial_Zlength in is_destination.
  rewrite moved_partial_Znth, Znth_Zrepeat by lia. unfold is_written.
  pose proof (source_place_bound destination is_destination).
  replace (source_place destination mod 5 <? 0) with false by (symmetry; apply Z.ltb_ge, Z.mod_pos_bound; lia).
  replace (source_place destination / 5 <? 0) with false by (symmetry; apply Z.ltb_ge, Z.div_pos; lia).
  now rewrite andb_false_r.
Qed.

Lemma moved_partial_end (lanes : list Z) : moved_partial lanes 5 0 = words (pi (rho lanes)).
Proof.
  apply Znth_eq_ext.
  - rewrite moved_partial_Zlength. unfold words, pi, state_of_lanes. now rewrite !Zlength_map, Zlength_correct, length_seq.
  - intros destination is_destination. rewrite moved_partial_Zlength in is_destination.
    rewrite moved_partial_Znth, Znth_words by (try (unfold pi, state_of_lanes; rewrite Zlength_map, Zlength_correct, length_seq); lia).
    unfold is_written.
    replace (source_place destination mod 5 <? 5) with true by (symmetry; apply Z.ltb_lt, Z.mod_pos_bound; lia).
    reflexivity.
Qed.

Lemma moved_partial_next_column (lanes : list Z) (column : Z) :
  0 <= column < 5 -> moved_partial lanes column 5 = moved_partial lanes (column + 1) 0.
Proof.
  intros is_column. apply Znth_eq_ext; [now rewrite !moved_partial_Zlength |].
  intros destination is_destination. rewrite moved_partial_Zlength in is_destination.
  rewrite !moved_partial_Znth by exact is_destination. f_equal. unfold is_written.
  pose proof (source_place_bound destination is_destination) as is_source.
  set (source := source_place destination) in *.
  assert (source / 5 < 5) by (apply Z.div_lt_upper_bound; lia).
  assert (source / 5 >= 0) by (apply Z.le_ge, Z.div_pos; lia).
  destruct (Z.lt_trichotomy (source mod 5) column) as [is_below | [is_here | is_above]].
  - rewrite (proj2 (Z.ltb_lt _ _) is_below), (proj2 (Z.ltb_lt (source mod 5) (column + 1))) by lia. reflexivity.
  - rewrite is_here, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_lt (source / 5) 5)), (proj2 (Z.ltb_lt column (column + 1)))
      by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (source mod 5) column)), (proj2 (Z.eqb_neq (source mod 5) column)) by lia.
    destruct (Z.eq_dec (source mod 5) (column + 1)) as [is_next | is_further].
    + rewrite is_next, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_ge (source / 5) 0)) by lia. reflexivity.
    + rewrite (proj2 (Z.ltb_ge (source mod 5) (column + 1))), (proj2 (Z.eqb_neq (source mod 5) (column + 1))) by lia.
      reflexivity.
Qed.

(* One more lane written where it lands. *)
Lemma moved_partial_next_row (lanes : list Z) (column row : Z) :
  0 <= column < 5 -> 0 <= row < 5 ->
  upd_Znth (moved_place (column + 5 * row)) (moved_partial lanes column row)
    (Vlong (Int64.repr (Znth (moved_place (column + 5 * row)) (pi (rho lanes))))) =
  moved_partial lanes column (row + 1).
Proof.
  intros is_column is_row.
  pose proof (moved_place_bound (column + 5 * row) ltac:(lia)) as is_destination.
  apply Znth_eq_ext.
  - now rewrite upd_Znth_Zlength, !moved_partial_Zlength by (rewrite moved_partial_Zlength; lia).
  - intros destination is_place. rewrite upd_Znth_Zlength, moved_partial_Zlength in is_place
      by (rewrite moved_partial_Zlength; lia).
    destruct (Z.eq_dec destination (moved_place (column + 5 * row))) as [is_written_here | is_other].
    + subst destination. rewrite upd_Znth_same by (rewrite moved_partial_Zlength; lia).
      rewrite moved_partial_Znth, source_of_moved_place by lia. unfold is_written.
      destruct (place_of_column_row column row is_column) as [is_in_column is_in_row].
      rewrite is_in_column, is_in_row, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_lt row (row + 1))) by lia.
      reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?moved_partial_Zlength; lia).
      rewrite !moved_partial_Znth by exact is_place. f_equal. unfold is_written.
      pose proof (source_place_bound destination is_place) as is_source.
      assert (source_place destination <> column + 5 * row) as is_other_source.
      { intros is_same. apply is_other. rewrite <- is_same, moved_of_source_place by exact is_place. reflexivity. }
      set (source := source_place destination) in *.
      destruct (Z.eq_dec (source mod 5) column) as [is_here | is_elsewhere].
      * rewrite is_here, Z.ltb_irrefl, Z.eqb_refl, !orb_false_l, !andb_true_l.
        assert (source / 5 <> row).
        { intros is_row_too. apply is_other_source. rewrite (Z.div_mod source 5) by lia. lia. }
        destruct (Z.lt_ge_cases (source / 5) row).
        -- rewrite (proj2 (Z.ltb_lt (source / 5) row)), (proj2 (Z.ltb_lt (source / 5) (row + 1))) by lia. reflexivity.
        -- rewrite (proj2 (Z.ltb_ge (source / 5) row)), (proj2 (Z.ltb_ge (source / 5) (row + 1))) by lia. reflexivity.
      * rewrite (proj2 (Z.eqb_neq (source mod 5) column)) by exact is_elsewhere. reflexivity.
Qed.

(* The place the library computes, and the offset it reads, are those of the specification. *)
Lemma destination_value (column row : Z) :
  0 <= column < 5 -> 0 <= row < 5 ->
  row + 5 * ((2 * column + 3 * row) mod 5) = moved_place (column + 5 * row).
Proof.
  intros is_column is_row. unfold moved_place.
  destruct (place_of_column_row column row is_column) as [is_in_column is_in_row].
  now rewrite is_in_column, is_in_row.
Qed.

Lemma rotate_left_offset_mod (lane : Z) (offset : nat) : rotate_left lane (offset mod 64) = rotate_left lane offset.
Proof. unfold rotate_left. now rewrite Nat.mod_mod by lia. Qed.

(* ---- Chi ---- *)

(* The lanes of chi written once the rows below `rows`, and the columns below `columns` of the next one, are
   done: row after row, as the library writes them. *)
Definition chi_written (rows columns place : Z) : bool :=
  ((place / 5 <? rows) || ((place / 5 =? rows) && (place mod 5 <? columns)))%bool.

Definition chi_partial (lanes : list Z) (rows columns : Z) : list val :=
  map (fun place => let at_place := Z.of_nat place in
    if chi_written rows columns at_place then Vlong (Int64.repr (Znth at_place (chi lanes))) else Vundef) (seq 0 25).

Lemma chi_partial_Zlength (lanes : list Z) (rows columns : Z) : Zlength (chi_partial lanes rows columns) = 25.
Proof. unfold chi_partial. now rewrite Zlength_map, Zlength_correct, length_seq. Qed.

Lemma chi_partial_Znth (lanes : list Z) (rows columns place : Z) :
  0 <= place < 25 ->
  Znth place (chi_partial lanes rows columns) =
  if chi_written rows columns place then Vlong (Int64.repr (Znth place (chi lanes))) else Vundef.
Proof.
  intros is_place. unfold chi_partial.
  rewrite Znth_map by (rewrite Zlength_correct, length_seq; lia).
  replace (Znth place (seq 0 25)) with (Z.to_nat place).
  - now rewrite Z2Nat.id by lia.
  - unfold Znth. destruct (Z_lt_dec place 0); [lia |]. rewrite seq_nth by lia. reflexivity.
Qed.

Lemma chi_partial_end (lanes : list Z) : chi_partial lanes 5 0 = words (chi lanes).
Proof.
  apply Znth_eq_ext.
  - rewrite chi_partial_Zlength. unfold words, chi, state_of_lanes. now rewrite !Zlength_map, Zlength_correct, length_seq.
  - intros place is_place. rewrite chi_partial_Zlength in is_place.
    rewrite chi_partial_Znth, Znth_words by (try (unfold chi, state_of_lanes; rewrite Zlength_map, Zlength_correct, length_seq); lia).
    unfold chi_written. replace (place / 5 <? 5) with true by (symmetry; apply Z.ltb_lt, Z.div_lt_upper_bound; lia).
    reflexivity.
Qed.

Lemma chi_partial_next_row (lanes : list Z) (row : Z) :
  0 <= row < 5 -> chi_partial lanes row 5 = chi_partial lanes (row + 1) 0.
Proof.
  intros is_row. apply Znth_eq_ext; [now rewrite !chi_partial_Zlength |].
  intros place is_place. rewrite chi_partial_Zlength in is_place.
  rewrite !chi_partial_Znth by exact is_place. f_equal. unfold chi_written.
  assert (0 <= place mod 5 < 5) by (apply Z.mod_pos_bound; lia).
  destruct (Z.lt_trichotomy (place / 5) row) as [is_below | [is_here | is_above]].
  - rewrite (proj2 (Z.ltb_lt _ _) is_below), (proj2 (Z.ltb_lt (place / 5) (row + 1))) by lia. reflexivity.
  - rewrite is_here, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_lt (place mod 5) 5)), (proj2 (Z.ltb_lt row (row + 1)))
      by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (place / 5) row)), (proj2 (Z.eqb_neq (place / 5) row)) by lia.
    destruct (Z.eq_dec (place / 5) (row + 1)) as [is_next | is_further].
    + rewrite is_next, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_ge (place mod 5) 0)) by lia. reflexivity.
    + rewrite (proj2 (Z.ltb_ge (place / 5) (row + 1))), (proj2 (Z.eqb_neq (place / 5) (row + 1))) by lia.
      reflexivity.
Qed.

Lemma chi_partial_next_column (lanes : list Z) (row column : Z) :
  0 <= row < 5 -> 0 <= column < 5 ->
  upd_Znth (column + 5 * row) (chi_partial lanes row column) (Vlong (Int64.repr (Znth (column + 5 * row) (chi lanes)))) =
  chi_partial lanes row (column + 1).
Proof.
  intros is_row is_column. apply Znth_eq_ext.
  - now rewrite upd_Znth_Zlength, !chi_partial_Zlength by (rewrite chi_partial_Zlength; lia).
  - intros place is_place. rewrite upd_Znth_Zlength, chi_partial_Zlength in is_place
      by (rewrite chi_partial_Zlength; lia).
    destruct (place_of_column_row column row is_column) as [is_in_column is_in_row].
    destruct (Z.eq_dec place (column + 5 * row)) as [is_written_here | is_other].
    + subst place. rewrite upd_Znth_same by (rewrite chi_partial_Zlength; lia).
      rewrite chi_partial_Znth by lia. unfold chi_written.
      rewrite is_in_column, is_in_row, Z.ltb_irrefl, Z.eqb_refl, (proj2 (Z.ltb_lt column (column + 1))) by lia.
      reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?chi_partial_Zlength; lia).
      rewrite !chi_partial_Znth by exact is_place. f_equal. unfold chi_written.
      destruct (Z.eq_dec (place / 5) row) as [is_here | is_elsewhere].
      * rewrite is_here, Z.ltb_irrefl, Z.eqb_refl, !orb_false_l, !andb_true_l.
        assert (place mod 5 <> column).
        { intros is_column_too. apply is_other. rewrite (Z.div_mod place 5) by lia. lia. }
        destruct (Z.lt_ge_cases (place mod 5) column).
        -- rewrite (proj2 (Z.ltb_lt (place mod 5) column)), (proj2 (Z.ltb_lt (place mod 5) (column + 1))) by lia.
           reflexivity.
        -- rewrite (proj2 (Z.ltb_ge (place mod 5) column)), (proj2 (Z.ltb_ge (place mod 5) (column + 1))) by lia.
           reflexivity.
      * rewrite (proj2 (Z.eqb_neq (place / 5) row)) by exact is_elsewhere. reflexivity.
Qed.

(* The lane of chi, as the library computes it from the row it reads. *)
Lemma chi_lane_of_row (lanes : list Z) (row column : Z) :
  0 <= row < 5 -> 0 <= column < 5 ->
  Znth (column + 5 * row) (chi lanes) =
  Z.lxor (Znth (column + 5 * row) lanes)
    (Z.land (lane_not (Znth ((column + 1) mod 5 + 5 * row) lanes)) (Znth ((column + 2) mod 5 + 5 * row) lanes)).
Proof.
  intros is_row is_column. rewrite chi_Znth by lia.
  destruct (place_of_column_row column row is_column) as [is_in_column is_in_row].
  rewrite is_in_column, is_in_row.
  replace (row * 5 + (column + 1) mod 5) with ((column + 1) mod 5 + 5 * row) by lia.
  replace (row * 5 + (column + 2) mod 5) with ((column + 2) mod 5 + 5 * row) by lia.
  reflexivity.
Qed.

(* ---- Iota and the rounds ---- *)

(* Iota changes the first lane only. *)
Lemma iota_upd (lanes : list Z) (round : nat) :
  Zlength lanes = 25 -> iota lanes round = upd_Znth 0 lanes (Z.lxor (Znth 0 lanes) (round_constant round)).
Proof.
  intros has_length. apply Znth_eq_ext.
  - unfold iota, state_of_lanes. rewrite Zlength_map, Zlength_correct, length_seq, upd_Znth_Zlength; lia.
  - intros place is_place. unfold iota, state_of_lanes in is_place.
    rewrite Zlength_map, Zlength_correct, length_seq in is_place. simpl Z.of_nat in is_place.
    unfold iota. rewrite Znth_state_of_lanes by exact is_place.
    destruct (Z.eq_dec place 0) as [is_first | is_other].
    + subst place. rewrite upd_Znth_same by lia. rewrite lane_at_Znth. reflexivity.
    + rewrite upd_Znth_diff by lia.
      replace (Nat.eqb (Z.to_nat place mod 5) 0 && Nat.eqb (Z.to_nat place / 5) 0)%bool with false.
      * apply lane_at_place. exact is_place.
      * symmetry. apply andb_false_iff.
        destruct (Nat.eq_dec (Z.to_nat place mod 5) 0) as [is_column_zero | is_column_other].
        -- right. apply Nat.eqb_neq. intros is_row_zero. apply is_other.
           assert (Z.to_nat place = 0%nat).
           { rewrite (Nat.div_mod_eq (Z.to_nat place) 5), is_column_zero, is_row_zero. reflexivity. }
           lia.
        -- left. apply Nat.eqb_neq. exact is_column_other.
Qed.

(* The rounds done so far, and one more. *)
Definition rounds_done (lanes : list Z) (count : Z) : list Z := fold_left keccak_round (seq 0 (Z.to_nat count)) lanes.

Lemma rounds_done_next (lanes : list Z) (count : Z) :
  0 <= count -> rounds_done lanes (count + 1) = keccak_round (rounds_done lanes count) (Z.to_nat count).
Proof.
  intros is_count. unfold rounds_done. rewrite Z2Nat.inj_add, seq_app, fold_left_app by lia. reflexivity.
Qed.

Lemma rounds_done_fit (lanes : list Z) (count : Z) : lanes_fit lanes -> lanes_fit (rounds_done lanes count).
Proof.
  unfold rounds_done. generalize (seq 0 (Z.to_nat count)). intros rounds. revert lanes.
  induction rounds as [| round rest are_kept]; intros lanes are_lanes; simpl.
  - exact are_lanes.
  - apply are_kept, keccak_round_fits. exact are_lanes.
Qed.

Lemma rounds_done_all (lanes : list Z) : rounds_done lanes 24 = keccak_f lanes.
Proof. unfold rounds_done, keccak_f. change (Z.to_nat 24) with 24%nat. reflexivity. Qed.

(* ---- Tactics of the proofs of the C ---- *)

(* A load of a word of the state, whose value is a word. *)
Ltac load_word := forward; [entailer!; rewrite Znth_words by lia; exact I |].

(* The address of a field passed to a function is the address of that field. *)
Ltac field_argument :=
  match goal with
  | |- _ |-- !! _ => entailer!; simpl; unfold field_address; repeat rewrite if_true by assumption; reflexivity
  end.
