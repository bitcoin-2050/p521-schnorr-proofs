(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The three tables of a verification, 520 points that the source writes in `src/precomputed_tables.h`: they are what
   the promises of the multiplication ask of the memory, and they pass the test of `TableNumbers.v`. Without this
   file, a wrong byte in a table would be refused by no proof. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Specs Constants PointFormulas PointMemory PointSpecs
  MultiplicationFormulas TableNumbers MultiplicationSpecs.
Local Open Scope Z_scope.

(* ---- The points that the source writes ---- *)

(* The number of a 64-bit word that the source writes. *)
Definition written_limb (datum : init_data) : Z :=
  match datum with Init_int64 word => Int64.unsigned word | _ => 0 end.

(* `count` points: nine limbs for x, then nine for y. *)
Fixpoint written_points (count : nat) (data : list init_data) : list affine_limbs :=
  match count with
  | O => []
  | S others =>
    (map written_limb (firstn 9 data), map written_limb (firstn 9 (skipn 9 data))) :: written_points others (skipn 18 data)
  end.

Definition written_tables : table_limbs :=
  TableLimbs (written_points 256 (gvar_init v_p521_lowest_chunk_table))
    (written_points 256 (gvar_init v_p521_middle_chunk_table)) (written_points 8 (gvar_init v_p521_top_chunk_table)).

(* The numbers of these limbs. *)
Definition point_numbers (limbs : affine_limbs) : affine_numbers := (limbs_value (fst limbs), limbs_value (snd limbs)).
Definition numbers_of_tables (tables : table_limbs) : list (list affine_numbers) :=
  [map point_numbers (lowest_limbs tables); map point_numbers (middle_limbs tables); map point_numbers (top_limbs tables)].
Definition written_numbers : list (list affine_numbers) := numbers_of_tables written_tables.

(* The tables of the source are the odd multiples of G, 2^256 G and 2^512 G: Rocq computes the test. *)
Theorem written_tables_pass : are_tables written_numbers = true.
Proof. rewrite <- are_tables_is. vm_cast_no_check (eq_refl true). Qed.

(* ---- Their limbs ---- *)

(* Nine limbs of 58 bits: an element that the functions of the field can take. *)
Definition has_short_limbs (limbs : list Z) : bool :=
  (Nat.eqb (length limbs) 9 && forallb (fun limb => (0 <=? limb)%Z && (limb <? 2 ^ 58)%Z)%bool limbs)%bool.
Definition is_short_point (point : affine_limbs) : bool := (has_short_limbs (fst point) && has_short_limbs (snd point))%bool.

Lemma short_limbs_are_tight : forall limbs, has_short_limbs limbs = true -> is_tight limbs.
Proof.
  intros limbs is_short. apply andb_prop in is_short. destruct is_short as [has_nine are_short].
  apply Nat.eqb_eq in has_nine. rewrite forallb_forall in are_short.
  split; [rewrite has_nine; reflexivity |]. intros place is_place. unfold limb_count in is_place.
  specialize (are_short (nth (Z.to_nat place) limbs 0) ltac:(apply nth_In; lia)).
  apply andb_prop in are_short. destruct are_short as [is_natural is_below].
  apply Z.leb_le in is_natural. apply Z.ltb_lt in is_below. split; [exact is_natural |].
  apply (Z.lt_le_trans _ (2 ^ 58)); [exact is_below |]. unfold tight_bound. destruct (_ =? _); [apply Z.le_refl |].
  apply Z.pow_le_mono_r; lia.
Qed.

Lemma short_points_hold : forall points, forallb is_short_point points = true ->
  Forall2 affine_holds points (map point_numbers points).
Proof.
  induction points as [| point others they_hold]; intros are_short; [constructor |].
  cbn [forallb] in are_short. apply andb_prop in are_short. destruct are_short as [is_short others_are].
  apply andb_prop in is_short. destruct is_short as [x_short y_short].
  constructor; [split; apply holds_itself, short_limbs_are_tight; assumption | exact (they_hold others_are)].
Qed.

Lemma short_tables_hold : forall tables,
  Zlength (lowest_limbs tables) = 256 -> Zlength (middle_limbs tables) = 256 -> Zlength (top_limbs tables) = 8 ->
  forallb is_short_point (lowest_limbs tables) = true -> forallb is_short_point (middle_limbs tables) = true ->
  forallb is_short_point (top_limbs tables) = true -> tables_hold tables (numbers_of_tables tables).
Proof.
  intros tables lowest_length middle_length top_length lowest_short middle_short top_short.
  split; [exact lowest_length |]. split; [exact middle_length |]. split; [exact top_length |].
  unfold numbers_of_tables. repeat constructor; apply short_points_hold; assumption.
Qed.

(* The limbs of the 520 points of the source are short: Rocq computes that too. *)
Theorem written_tables_hold : tables_hold written_tables written_numbers.
Proof. apply short_tables_hold; vm_compute; reflexivity. Qed.

(* A point as the source writes it. *)
Definition data_of_point (point : affine_limbs) : list init_data :=
  map (fun limb => Init_int64 (Int64.repr limb)) (fst point ++ snd point).
