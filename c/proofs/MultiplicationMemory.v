(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* A sum in progress and a plan in the memory, cut into their parts: the functions of `src/verify_multiply.h` give the
   address of one part to those they call. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Operands Specs PointFormulas PointMemory PointSpecs SignedDigits
  ScalarSpecs MultiplicationFormulas MultiplicationSpecs Entries.
Local Open Scope Z_scope.

(* 257 digits: the tactics of VST must not compute them. *)
Local Opaque signed_digits.

(* ---- A sum: its point, and whether it is started ---- *)

Notation point_of_sum_at address := (field_address sum_type (DOT _point) address).
Definition started_at (sh : share) (sum : running_sum) (address : val) : mpred :=
  (field_at sh sum_type (DOT _is_started) (answer (is_started sum)) address * spacer sh 220 224 address)%logic.

Lemma sum_is_its_parts : forall sh limbs sum address,
  sum_at sh limbs sum address = (jacobian_at sh limbs (point_of_sum_at address) * started_at sh sum address)%logic.
Proof.
  intros. unfold sum_words, started_at, jacobian_lists. unfold_data_at (data_at sh sum_type _ address).
  rewrite (field_at_data_at sh sum_type (DOT _point)). reflexivity.
Qed.

(* ---- Points in an array: with the types written out, Rocq compares them at once ---- *)

Definition other_multiples (sh : share) (index : Z) (values : list three_lists) (table : val) : mpred :=
  other_entries sh jacobian_type 8 index (values : list (reptype jacobian_type)) table.
Definition multiples_beside_two (sh : share) (index : Z) (values : list three_lists) (table : val) : mpred :=
  entries_beside_two sh jacobian_type 8 index (values : list (reptype jacobian_type)) table.
Definition other_points (sh : share) (count index : Z) (values : list two_lists) (table : val) : mpred :=
  other_entries sh affine_type count index (values : list (reptype affine_type)) table.

Lemma multiples_are_entry_and_others : forall (sh : share) (index : Z) (values : list three_lists) (table : val),
  0 <= index < 8 -> Zlength values = 8 ->
  data_at sh multiples_type values table
  = (data_at sh jacobian_type (Znth index values) (entry_address jacobian_type 8 index table) *
     other_multiples sh index values table)%logic.
Proof. intros sh index values table is_index has_length.
  exact_no_check (array_is_entry_and_others sh jacobian_type 8 index values table is_index has_length). Qed.

Lemma other_multiples_after_writing : forall (sh : share) (index : Z) (values : list three_lists) (written : three_lists)
    (table : val),
  0 <= index < 8 -> Zlength values = 8 ->
  other_multiples sh index (upd_Znth index values written) table = other_multiples sh index values table.
Proof. intros sh index values written table is_index has_length.
  exact_no_check (other_entries_after_writing sh jacobian_type 8 index values written table is_index has_length). Qed.

Lemma multiples_are_two_entries_and_others : forall (sh : share) (index : Z) (values : list three_lists) (table : val),
  1 <= index < 8 -> Zlength values = 8 ->
  data_at sh multiples_type values table
  = (data_at sh jacobian_type (Znth index values) (entry_address jacobian_type 8 index table) *
     data_at sh jacobian_type (Znth (index - 1) values) (entry_address jacobian_type 8 (index - 1) table) *
     multiples_beside_two sh index values table)%logic.
Proof. intros sh index values table is_index has_length.
  exact_no_check (array_is_two_entries_and_others sh jacobian_type 8 index values table is_index has_length). Qed.

Lemma multiples_beside_two_after_writing : forall (sh : share) (index : Z) (values : list three_lists)
    (written : three_lists) (table : val),
  1 <= index < 8 -> Zlength values = 8 ->
  multiples_beside_two sh index (upd_Znth index values written) table = multiples_beside_two sh index values table.
Proof. intros sh index values written table is_index has_length.
  exact_no_check (two_entries_after_writing sh jacobian_type 8 index values written table is_index has_length). Qed.

Lemma points_are_entry_and_others : forall (sh : share) (count index : Z) (values : list two_lists) (table : val),
  0 <= index < count -> Zlength values = count ->
  data_at sh (tarray affine_type count) values table
  = (data_at sh affine_type (Znth index values) (entry_address affine_type count index table) *
     other_points sh count index values table)%logic.
Proof. intros sh count index values table is_index has_length.
  exact_no_check (array_is_entry_and_others sh affine_type count index values table is_index has_length). Qed.

(* A table whose first entries are written, and the others not yet. *)
Definition table_so_far (multiples : list jacobian_limbs) : list three_lists :=
  multiples_words multiples ++ Zrepeat empty_jacobian (8 - Zlength multiples).

Lemma empty_table : forall sh table, data_at_ sh multiples_type table = data_at sh multiples_type (table_so_far []) table.
Proof. reflexivity. Qed.

(* ---- The digits of the chunks, one row for each ---- *)

Lemma Znth_any_default : forall (value_type : Type) (first second : value_type) index (values : list value_type),
  0 <= index < Zlength values -> @Znth value_type first index values = @Znth value_type second index values.
Proof.
  intros value_type first second index values is_index. unfold Znth. destruct (Z_lt_dec index 0); [lia |].
  apply nth_indep. rewrite Zlength_correct in is_index. lia.
Qed.

Definition rows_type : type := tarray digits_type 3.
Notation rows_address plan := (field_address plan_type (DOT _chunk_digits) plan).
Notation row_address chunk plan := (entry_address digits_type 3 chunk (rows_address plan)).
Definition other_rows (sh : share) (chunk : Z) (rows : list (list val)) (plan : val) : mpred :=
  other_entries sh digits_type 3 chunk (rows : list (reptype digits_type)) (rows_address plan).

Lemma rows_are_row_and_others : forall sh chunk (rows : list (list val)) plan, 0 <= chunk < 3 -> Zlength rows = 3 ->
  rows_at sh rows plan
  = (data_at sh digits_type (Znth chunk rows) (row_address chunk plan) * other_rows sh chunk rows plan)%logic.
Proof.
  intros sh chunk rows plan is_chunk has_length. rewrite rows_at_is, field_at_data_at.
  rewrite (Znth_any_default (list val) _ (default_val digits_type) chunk rows) by lia.
  exact_no_check (array_is_entry_and_others sh digits_type 3 chunk rows (rows_address plan) is_chunk has_length).
Qed.

Lemma other_rows_after_writing : forall sh chunk (rows : list (list val)) written plan,
  0 <= chunk < 3 -> Zlength rows = 3 ->
  other_rows sh chunk (upd_Znth chunk rows written) plan = other_rows sh chunk rows plan.
Proof.
  intros sh chunk rows written plan is_chunk has_length.
  exact_no_check (other_entries_after_writing sh digits_type 3 chunk rows written (rows_address plan) is_chunk has_length).
Qed.

(* ---- A plan: the multiples of the point, its digits, the rows of the chunks, and how many places there are ---- *)

Notation multiples_address plan := (field_address plan_type (DOT _point_table) plan).
Notation digits_address plan := (field_address plan_type (DOT _point_digits) plan).

Lemma plan_is_its_parts : forall sh (multiples : list three_lists) (digits : list val) (rows : list (list val)) (count : val)
    plan,
  data_at sh plan_type (multiples, (digits, (rows, count))) plan
  = (data_at sh multiples_type multiples (multiples_address plan) * data_at sh digits_type digits (digits_address plan) *
     rows_at sh rows plan * field_at sh plan_type (DOT _digit_count) count plan)%logic.
Proof.
  intros. rewrite rows_at_is. unfold_data_at (data_at sh plan_type _ plan).
  rewrite (field_at_data_at sh plan_type (DOT _point_table)), (field_at_data_at sh plan_type (DOT _point_digits)).
  rewrite <- !sepcon_assoc. reflexivity.
Qed.

Definition empty_row : list val := default_val digits_type.
Lemma empty_plan : forall sh plan,
  data_at_ sh plan_type plan
  = data_at sh plan_type (table_so_far [], (empty_row, (Zrepeat empty_row 3, Vundef))) plan.
Proof. reflexivity. Qed.

(* A digit is a number of 16 bits: a cast to this type keeps it. *)
Lemma digit_kept_by_cast : forall digit, is_small_digit digit -> Int.sign_ext 16 (Int.repr digit) = Int.repr digit.
Proof.
  intros digit is_small. unfold is_small_digit in is_small. change (2 ^ 15) with 32768 in is_small.
  pose proof (Int.sign_ext_range 16 (Int.repr digit) ltac:(split; reflexivity)) as is_in_range.
  change (two_p (16 - 1)) with 32768 in is_in_range.
  destruct (Int.eqmod_sign_ext 16 (Int.repr digit) ltac:(split; reflexivity)) as [turns same].
  change (two_p 16) with 65536 in same.
  rewrite Int.unsigned_repr_eq in same. change Int.modulus with (65536 * 65536) in same.
  pose proof (Z.div_mod digit (65536 * 65536) ltac:(lia)) as is_split.
  assert (is_digit : Int.signed (Int.sign_ext 16 (Int.repr digit)) = digit) by lia.
  rewrite <- (Int.repr_signed (Int.sign_ext 16 (Int.repr digit))). now rewrite is_digit.
Qed.

(* A branch that the values of the test do not take. *)
Ltac no_such_case :=
  match goal with
  | wrong : _ = _ |- _ => discriminate wrong
  | wrong : _ <> _ |- _ => exfalso; apply wrong; reflexivity
  end.

(* CompCert starts a function by cutting a digit it receives to 16 bits, on the systems where the caller may leave
   anything above them: Linux on 64-bit ARM. On macOS it adds nothing. A proof that calls this tactic holds for both. *)
Ltac digit_cut_to_its_size is_small :=
  lazymatch goal with
  | |- semax _ _ (Ssequence (Sset ?digit (Ecast (Etempvar ?digit tshort) tshort)) _) _ =>
      forward; rewrite digit_kept_by_cast by exact is_small
  | |- _ => idtac
  end.
