(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The memory that a program starts with holds the three tables of a verification as the promises of the multiplication
   ask for them: points, each of two elements, from the 64-bit words that the source writes one after the other. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Specs Constants PointFormulas PointMemory PointSpecs
  MultiplicationFormulas MultiplicationSpecs TableConstants.
Local Open Scope logic.
Local Open Scope Z_scope.

(* ---- One point: eighteen words, from any place aligned on 8 bytes ---- *)

Lemma aligned_point_fits : forall block offset,
  (8 | Ptrofs.unsigned offset) -> Ptrofs.unsigned offset + 144 < Ptrofs.modulus ->
  field_compatible affine_type [] (Vptr block offset).
Proof.
  intros block offset is_aligned_place is_inside.
  split3; [exact I | reflexivity | split3]; [exact is_inside | | exact I].
  apply la_env_cs_sound; [reflexivity |].
  change ((true && (Ptrofs.unsigned offset mod 8 =? 0))%bool = true).
  destruct is_aligned_place as [count ->]. now rewrite Z.mod_mul by discriminate.
Qed.

(* The nine words of an element, one after the other. *)
Lemma element_is_nine_words : forall sh (words_of_element : list val) path point,
  field_compatible affine_type [StructField path] point ->
  nested_field_type affine_type [StructField path] = field_element_type ->
  data_at sh field_element_type words_of_element (field_address affine_type [StructField path] point)
  = data_at sh (tarray tulong 9) words_of_element (field_address affine_type [StructField path] point).
Proof.
  intros sh words_of_element path point is_there is_element.
  set (element := field_address affine_type [StructField path] point).
  assert (element_fits : field_compatible field_element_type [] element).
  { rewrite <- is_element. unfold element. rewrite field_compatible_field_address by exact is_there.
    apply field_compatible_nested_field. exact is_there. }
  unfold_data_at (data_at sh field_element_type _ element).
  rewrite field_at_data_at, field_address_offset by auto with field_compatible.
  simpl nested_field_offset. rewrite isptr_offset_val_zero by (destruct element_fits; assumption). reflexivity.
Qed.

Definition point_words (point : affine_limbs) : list val := words (fst point) ++ words (snd point).

Lemma point_in_memory : forall sh (point : affine_limbs) block offset,
  Zlength (fst point) = 9 -> Zlength (snd point) = 9 ->
  (8 | Ptrofs.unsigned offset) -> Ptrofs.unsigned offset + 144 < Ptrofs.modulus ->
  data_at sh (tarray tulong 18) (point_words point) (Vptr block offset)
  |-- data_at sh affine_type (affine_lists point) (Vptr block offset).
Proof.
  intros sh [x y] block offset x_length y_length is_aligned_place is_inside. cbn [fst snd] in *.
  pose proof (aligned_point_fits block offset is_aligned_place is_inside) as fits.
  change (affine_lists (x, y)) with (affine_words (x, y)). rewrite affine_is_its_elements. cbn [fst snd].
  rewrite !element_is_nine_words by (auto with field_compatible || reflexivity).
  unfold point_words. cbn [fst snd].
  rewrite (split2_data_at_Tarray_app 9) by (unfold words; rewrite Zlength_map; assumption).
  change (18 - 9) with 9. rewrite !field_address_offset by auto with field_compatible.
  assert (second_half_is_there : field_compatible0 (tarray tulong 18) [ArraySubsc 9] (Vptr block offset)).
  { split3; [exact I | reflexivity | split3]; [exact is_inside | | split; [exact I | cbn; lia]].
    apply align_compatible_rec_Tarray. intros place is_place. eapply align_compatible_rec_by_value; [reflexivity |].
    apply Z.divide_add_r; [exact is_aligned_place | apply Z.divide_factor_l]. }
  rewrite field_address0_offset by exact second_half_is_there.
  change (nested_field_offset affine_type (DOT _x_coordinate)) with 0.
  rewrite (isptr_offset_val_zero (Vptr block offset)) by exact I. apply derives_refl.
Qed.

(* ---- A table: its points, one after the other ---- *)

Lemma Zlength_point_words : forall point, Zlength (fst point) = 9 -> Zlength (snd point) = 9 ->
  Zlength (point_words point) = 18.
Proof. intros point x_length y_length. unfold point_words, words. rewrite Zlength_app, !Zlength_map. lia. Qed.

Lemma points_in_memory : forall sh points block offset,
  Forall (fun point => Zlength (fst point) = 9 /\ Zlength (snd point) = 9) points ->
  (8 | Ptrofs.unsigned offset) -> Ptrofs.unsigned offset + 144 * Zlength points < Ptrofs.modulus ->
  data_at sh (tarray tulong (18 * Zlength points)) (concat (map point_words points)) (Vptr block offset)
  |-- data_at sh (tarray affine_type (Zlength points)) (map affine_lists points) (Vptr block offset).
Proof.
  intros sh points. induction points as [| point others they_are]; intros block offset have_nine is_aligned_place is_inside.
  - rewrite !data_at_zero_array_eq by (reflexivity || exact I). apply derives_refl.
  - inversion have_nine as [| ? ? [x_length y_length] others_have]; subst.
    pose proof (Zlength_nonneg others) as some_others. rewrite Zlength_cons in *.
    pose proof (Ptrofs.unsigned_range offset) as offset_range.
    assert (others_length : Zlength (concat (map point_words others)) = 18 * Zlength others).
    { clear - others_have. induction others_have as [| next rest [next_x next_y] rest_have same]; [reflexivity |].
      cbn [map concat]. rewrite Zlength_app, Zlength_cons, same, Zlength_point_words by assumption. lia. }
    cbn [map concat]. replace (18 * Z.succ (Zlength others)) with (18 + 18 * Zlength others) by lia.
    replace (Z.succ (Zlength others)) with (1 + Zlength others) by lia.
    change (affine_lists point :: map affine_lists others) with ([affine_words point] ++ map affine_words others).
    assert (words_are_there : field_compatible (tarray tulong (18 + 18 * Zlength others)) [] (Vptr block offset)).
    { split3; [exact I | reflexivity | split3]; [| | exact I].
      - unfold size_compatible. change (sizeof (tarray tulong (18 + 18 * Zlength others)))
          with (8 * Z.max 0 (18 + 18 * Zlength others)). rewrite Z.max_r by lia. lia.
      - apply align_compatible_rec_Tarray. intros place is_place. eapply align_compatible_rec_by_value; [reflexivity |].
        apply Z.divide_add_r; [exact is_aligned_place | apply Z.divide_factor_l]. }
    assert (points_are_there : field_compatible (tarray affine_type (1 + Zlength others)) [] (Vptr block offset)).
    { split3; [exact I | reflexivity | split3]; [| | exact I].
      - unfold size_compatible. change (sizeof (tarray affine_type (1 + Zlength others)))
          with (144 * Z.max 0 (1 + Zlength others)). rewrite Z.max_r by lia. lia.
      - apply align_compatible_rec_Tarray. intros place is_place. apply la_env_cs_sound; [reflexivity |].
        change ((true && ((Ptrofs.unsigned offset + 144 * place) mod 8 =? 0))%bool = true).
        destruct is_aligned_place as [count ->].
        replace (count * 8 + 144 * place) with ((count + 18 * place) * 8) by ring. now rewrite Z.mod_mul by discriminate. }
    rewrite (split2_data_at_Tarray_app 18 (18 + 18 * Zlength others) sh tulong (point_words point)
               (concat (map point_words others))) 
      by first [exact (Zlength_point_words point x_length y_length) | refine (eq_trans others_length _); lia].
    rewrite (split2_data_at_Tarray_app 1 (1 + Zlength others) sh affine_type [affine_words point] (map affine_words others))
      by first [reflexivity | exact (eq_trans (Zlength_map _ _ affine_words others) (eq_sym (Z.add_simpl_l 1 (Zlength others))))].
    rewrite !field_address0_offset by auto with field_compatible.
    replace (1 + Zlength others - 1) with (Zlength others) by lia.
    replace (18 + 18 * Zlength others - 18) with (18 * Zlength others) by lia.
    apply sepcon_derives.
    + erewrite data_at_singleton_array_eq by reflexivity. apply point_in_memory; try assumption. lia.
    + change (nested_field_offset (tarray tulong (18 + 18 * Zlength others)) [ArraySubsc 18]) with 144.
      change (nested_field_offset (tarray affine_type (1 + Zlength others)) [ArraySubsc 1]) with 144.
      change (offset_val 144 (Vptr block offset)) with (Vptr block (Ptrofs.add offset (Ptrofs.repr 144))).
      assert (next : Ptrofs.unsigned (Ptrofs.add offset (Ptrofs.repr 144)) = Ptrofs.unsigned offset + 144).
      { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr 144) by rep_lia. apply Ptrofs.unsigned_repr. rep_lia. }
      apply they_are; [exact others_have | | rewrite next; lia].
      rewrite next. apply Z.divide_add_r; [exact is_aligned_place |]. exists 18. reflexivity.
Qed.

(* ---- The three tables of the program ---- *)

(* A table that the source writes as 64-bit words, eighteen for each point, is an array of these points. *)
Lemma table_in_memory : forall gv name variable (points : list affine_limbs),
  headptr (gv name) -> gvar_volatile variable = false -> gvar_readonly variable = true ->
  gvar_init variable = concat (map data_of_point points) ->
  Forall (fun point => Zlength (fst point) = 9 /\ Zlength (snd point) = 9) points -> Zlength points <= 256 ->
  globvar2pred gv (name, variable)
  |-- data_at Ers (tarray affine_type (Zlength points)) (map affine_lists points) (gv name).
Proof.
  intros gv name variable points alone not_volatile read_only written have_nine is_short.
  assert (as_words : gvar_init variable = map Init_int64 (map Int64.repr (concat (map (fun point => fst point ++ snd point) points)))).
  { rewrite written, map_map, concat_map, map_map. reflexivity. }
  assert (words_are : map Vlong (map Int64.repr (concat (map (fun point => fst point ++ snd point) points)))
                      = concat (map point_words points)).
  { rewrite map_map, concat_map, map_map. f_equal. apply map_ext. intros point. unfold point_words, words. now rewrite map_app. }
  assert (words_length : Zlength (map Int64.repr (concat (map (fun point => fst point ++ snd point) points))) = 18 * Zlength points).
  { rewrite Zlength_map. clear - have_nine. induction have_nine as [| point others [x_length y_length] others_have same]; [reflexivity |].
    cbn [map concat]. rewrite Zlength_app, Zlength_app, Zlength_cons, same. rewrite x_length, y_length.
    exact (eq_trans (Z.add_comm 18 _) (eq_sym (Z.mul_succ_r 18 _))). }
  pose proof (Zlength_nonneg points) as some_points.
  unfold globvar2pred. cbn [fst snd]. rewrite not_volatile, read_only, as_words. cbn [readonly2share].
  destruct alone as [block address_is]. rewrite address_is.
  eapply derives_trans.
  { apply long_words_at_the_start; [apply Z.divide_0_r |]. rewrite words_length, Ptrofs.unsigned_zero.
    change Ptrofs.modulus with 18446744073709551616. lia. }
  rewrite words_length, words_are.
  apply points_in_memory; [exact have_nine | apply Z.divide_0_r |]. rewrite Ptrofs.unsigned_zero.
  change (0 + 144 * Zlength points < 18446744073709551616). lia.
Qed.

Definition table_variables : list (ident * globvar type) :=
  [(_p521_lowest_chunk_table, v_p521_lowest_chunk_table); (_p521_middle_chunk_table, v_p521_middle_chunk_table);
   (_p521_top_chunk_table, v_p521_top_chunk_table)].

(* These variables are those of the program, constant, and read without `volatile`. *)
Theorem tables_are_variables_of_the_program : Forall (fun '(name, variable) =>
  In (name, Gvar variable) (prog_defs prog) /\ gvar_readonly variable = true /\ gvar_volatile variable = false)
  table_variables.
Proof.
  unfold prog. rewrite prog_defs_Clight_mkprogram.
  repeat apply Forall_cons; try apply Forall_nil;
    (split; [apply definition_found; vm_compute; reflexivity | split; reflexivity]).
Qed.

(* The points of the source have nine limbs for each coordinate. *)
Lemma written_points_have_nine : forall points, forallb is_short_point points = true ->
  Forall (fun point : affine_limbs => Zlength (fst point) = 9 /\ Zlength (snd point) = 9) points.
Proof.
  intros points are_short. rewrite forallb_forall in are_short. rewrite Forall_forall. intros point is_there.
  specialize (are_short point is_there). apply andb_prop in are_short. destruct are_short as [x_short y_short].
  apply andb_prop in x_short, y_short. destruct x_short as [x_nine _]. destruct y_short as [y_nine _].
  apply Nat.eqb_eq in x_nine, y_nine. rewrite !Zlength_correct, x_nine, y_nine. split; reflexivity.
Qed.

(* What the variables hold when the program starts is what the promises of the multiplication ask: the points read in
   the source, which pass the test of `TableNumbers.v` (`TableConstants.written_tables_pass`). *)
Theorem tables_hold_the_points_of_the_source : forall gv,
  Forall (fun '(name, _) => headptr (gv name)) table_variables ->
  globvars2pred gv table_variables |-- tables_at gv written_tables.
Proof.
  intros gv places. unfold table_variables in places. rewrite !Forall_cons_iff in places.
  destruct places as (lowest_place & middle_place & top_place & _).
  unfold globvars2pred, table_variables. cbn [map fold_right]. rewrite sepcon_emp.
  assert (lowest_length : Zlength (lowest_limbs written_tables) = 256) by (vm_compute; reflexivity).
  assert (middle_length : Zlength (middle_limbs written_tables) = 256) by (vm_compute; reflexivity).
  assert (top_length : Zlength (top_limbs written_tables) = 8) by (vm_compute; reflexivity).
  pose proof (table_in_memory gv _p521_lowest_chunk_table v_p521_lowest_chunk_table (lowest_limbs written_tables) lowest_place
    eq_refl eq_refl ltac:(apply same_data_is_equal; vm_cast_no_check (eq_refl true))
    ltac:(apply written_points_have_nine; vm_cast_no_check (eq_refl true)) ltac:(rewrite lowest_length; lia)) as lowest_holds.
  pose proof (table_in_memory gv _p521_middle_chunk_table v_p521_middle_chunk_table (middle_limbs written_tables) middle_place
    eq_refl eq_refl ltac:(apply same_data_is_equal; vm_cast_no_check (eq_refl true))
    ltac:(apply written_points_have_nine; vm_cast_no_check (eq_refl true)) ltac:(rewrite middle_length; lia)) as middle_holds.
  pose proof (table_in_memory gv _p521_top_chunk_table v_p521_top_chunk_table (top_limbs written_tables) top_place
    eq_refl eq_refl ltac:(apply same_data_is_equal; vm_cast_no_check (eq_refl true))
    ltac:(apply written_points_have_nine; vm_cast_no_check (eq_refl true)) ltac:(rewrite top_length; lia)) as top_holds.
  rewrite lowest_length in lowest_holds. rewrite middle_length in middle_holds. rewrite top_length in top_holds.
  unfold tables_at, table_at. cbn [Z.eqb Pos.eqb chunk_entries chunk_limbs chunk_table].
  rewrite sepcon_assoc. apply sepcon_derives; [exact lowest_holds |].
  apply sepcon_derives; [exact middle_holds | exact top_holds].
Qed.
