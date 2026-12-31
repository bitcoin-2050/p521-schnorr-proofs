(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The constants of the library: what the source writes in its global variables is what the promises of the
   functions ask of the memory. Without this theorem, a wrong constant in the source would be refused by no
   proof. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification SpecificationShake Program Specs ScalarSpecs.
Local Open Scope Z_scope.

(* ---- What a source writes ---- *)

(* Two initialisers compared by their numbers. The translation writes the great 64-bit words as negative numbers:
   such a word and the one the specification computes are the same, which their numbers show and a comparison of
   the two terms does not. *)
Definition same_datum (first second : init_data) : bool :=
  match first, second with
  | Init_int8 first_word, Init_int8 second_word => Int.eq first_word second_word
  | Init_int32 first_word, Init_int32 second_word => Int.eq first_word second_word
  | Init_int64 first_word, Init_int64 second_word => Int64.eq first_word second_word
  | Init_addrof first_name first_offset, Init_addrof second_name second_offset =>
      Pos.eqb first_name second_name && Ptrofs.eq first_offset second_offset
  | _, _ => false
  end.

Fixpoint same_data (first second : list init_data) : bool :=
  match first, second with
  | [], [] => true
  | first_datum :: first_others, second_datum :: second_others =>
      same_datum first_datum second_datum && same_data first_others second_others
  | _, _ => false
  end.

Lemma same_datum_is_equal : forall first second, same_datum first second = true -> first = second.
Proof.
  intros [] []; cbn [same_datum]; intro same; try discriminate.
  - f_equal. apply Int.same_if_eq. exact same.
  - f_equal. apply Int.same_if_eq. exact same.
  - f_equal. apply Int64.same_if_eq. exact same.
  - apply andb_prop in same. destruct same as [same_name same_offset]. apply Pos.eqb_eq in same_name.
    apply Ptrofs.same_if_eq in same_offset. subst. reflexivity.
Qed.

Lemma same_data_is_equal : forall first second, same_data first second = true -> first = second.
Proof.
  induction first as [| first_datum first_others induction_hypothesis]; intros [| second_datum second_others] same;
    try discriminate; [reflexivity |].
  cbn [same_data] in same. apply andb_prop in same. destruct same as [same_datum_here same_others].
  f_equal; [apply same_datum_is_equal | apply induction_hypothesis]; assumption.
Qed.

(* ---- A cell that holds a value ---- *)

(* At a place aligned for it and inside the memory, a cell of a type read by value is the data of this type. *)
Lemma value_cell_holds : forall sh cell_type chunk (value : val) (same_value : reptype cell_type) block offset,
  JMeq value same_value -> access_mode cell_type = By_value chunk -> type_is_by_value cell_type = true ->
  type_is_volatile cell_type = false -> complete_legal_cosu_type cell_type = true ->
  (align_chunk chunk | Ptrofs.unsigned offset) -> Ptrofs.unsigned offset + sizeof cell_type < Ptrofs.modulus ->
  mapsto sh cell_type (Vptr block offset) value = data_at sh cell_type same_value (Vptr block offset).
Proof.
  intros sh cell_type chunk value same_value block offset same by_value is_by_value not_volatile complete is_aligned
    is_inside.
  apply mapsto_data_at'; [exact is_by_value | exact not_volatile | | exact same].
  split3; [exact I | exact complete | split3]; [| | exact I].
  - unfold size_compatible. lia.
  - eapply align_compatible_rec_by_value; [exact by_value | exact is_aligned].
Qed.

(* A variable of the program is the start of a place of its own, where any type of the program fits. *)
Lemma variable_fits : forall variable_type address,
  headptr address -> complete_legal_cosu_type variable_type = true -> sizeof variable_type < Ptrofs.modulus ->
  is_aligned cenv_cs ha_env_cs la_env_cs variable_type 0 = true -> field_compatible variable_type [] address.
Proof.
  intros variable_type address alone complete small aligned.
  apply headptr_field_compatible; [exact alone | exact complete | exact I | exact small |].
  apply la_env_cs_sound; [exact complete | exact aligned].
Qed.

(* ---- Words written one after the other ---- *)

(* Words written from an aligned place are an array of these words, for cells of any type that each initialiser
   fills, wherever such a cell may lie. *)
Lemma words_at_the_start : forall {Word : Type} (cell_type : type) (written : Word -> init_data)
    (cell_value : Word -> reptype cell_type),
  complete_legal_cosu_type cell_type = true -> 0 < sizeof cell_type ->
  (forall offset, (sizeof cell_type | offset) -> align_compatible_rec cenv_cs cell_type offset) ->
  (forall word, init_data_size (written word) = sizeof cell_type) ->
  (forall gv sh word block offset,
     (sizeof cell_type | Ptrofs.unsigned offset) -> Ptrofs.unsigned offset + sizeof cell_type < Ptrofs.modulus ->
     init_data2pred gv (written word) sh (Vptr block offset)
     |-- data_at sh cell_type (cell_value word) (Vptr block offset)) ->
  forall gv sh words block offset,
  (sizeof cell_type | Ptrofs.unsigned offset) ->
  Ptrofs.unsigned offset + sizeof cell_type * Zlength words < Ptrofs.modulus ->
  init_data_list2pred gv (map written words) sh (Vptr block offset)
  |-- data_at sh (tarray cell_type (Zlength words)) (map cell_value words) (Vptr block offset).
Proof.
  intros Word cell_type written cell_value cell_complete cell_size_positive cell_aligned written_size cell_holds gv sh
    words.
  induction words as [| word others induction_hypothesis]; intros block offset is_aligned is_inside.
  - rewrite data_at_zero_array_eq by (reflexivity || exact I || exact cell_complete). apply derives_refl.
  - pose proof (Zlength_nonneg others) as some_others. rewrite Zlength_cons in *.
    pose proof (Ptrofs.unsigned_range offset) as offset_range.
    assert (first_inside : Ptrofs.unsigned offset + sizeof cell_type < Ptrofs.modulus) by nia.
    assert (fits : field_compatible (tarray cell_type (Z.succ (Zlength others))) [] (Vptr block offset)).
    { split3; [exact I | exact cell_complete | split3]; [| | exact I].
      - unfold size_compatible.
        change (sizeof (tarray cell_type (Z.succ (Zlength others))))
          with (sizeof cell_type * Z.max 0 (Z.succ (Zlength others))).
        rewrite Z.max_r by lia. lia.
      - apply align_compatible_rec_Tarray. intros place place_inside. apply cell_aligned.
        apply Z.divide_add_r; [exact is_aligned | apply Z.divide_factor_l]. }
    change (map cell_value (word :: others)) with ([cell_value word] ++ map cell_value others).
    rewrite (split2_data_at_Tarray_app 1) by (rewrite ?Zlength_map; reflexivity || lia).
    rewrite field_address0_offset by auto with field_compatible.
    replace (Z.succ (Zlength others) - 1) with (Zlength others) by lia.
    cbn [map init_data_list2pred]. apply sepcon_derives.
    + erewrite data_at_singleton_array_eq by reflexivity. apply cell_holds; [exact is_aligned | lia].
    + rewrite written_size. simpl nested_field_offset. rewrite Z.add_0_l, Z.mul_1_r.
      change (offset_val (sizeof cell_type) (Vptr block offset))
        with (Vptr block (Ptrofs.add offset (Ptrofs.repr (sizeof cell_type)))).
      assert (next : Ptrofs.unsigned (Ptrofs.add offset (Ptrofs.repr (sizeof cell_type)))
                     = Ptrofs.unsigned offset + sizeof cell_type).
      { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr (sizeof cell_type)) by rep_lia.
        apply Ptrofs.unsigned_repr. rep_lia. }
      apply induction_hypothesis; rewrite next; [apply Z.divide_add_r; [exact is_aligned | apply Z.divide_refl] |].
      rewrite Z.mul_succ_r in is_inside. lia.
Qed.

(* The two kinds of words that the source writes in arrays, 64 and 32 bits. *)
Lemma long_words_at_the_start : forall gv sh words block offset,
  (8 | Ptrofs.unsigned offset) -> Ptrofs.unsigned offset + 8 * Zlength words < Ptrofs.modulus ->
  init_data_list2pred gv (map Init_int64 words) sh (Vptr block offset)
  |-- data_at sh (tarray tulong (Zlength words)) (map Vlong words) (Vptr block offset).
Proof.
  apply (words_at_the_start tulong Init_int64 Vlong); [reflexivity | simpl; lia | | reflexivity |].
  - intros offset is_aligned. eapply align_compatible_rec_by_value; [reflexivity | exact is_aligned].
  - intros gv sh word block offset is_aligned is_inside. cbn [init_data2pred].
    erewrite value_cell_holds by first [apply JMeq_refl | reflexivity | exact is_aligned | exact is_inside].
    apply derives_refl.
Qed.

Lemma int_words_at_the_start : forall gv sh words block offset,
  (4 | Ptrofs.unsigned offset) -> Ptrofs.unsigned offset + 4 * Zlength words < Ptrofs.modulus ->
  init_data_list2pred gv (map Init_int32 words) sh (Vptr block offset)
  |-- data_at sh (tarray tuint (Zlength words)) (map Vint words) (Vptr block offset).
Proof.
  apply (words_at_the_start tuint Init_int32 Vint); [reflexivity | simpl; lia | | reflexivity |].
  - intros offset is_aligned. eapply align_compatible_rec_by_value; [reflexivity | exact is_aligned].
  - intros gv sh word block offset is_aligned is_inside. cbn [init_data2pred].
    erewrite value_cell_holds by first [apply JMeq_refl | reflexivity | exact is_aligned | exact is_inside].
    apply derives_refl.
Qed.

(* ---- The constants of the field ---- *)

(* An element of the field is its nine limbs, at the start of a place of its own. *)
Lemma field_element_from_its_limbs : forall sh limbs address, headptr address ->
  data_at sh (tarray tulong 9) (words limbs) address |-- data_at sh field_element_type (words limbs) address.
Proof.
  intros sh limbs address alone.
  assert (fits : field_compatible field_element_type (DOT _limbs) address).
  { apply headptr_field_compatible; [exact alone | reflexivity | split; [exact I | left; reflexivity] | reflexivity |].
    apply la_env_cs_sound; reflexivity. }
  unfold_data_at (data_at sh field_element_type _ address).
  rewrite field_at_data_at, field_address_offset by exact fits.
  simpl nested_field_offset. rewrite isptr_offset_val_zero by (apply headptr_isptr; exact alone). apply derives_refl.
Qed.

(* A constant of the field that the source writes as nine 64-bit words holds the limbs of these words. *)
Lemma field_constant_in_memory : forall gv name variable limbs,
  headptr (gv name) -> gvar_volatile variable = false -> gvar_readonly variable = true ->
  gvar_init variable = map (fun limb => Init_int64 (Int64.repr limb)) limbs -> Zlength limbs = 9 ->
  globvar2pred gv (name, variable) |-- field_constant gv name limbs.
Proof.
  intros gv name variable limbs alone not_volatile read_only written nine.
  unfold globvar2pred, field_constant. cbn [fst snd]. rewrite not_volatile, read_only, written. cbn [readonly2share].
  rewrite <- (map_map Int64.repr Init_int64). eapply derives_trans; [| apply field_element_from_its_limbs; exact alone].
  destruct alone as [block address_is]. rewrite address_is.
  eapply derives_trans.
  { apply long_words_at_the_start; [apply Z.divide_0_r |]. rewrite Zlength_map, nine, Ptrofs.unsigned_zero. rep_lia. }
  rewrite Zlength_map, nine. unfold words. rewrite map_map. apply derives_refl.
Qed.

(* ---- The tables of Keccak-f[1600] ---- *)

Definition rho_offset_numbers : list Z :=
  map (fun place => Z.of_nat (rho_offset (place mod 5) (place / 5) mod 64)) (seq 0 25).

Definition round_constant_numbers : list Z := map round_constant (seq 0 24).

Lemma keccak_tables_in_memory : forall gv,
  headptr (gv _P521_KECCAK_RHO_OFFSETS) -> headptr (gv _P521_KECCAK_ROUND_CONSTANTS) ->
  globvar2pred gv (_P521_KECCAK_RHO_OFFSETS, v_P521_KECCAK_RHO_OFFSETS)
  * globvar2pred gv (_P521_KECCAK_ROUND_CONSTANTS, v_P521_KECCAK_ROUND_CONSTANTS)
  |-- keccak_tables gv.
Proof.
  intros gv [offsets_block offsets_place] [constants_block constants_place].
  assert (offsets_written : gvar_init v_P521_KECCAK_RHO_OFFSETS
                            = map Init_int32 (map Int.repr rho_offset_numbers))
    by (apply same_data_is_equal; vm_compute; reflexivity).
  assert (constants_written : gvar_init v_P521_KECCAK_ROUND_CONSTANTS
                              = map Init_int64 (map Int64.repr round_constant_numbers))
    by (apply same_data_is_equal; vm_compute; reflexivity).
  unfold globvar2pred, keccak_tables, rho_offsets_at. cbn [fst snd].
  change (gvar_volatile v_P521_KECCAK_RHO_OFFSETS) with false.
  change (gvar_volatile v_P521_KECCAK_ROUND_CONSTANTS) with false.
  change (gvar_readonly v_P521_KECCAK_RHO_OFFSETS) with true.
  change (gvar_readonly v_P521_KECCAK_ROUND_CONSTANTS) with true. cbv iota. cbn [readonly2share].
  rewrite offsets_written, constants_written, offsets_place, constants_place.
  apply sepcon_derives.
  - eapply derives_trans; [apply int_words_at_the_start; [apply Z.divide_0_r | reflexivity] |].
    unfold rho_offset_table, rho_offset_numbers. rewrite !map_map. apply derives_refl.
  - eapply derives_trans; [apply long_words_at_the_start; [apply Z.divide_0_r | reflexivity] |].
    unfold round_constant_table, round_constant_numbers. rewrite !map_map. apply derives_refl.
Qed.

(* ---- The texts of the draft ---- *)

(* A span that the source writes as the address of a text and its length. *)
Lemma span_in_memory : forall gv span_address literal_name text,
  headptr span_address -> headptr (gv literal_name) ->
  init_data_list2pred gv [Init_addrof literal_name (Ptrofs.repr 0); Init_int64 (Int64.repr (Zlength text))] Ers
    span_address
  |-- span_at Ers span_address (gv literal_name) text.
Proof.
  intros gv span_address literal_name text span_alone literal_alone.
  assert (fits : field_compatible byte_span_type [] span_address)
    by (apply variable_fits; [exact span_alone | reflexivity | vm_compute; reflexivity | reflexivity]).
  unfold span_at. unfold_data_at (data_at _ byte_span_type _ _).
  rewrite !field_at_data_at, !field_address_offset by auto with field_compatible.
  simpl nested_field_offset. destruct literal_alone as [literal_block literal_place].
  destruct span_alone as [span_block span_place]. subst span_address.
  cbn [init_data_list2pred init_data2pred init_data_size]. rewrite literal_place, sepcon_emp.
  change (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0)) with Ptrofs.zero. apply sepcon_derives.
  - rewrite <- (mapsto_pointer_void _ tuchar) by reflexivity.
    rewrite isptr_offset_val_zero by exact I.
    erewrite value_cell_holds
      by first [apply JMeq_refl | reflexivity | rewrite Ptrofs.unsigned_zero; apply Z.divide_0_r |
                vm_compute; reflexivity].
    apply derives_refl.
  - change (if Archi.ptr64 then 8 else 4) with 8.
    change (offset_val 8 (Vptr span_block Ptrofs.zero)) with (Vptr span_block (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8))).
    rewrite Ptrofs.add_zero_l.
    erewrite value_cell_holds
      by first [apply JMeq_refl | reflexivity | rewrite Ptrofs.unsigned_repr by rep_lia; exists 1; reflexivity |
                vm_compute; reflexivity].
    apply derives_refl.
Qed.

(* A text of the draft that the source writes as a span and its characters ended by a zero. *)
Lemma draft_text_in_memory : forall gv span_name span_variable literal_name literal_variable text,
  headptr (gv span_name) -> headptr (gv literal_name) ->
  gvar_volatile span_variable = false -> gvar_readonly span_variable = true ->
  gvar_volatile literal_variable = false -> gvar_readonly literal_variable = true ->
  gvar_init span_variable = [Init_addrof literal_name (Ptrofs.repr 0); Init_int64 (Int64.repr (Zlength text))] ->
  gvar_init literal_variable = map Init_int8 (map Int.repr (text ++ [0])) ->
  Forall (fun character => 0 <= character < 128) text -> Zlength text < 1024 ->
  globvar2pred gv (span_name, span_variable) * globvar2pred gv (literal_name, literal_variable)
  |-- draft_text_at gv span_name literal_name text.
Proof.
  intros gv span_name span_variable literal_name literal_variable text span_alone literal_alone span_not_volatile
    span_read_only literal_not_volatile literal_read_only span_written literal_written below short.
  unfold globvar2pred, draft_text_at. cbn [fst snd].
  rewrite span_not_volatile, span_read_only, literal_not_volatile, literal_read_only, span_written, literal_written.
  cbn [readonly2share]. apply sepcon_derives; [apply span_in_memory; assumption |].
  assert (characters_below : Forall (fun character => 0 <= character < 128) (text ++ [0]))
    by (apply Forall_app; split; [exact below | repeat constructor; lia]).
  pose proof literal_alone as [literal_block literal_place]. rewrite literal_place.
  eapply derives_trans.
  { apply init_data_tarray_tuchar.
    - rewrite Ptrofs.unsigned_zero, Zlength_map, Zlength_app, Zlength_cons, Zlength_nil. rep_lia.
    - rewrite Forall_map. eapply Forall_impl; [| exact characters_below]. intros character character_below.
      unfold Basics.compose. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
  rewrite Zlength_map, Zlength_app, Zlength_cons, Zlength_nil. unfold byte_values. rewrite map_map.
  apply derives_refl.
Qed.

(* ---- The theorem ---- *)

(* The global variables whose values the promises of the proved functions ask for. *)
Definition constant_variables : list (ident * globvar type) :=
  [(_P521_FIELD_ZERO, v_P521_FIELD_ZERO);
   (_P521_KECCAK_RHO_OFFSETS, v_P521_KECCAK_RHO_OFFSETS);
   (_P521_KECCAK_ROUND_CONSTANTS, v_P521_KECCAK_ROUND_CONSTANTS);
   (_P521_PROFILE_ID, v_P521_PROFILE_ID); (___stringlit_1, v___stringlit_1);
   (_P521_HASH_ID, v_P521_HASH_ID); (___stringlit_2, v___stringlit_2);
   (_P521_CHALLENGE_TAG, v_P521_CHALLENGE_TAG); (___stringlit_3, v___stringlit_3);
   (_P521_ORDER_LIMBS, v_P521_ORDER_LIMBS)].

(* A definition found by its name is in the list. *)
Lemma definition_found : forall (definitions : list (ident * globdef Clight.fundef type)) name definition,
  find (fun candidate => Pos.eqb (fst candidate) name) definitions = Some (name, definition) ->
  In (name, definition) definitions.
Proof. intros definitions name definition found. apply find_some in found. exact (proj1 found). Qed.

(* These variables are those of the program, constant, and read without `volatile`. *)
Theorem constants_are_variables_of_the_program : Forall (fun '(name, variable) =>
  In (name, Gvar variable) (prog_defs prog) /\ gvar_readonly variable = true /\ gvar_volatile variable = false)
  constant_variables.
Proof.
  unfold prog. rewrite prog_defs_Clight_mkprogram.
  repeat apply Forall_cons; try apply Forall_nil;
    (split; [apply definition_found; vm_compute; reflexivity | split; reflexivity]).
Qed.

(* The initialisers that the translation of the source writes are those the statement gives. *)
Ltac initialisers_match := apply same_data_is_equal; vm_compute; reflexivity.

(* The order n that the source writes as nine limbs of 58 bits. *)
Lemma order_limbs_in_memory : forall gv, headptr (gv _P521_ORDER_LIMBS) ->
  globvar2pred gv (_P521_ORDER_LIMBS, v_P521_ORDER_LIMBS) |-- order_limbs gv.
Proof.
  intros gv [order_block order_place].
  assert (order_written : gvar_init v_P521_ORDER_LIMBS
                          = map Init_int64 (map Int64.repr (limbs_of_number 9 group_order)))
    by initialisers_match.
  unfold globvar2pred, order_limbs. cbn [fst snd].
  change (gvar_volatile v_P521_ORDER_LIMBS) with false. change (gvar_readonly v_P521_ORDER_LIMBS) with true.
  cbv iota. cbn [readonly2share]. rewrite order_written, order_place.
  eapply derives_trans; [apply long_words_at_the_start; [apply Z.divide_0_r | reflexivity] |].
  unfold words. rewrite map_map. apply derives_refl.
Qed.

(* What the variables hold when the program starts, `globvars2pred` in the logic of VST, is what the promises
   ask: zero in the field, the offsets of rho and the constants of iota that FIPS 202 computes, the three texts of
   the draft with their spans, and the limbs of n. A global variable is the start of a place of its own. *)
Theorem constants_hold_what_the_specification_says : forall gv,
  Forall (fun '(name, _) => headptr (gv name)) constant_variables ->
  globvars2pred gv constant_variables
  |-- field_constant gv _P521_FIELD_ZERO zero_limbs * keccak_tables gv * draft_texts gv * order_limbs gv.
Proof.
  intros gv places. unfold constant_variables in places. rewrite !Forall_cons_iff in places.
  destruct places as (zero_place & offsets_place & constants_place & profile_place & profile_text_place & hash_place &
    hash_text_place & tag_place & tag_text_place & order_place & _).
  unfold globvars2pred, constant_variables. cbn [map fold_right]. rewrite sepcon_emp.
  sep_apply (field_constant_in_memory gv _P521_FIELD_ZERO v_P521_FIELD_ZERO zero_limbs zero_place eq_refl eq_refl
    ltac:(initialisers_match) eq_refl).
  rewrite <- (sepcon_assoc (globvar2pred gv (_P521_KECCAK_RHO_OFFSETS, _))).
  sep_apply (keccak_tables_in_memory gv offsets_place constants_place).
  rewrite <- (sepcon_assoc (globvar2pred gv (_P521_PROFILE_ID, _))).
  sep_apply (draft_text_in_memory gv _P521_PROFILE_ID v_P521_PROFILE_ID ___stringlit_1 v___stringlit_1 profile_name
    profile_place profile_text_place eq_refl eq_refl eq_refl eq_refl ltac:(initialisers_match)
    ltac:(initialisers_match) ltac:(repeat constructor; lia) eq_refl).
  rewrite <- (sepcon_assoc (globvar2pred gv (_P521_HASH_ID, _))).
  sep_apply (draft_text_in_memory gv _P521_HASH_ID v_P521_HASH_ID ___stringlit_2 v___stringlit_2 hash_name
    hash_place hash_text_place eq_refl eq_refl eq_refl eq_refl ltac:(initialisers_match)
    ltac:(initialisers_match) ltac:(repeat constructor; lia) eq_refl).
  sep_apply (draft_text_in_memory gv _P521_CHALLENGE_TAG v_P521_CHALLENGE_TAG ___stringlit_3 v___stringlit_3
    challenge_tag tag_place tag_text_place eq_refl eq_refl eq_refl eq_refl ltac:(initialisers_match)
    ltac:(initialisers_match) ltac:(repeat constructor; lia) eq_refl).
  sep_apply (order_limbs_in_memory gv order_place).
  unfold draft_texts. cancel.
Qed.
