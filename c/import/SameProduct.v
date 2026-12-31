(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The multiplication that the C is proved to compute, and the one that Lean proves to be s G - e P: the same function,
   and the same test of the tables. *)

From Stdlib Require Import List ZArith Lia Bool.
From P521SchnorrC Require Import Specification PointFormulas SignedDigits DigitFacts MultiplicationFormulas TableNumbers.
Require Import ImportSpecification SameNumbers SamePoints.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- Points, lists and digits that stand for each other ---- *)

Definition two_stand (point : P521Schnorr_Export_Affine) (numbers : affine_numbers) : Prop :=
  match point, numbers with Prod_mk_inst3 _ _ x y, (a, b) => stands x a /\ stands y b end.

Inductive all_stand {lean_type rocq_type : Type} (stand : lean_type -> rocq_type -> Prop)
    : List_inst1 lean_type -> list rocq_type -> Prop :=
| none_stand : all_stand stand (List_nil_inst1 _) []
| more_stand : forall first others rocq_first rocq_others, stand first rocq_first -> all_stand stand others rocq_others ->
    all_stand stand (List_cons_inst1 _ first others) (rocq_first :: rocq_others).

(* A digit of Lean says the place of its multiple and its sign; the C has the digit itself. *)
Definition digit_stands (digit : P521Schnorr_Export_Digit) (value : Z) : Prop :=
  match digit with
  | P521Schnorr_Export_Digit_zero => value = 0
  | P521Schnorr_Export_Digit_positive index => 0 < value /\ integer index = odd_multiple_index value
  | P521Schnorr_Export_Digit_negative index => value < 0 /\ integer index = odd_multiple_index value
  end.

Definition sum_stands (sum : Option_inst1 P521Schnorr_Export_Jacobian) (numbers : running_sum) : Prop :=
  match sum, numbers with
  | Option_none_inst1 _, None => Logic.True
  | Option_some_inst1 _ point, Some known => three_stand point known
  | _, _ => Logic.False
  end.

Lemma sum_of_choice : forall choice question yes no yes_numbers no_numbers, truth choice = question ->
  three_stand yes yes_numbers -> three_stand no no_numbers ->
  three_stand (cond P521Schnorr_Export_Jacobian choice yes no) (if question then yes_numbers else no_numbers).
Proof. intros [] question yes no yes_numbers no_numbers <- yes_stands no_stands; assumption. Qed.

(* ---- The operations on points ---- *)

Lemma same_twice : forall point numbers, three_stand point numbers ->
  three_stand (P521Schnorr_Export_twice point) (doubled numbers).
Proof. intros [x [y z]] [[a b] c] (x_stands & y_stands & z_stands). exact (same_double _ _ _ _ _ _ x_stands y_stands z_stands). Qed.

Lemma same_short_sum : forall first second first_numbers second_numbers,
  three_stand first first_numbers -> three_stand second second_numbers ->
  three_stand (P521Schnorr_Export_shortSum first second) (unchecked_sum first_numbers second_numbers).
Proof.
  intros [x1 [y1 z1]] [x2 [y2 z2]] [[a1 b1] c1] [[a2 b2] c2] (? & ? & ?) (? & ? & ?).
  change (three_stand (P521Schnorr_Export_uncheckedSum x1 y1 z1 x2 y2 z2) (unchecked_sum (a1, b1, c1) (a2, b2, c2))).
  apply same_unchecked_sum; assumption.
Qed.

Lemma same_short_sum_with_affine : forall first second first_numbers second_numbers,
  three_stand first first_numbers -> two_stand second second_numbers ->
  three_stand (P521Schnorr_Export_shortSumWithAffine first second) (unchecked_sum_with_affine first_numbers second_numbers).
Proof.
  intros [x1 [y1 z1]] [x2 y2] [[a1 b1] c1] [a2 b2] (? & ? & ?) (? & ?).
  change (three_stand (P521Schnorr_Export_uncheckedSumWithAffine x1 y1 z1 x2 y2)
            (unchecked_sum_with_affine (a1, b1, c1) (a2, b2))).
  apply same_unchecked_sum_with_affine; assumption.
Qed.

Lemma same_whole_sum : forall first second first_numbers second_numbers,
  three_stand first first_numbers -> three_stand second second_numbers ->
  three_stand (P521Schnorr_Export_wholeSum first second) (checked_sum first_numbers second_numbers).
Proof.
  intros [x1 [y1 z1]] [x2 [y2 z2]] [[a1 b1] c1] [[a2 b2] c2] (? & ? & ?) (? & ? & ?).
  change (three_stand (P521Schnorr_Export_checkedSum x1 y1 z1 x2 y2 z2) (checked_sum (a1, b1, c1) (a2, b2, c2))).
  apply same_checked_sum; assumption.
Qed.

Lemma same_jacobian_opposite : forall point numbers, three_stand point numbers ->
  three_stand (P521Schnorr_Export_opposite point) (jacobian_opposite numbers).
Proof.
  intros [x [y z]] [[a b] c] (x_stands & y_stands & z_stands).
  exact (conj x_stands (conj (same_opposite _ _ y_stands) z_stands)).
Qed.

Lemma same_affine_opposite : forall point numbers, two_stand point numbers ->
  two_stand (P521Schnorr_Export_affineOpposite point) (affine_opposite numbers).
Proof. intros [x y] [a b] (x_stands & y_stands). exact (conj x_stands (same_opposite _ _ y_stands)). Qed.

Lemma same_with_denominator : forall point numbers, two_stand point numbers ->
  three_stand (P521Schnorr_Export_withDenominator point) (jacobian_of_affine numbers).
Proof.
  intros [x y] [a b] (x_stands & y_stands). split; [exact x_stands | split; [exact y_stands |]].
  unfold stands. numerals. reflexivity.
Qed.

Lemma same_infinity : forall point numbers, three_stand point numbers ->
  truth (P521Schnorr_Export_isInfinity point) = is_infinity numbers.
Proof. intros [x [y z]] [[a b] c] (_ & _ & z_stands). exact (same_is_zero _ _ z_stands). Qed.

Lemma same_is_point : forall point affine numbers affine_numbers, three_stand point numbers -> two_stand affine affine_numbers ->
  truth (P521Schnorr_Export_isPoint point affine) = is_affine_point numbers affine_numbers.
Proof.
  intros [x [y z]] [affine_x affine_y] [[a b] c] [a' b'] (? & ? & ?) (? & ?).
  change (truth (P521Schnorr_Export_isAffinePoint x y z affine_x affine_y) = is_affine_point (a, b, c) (a', b')).
  apply same_affine_point; assumption.
Qed.

(* ---- The digits ---- *)

(* The operations of Lean on numbers, as it writes them through its classes. *)
Local Notation power x y :=
  (HPow_hPow_inst7 Lean.Nat Lean.Nat Lean.Nat
     (instHPow_inst3 Lean.Nat Lean.Nat (instPowNat_inst1 Lean.Nat instNatPowNat)) x y).
Local Notation minus x y := (HSub_hSub_inst7 Lean.Nat Lean.Nat Lean.Nat (instHSub_inst1 Lean.Nat instSubNat) x y).
Local Notation quotient x y := (HDiv_hDiv_inst7 Lean.Nat Lean.Nat Lean.Nat (instHDiv_inst1 Lean.Nat Nat_instDiv) x y).
Local Notation remainder x y := (HMod_hMod_inst7 Lean.Nat Lean.Nat Lean.Nat (instHMod_inst1 Lean.Nat Nat_instMod) x y).
Local Notation literal value := (OfNat_ofNat_inst1 Lean.Nat value (instOfNatNat value)).
Local Notation zero := Lean.Nat_zero.
Local Notation one := (Lean.Nat_succ Lean.Nat_zero).
Local Notation two := (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero)).

Lemma same_order : forall x y, truth (Nat_ble x y) = (integer x <=? integer y).
Proof.
  intros. rewrite same_ble. destruct (Nat.leb_spec (number x) (number y)); symmetry; [apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.

(* The bits of a number that a digit takes, and what the digit before it left. *)
Lemma same_window : forall window value place carry,
  integer (P521Schnorr_Export_windowAt window value place carry)
  = integer value / 2 ^ integer place mod 2 ^ integer window + integer carry.
Proof.
  intros window value place carry. unfold P521Schnorr_Export_windowAt.
  rewrite integer_add, integer_mod by (rewrite integer_pow; numerals; apply Z.pow_pos_nonneg; lia).
  rewrite integer_div, !integer_pow. numerals. reflexivity.
Qed.

(* The recursion of Lean, one place at a time. *)
Lemma digits_end : forall window value place skipped carry,
  P521Schnorr_Export_digitsFrom window value zero place skipped carry = List_nil_inst1 _.
Proof. reflexivity. Qed.

Lemma digits_skip : forall window value count place skipped carry,
  P521Schnorr_Export_digitsFrom window value (Lean.Nat_succ count) place (Lean.Nat_succ skipped) carry
  = List_cons_inst1 _ P521Schnorr_Export_Digit_zero
      (P521Schnorr_Export_digitsFrom window value count (Lean.Nat_succ place) skipped carry).
Proof. reflexivity. Qed.

Lemma digits_take : forall window value count place carry,
  P521Schnorr_Export_digitsFrom window value (Lean.Nat_succ count) place zero carry
  = cond _ (Nat_beq (remainder (quotient value (power (literal two) place)) (literal two)) carry)
      (List_cons_inst1 _ P521Schnorr_Export_Digit_zero
         (P521Schnorr_Export_digitsFrom window value count (Lean.Nat_succ place) zero carry))
      (cond _ (Nat_ble (power (literal two) (minus window (literal one))) (P521Schnorr_Export_windowAt window value place carry))
         (List_cons_inst1 _
            (P521Schnorr_Export_Digit_negative
               (quotient (minus (power (literal two) window) (P521Schnorr_Export_windowAt window value place carry)) (literal two)))
            (P521Schnorr_Export_digitsFrom window value count (Lean.Nat_succ place) (minus window (literal one)) one))
         (List_cons_inst1 _
            (P521Schnorr_Export_Digit_positive (quotient (P521Schnorr_Export_windowAt window value place carry) (literal two)))
            (P521Schnorr_Export_digitsFrom window value count (Lean.Nat_succ place) (minus window (literal one)) zero))).
Proof. reflexivity. Qed.

(* The sides of a choice between lists. *)
Lemma list_of_choice : forall choice question yes no yes_values no_values, truth choice = question ->
  (question = true -> all_stand digit_stands yes yes_values) -> (question = false -> all_stand digit_stands no no_values) ->
  all_stand digit_stands (cond (List_inst1 P521Schnorr_Export_Digit) choice yes no) (if question then yes_values else no_values).
Proof. intros [] question yes no yes_values no_values <- when_yes when_no; [exact (when_no eq_refl) | exact (when_yes eq_refl)]. Qed.

Lemma same_digits_from : forall window value, 2 <= integer window -> forall count place skipped carry, 0 <= integer carry <= 1 ->
  all_stand digit_stands (P521Schnorr_Export_digitsFrom window value count place skipped carry)
    (digits_from (integer window) (integer value) (number count) (integer place) (number skipped) (integer carry)).
Proof.
  intros window value is_window count. induction count as [| count same]; intros place skipped carry is_bit.
  - rewrite digits_end. constructor.
  - assert (next_place : integer (Lean.Nat_succ place) = integer place + 1) by (cbn [number]; lia).
    destruct skipped as [| skipped].
    + rewrite digits_take. cbn [number digits_from].
      assert (window_less_one : integer (minus window (literal one)) = integer window - 1)
        by (rewrite integer_sub; numerals; [reflexivity | lia]).
      assert (skipped_places : number (minus window (literal one)) = (Z.to_nat (integer window) - 1)%nat) by lia.
      apply list_of_choice.
      { rewrite same_question, integer_mod, integer_div, integer_pow by (numerals; reflexivity). numerals. reflexivity. }
      { intros _. constructor; [reflexivity |]. rewrite <- next_place. exact (same (Lean.Nat_succ place) zero carry is_bit). }
      intros is_other. apply Z.eqb_neq in is_other.
      destruct (window_is_odd (integer value) (integer place) (integer window) (integer carry) is_window is_bit is_other)
        as [is_odd is_inside].
      cbv zeta. apply list_of_choice.
      { rewrite same_order, same_window, integer_pow, window_less_one. numerals. reflexivity. }
      * intros _. constructor.
        -- split; [lia |]. rewrite integer_div, integer_sub by (rewrite integer_pow, same_window; numerals; lia).
           rewrite integer_pow, same_window. numerals. unfold odd_multiple_index. rewrite Z.abs_neq by lia. f_equal. lia.
        -- rewrite <- next_place, <- skipped_places.
           exact (same (Lean.Nat_succ place) (minus window (literal one)) one ltac:(cbn; lia)).
      * intros _. constructor.
        -- split; [lia |]. rewrite integer_div, same_window. numerals. unfold odd_multiple_index. now rewrite Z.abs_eq by lia.
        -- rewrite <- next_place, <- skipped_places.
           exact (same (Lean.Nat_succ place) (minus window (literal one)) zero ltac:(cbn; lia)).
    + rewrite digits_skip. cbn [number digits_from]. constructor; [reflexivity |]. rewrite <- next_place. now apply same.
Qed.

Theorem same_digits : forall window value, 2 <= integer window ->
  all_stand digit_stands (P521Schnorr_Export_digitsOf window value)
    (signed_digits (integer window) (integer value) chunk_bits).
Proof.
  intros window value is_window.
  exact (same_digits_from window value is_window (literal (lean_number 257)) (literal zero) (literal zero) (literal zero)
           ltac:(split; discriminate)).
Qed.

(* What is at a place of a list, or its default past the end. *)
Lemma digit_at_a_place : forall digits values, all_stand digit_stands digits values -> forall place,
  digit_stands (P521Schnorr_Export_digitAt digits place) (nth (number place) values 0).
Proof.
  intros digits values they_stand. induction they_stand as [| digit others value other_values stands_first _ same];
    intros place; [destruct place; reflexivity |].
  destruct place as [| place]; [exact stands_first | exact (same place)].
Qed.

Lemma zero_stands : stands (literal zero) 0.
Proof. unfold stands. numerals. reflexivity. Qed.

Lemma entry_at_a_place : forall table values, all_stand two_stand table values -> forall place,
  two_stand (P521Schnorr_Export_entryAt table place) (nth (number place) values (0, 0)).
Proof.
  intros table values they_stand. induction they_stand as [| entry others value other_values stands_first _ same];
    intros place; [destruct place; exact (conj zero_stands zero_stands) |].
  destruct place as [| place]; [exact stands_first | exact (same place)].
Qed.

Lemma multiple_at_a_place : forall table values, all_stand three_stand table values -> forall place,
  three_stand (P521Schnorr_Export_multipleAt table place) (nth (number place) values (0, 0, 0)).
Proof.
  intros table values they_stand. induction they_stand as [| entry others value other_values stands_first _ same];
    intros place; [destruct place; exact (conj zero_stands (conj zero_stands zero_stands)) |].
  destruct place as [| place]; [exact stands_first | exact (same place)].
Qed.

(* ---- The sum in progress ---- *)

Lemma same_sum_with : forall every_case has_every_case sum numbers term term_numbers, truth every_case = has_every_case ->
  sum_stands sum numbers -> three_stand term term_numbers ->
  sum_stands (P521Schnorr_Export_sumWith every_case sum term) (sum_with has_every_case numbers term_numbers).
Proof.
  intros every_case has_every_case [| point] [known |] term term_numbers same_case sum_holds term_stands; try contradiction.
  - exact term_stands.
  - exact (sum_of_choice _ _ _ _ _ _ same_case (same_whole_sum _ _ _ _ sum_holds term_stands)
             (same_short_sum _ _ _ _ sum_holds term_stands)).
Qed.

Lemma same_sum_with_affine : forall every_case has_every_case sum numbers term term_numbers, truth every_case = has_every_case ->
  sum_stands sum numbers -> two_stand term term_numbers ->
  sum_stands (P521Schnorr_Export_sumWithAffine every_case sum term) (sum_with_affine has_every_case numbers term_numbers).
Proof.
  intros every_case has_every_case [| point] [known |] term term_numbers same_case sum_holds term_stands; try contradiction.
  - exact (same_with_denominator _ _ term_stands).
  - exact (sum_of_choice _ _ _ _ _ _ same_case (same_whole_sum _ _ _ _ sum_holds (same_with_denominator _ _ term_stands))
             (same_short_sum_with_affine _ _ _ _ sum_holds term_stands)).
Qed.

Lemma same_twice_sum : forall sum numbers, sum_stands sum numbers ->
  sum_stands (P521Schnorr_Export_twiceSum sum) (doubled_sum numbers).
Proof. intros [| point] [known |] sum_holds; try contradiction; [exact I | exact (same_twice _ _ sum_holds)]. Qed.

Lemma same_sum_with_multiple : forall every_case has_every_case multiples values sum numbers digit value,
  truth every_case = has_every_case -> all_stand three_stand multiples values -> sum_stands sum numbers ->
  digit_stands digit value ->
  sum_stands (P521Schnorr_Export_sumWithMultiple every_case multiples sum digit)
    (sum_with_multiple has_every_case values numbers value).
Proof.
  intros every_case has_every_case multiples values sum numbers digit value same_case multiples_stand sum_holds digit_is.
  unfold sum_with_multiple. destruct digit as [| index | index]; cbn [digit_stands] in digit_is.
  - subst value. exact sum_holds.
  - destruct digit_is as [is_positive is_index]. destruct (Z.eqb_spec value 0); [lia |].
    destruct (Z.ltb_spec 0 value); [| lia]. cbv zeta. unfold entry_at. rewrite <- is_index, Nat2Z.id.
    exact (same_sum_with _ _ _ _ _ _ same_case sum_holds (multiple_at_a_place _ _ multiples_stand index)).
  - destruct digit_is as [is_negative is_index]. destruct (Z.eqb_spec value 0); [lia |].
    destruct (Z.ltb_spec 0 value); [lia |]. cbv zeta. unfold entry_at. rewrite <- is_index, Nat2Z.id.
    exact (same_sum_with _ _ _ _ _ _ same_case sum_holds
             (same_jacobian_opposite _ _ (multiple_at_a_place _ _ multiples_stand index))).
Qed.

Lemma same_sum_with_entry : forall every_case has_every_case table values sum numbers digit value,
  truth every_case = has_every_case -> all_stand two_stand table values -> sum_stands sum numbers ->
  digit_stands digit value ->
  sum_stands (P521Schnorr_Export_sumWithEntry every_case table sum digit) (sum_with_entry has_every_case values numbers value).
Proof.
  intros every_case has_every_case table values sum numbers digit value same_case table_stands sum_holds digit_is.
  unfold sum_with_entry. destruct digit as [| index | index]; cbn [digit_stands] in digit_is.
  - subst value. exact sum_holds.
  - destruct digit_is as [is_positive is_index]. destruct (Z.eqb_spec value 0); [lia |].
    destruct (Z.ltb_spec 0 value); [| lia]. cbv zeta. unfold entry_at. rewrite <- is_index, Nat2Z.id.
    exact (same_sum_with_affine _ _ _ _ _ _ same_case sum_holds (entry_at_a_place _ _ table_stands index)).
  - destruct digit_is as [is_negative is_index]. destruct (Z.eqb_spec value 0); [lia |].
    destruct (Z.ltb_spec 0 value); [lia |]. cbv zeta. unfold entry_at. rewrite <- is_index, Nat2Z.id.
    exact (same_sum_with_affine _ _ _ _ _ _ same_case sum_holds
             (same_affine_opposite _ _ (entry_at_a_place _ _ table_stands index))).
Qed.

(* ---- The run ---- *)

(* The three tables of Lean, and the list of three of the C. *)
Definition tables_stand (tables : P521Schnorr_Export_Tables) (values : list (list affine_numbers)) : Prop :=
  match tables, values with
  | P521Schnorr_Export_Tables_mk lowest middle top, [lowest_values; middle_values; top_values] =>
    all_stand two_stand lowest lowest_values /\ all_stand two_stand middle middle_values /\ all_stand two_stand top top_values
  | _, _ => Logic.False
  end.

Definition plan_stands (plan : P521Schnorr_Export_Plan) (values : multiplication_plan) : Prop :=
  match plan, plan_chunk_digits values with
  | P521Schnorr_Export_Plan_mk multiples digits tables lowest_digits middle_digits top_digits,
    [lowest_values; middle_values; top_values] =>
    all_stand three_stand multiples (plan_multiples values) /\ all_stand digit_stands digits (plan_digits values) /\
    tables_stand tables (plan_tables values) /\ all_stand digit_stands lowest_digits lowest_values /\
    all_stand digit_stands middle_digits middle_values /\ all_stand digit_stands top_digits top_values
  | _, _ => Logic.False
  end.

Lemma same_sum_at_place : forall every_case has_every_case place sum numbers plan values,
  truth every_case = has_every_case -> sum_stands sum numbers -> plan_stands plan values ->
  sum_stands (P521Schnorr_Export_sumAtPlace every_case place sum plan)
    (sum_at_place has_every_case values (integer place) numbers).
Proof.
  intros every_case has_every_case place sum numbers
    [multiples digits [lowest middle top] lowest_digits middle_digits top_digits]
    [multiple_values digit_values chunk_values table_values] same_case sum_holds plan_holds.
  unfold plan_stands in plan_holds. cbn [plan_multiples plan_digits plan_chunk_digits plan_tables] in plan_holds.
  destruct chunk_values as [| lowest_values [| middle_values [| top_values [| other_values others]]]]; try contradiction.
  destruct plan_holds as (multiples_stand & digits_stand & tables_are & lowest_stand & middle_stand & top_stand).
  destruct table_values as [| lowest_table [| middle_table [| top_table [| other_table others]]]]; try contradiction.
  destruct tables_are as (lowest_table_stands & middle_table_stands & top_table_stands).
  unfold sum_at_place. cbn [plan_multiples plan_digits plan_chunk_digits plan_tables sum_with_chunks]. rewrite !Nat2Z.id.
  exact (same_sum_with_entry _ _ _ _ _ _ _ _ same_case top_table_stands
    (same_sum_with_entry _ _ _ _ _ _ _ _ same_case middle_table_stands
      (same_sum_with_entry _ _ _ _ _ _ _ _ same_case lowest_table_stands
        (same_sum_with_multiple _ _ _ _ _ _ _ _ same_case multiples_stand (same_twice_sum _ _ sum_holds)
          (digit_at_a_place _ _ digits_stand place))
        (digit_at_a_place _ _ lowest_stand place))
      (digit_at_a_place _ _ middle_stand place))
    (digit_at_a_place _ _ top_stand place)).
Qed.

Lemma same_sum_after : forall every_case has_every_case plan values, truth every_case = has_every_case ->
  plan_stands plan values -> forall steps, (number steps <= 257)%nat ->
  sum_stands (P521Schnorr_Export_sumAfter every_case plan steps) (sum_after has_every_case values (number steps)).
Proof.
  intros every_case has_every_case plan values same_case plan_holds steps.
  induction steps as [| steps same]; intros is_inside; [exact I |]. cbn [number] in is_inside.
  change (P521Schnorr_Export_sumAfter every_case plan (Lean.Nat_succ steps))
    with (P521Schnorr_Export_sumAtPlace every_case (minus (literal (lean_number 257)) (Lean.Nat_succ steps))
            (P521Schnorr_Export_sumAfter every_case plan steps) plan).
  cbn [number sum_after].
  replace (digit_places - Z.of_nat (S (number steps)))
    with (integer (minus (literal (lean_number 257)) (Lean.Nat_succ steps))).
  - apply same_sum_at_place; [exact same_case | apply same; lia | exact plan_holds].
  - assert (is_literal : integer (literal (lean_number 257)) = 257) by (numerals; reflexivity).
    rewrite integer_sub by (rewrite is_literal; cbn [number]; lia). rewrite is_literal. reflexivity.
Qed.

Lemma same_point_of_sum : forall sum numbers, sum_stands sum numbers ->
  three_stand (P521Schnorr_Export_pointOfSum sum) (point_of_sum numbers).
Proof.
  intros [| point] [known |] sum_holds; try contradiction; [| exact sum_holds].
  cbn [point_of_sum]. repeat split; unfold stands; numerals; reflexivity.
Qed.

Lemma same_run : forall every_case has_every_case plan values, truth every_case = has_every_case -> plan_stands plan values ->
  three_stand (P521Schnorr_Export_run every_case plan) (run_of has_every_case values).
Proof.
  intros every_case has_every_case plan values same_case plan_holds. apply same_point_of_sum.
  assert (is_257 : number (literal (lean_number 257)) = Z.to_nat digit_places) by (vm_compute; reflexivity).
  rewrite <- is_257. apply same_sum_after; [exact same_case | exact plan_holds |]. rewrite is_257. cbn. lia.
Qed.

(* ---- s G - e P ---- *)

Lemma same_multiples_from : forall count multiple step multiple_numbers step_numbers,
  three_stand multiple multiple_numbers -> three_stand step step_numbers ->
  all_stand three_stand (P521Schnorr_Export_multiplesFrom count multiple step)
    (odd_multiples_from (number count) multiple_numbers step_numbers).
Proof.
  intros count. induction count as [| count same]; intros multiple step multiple_numbers step_numbers multiple_stands step_stands;
    [constructor |].
  change (P521Schnorr_Export_multiplesFrom (Lean.Nat_succ count) multiple step)
    with (List_cons_inst1 _ multiple (P521Schnorr_Export_multiplesFrom count (P521Schnorr_Export_shortSum multiple step) step)).
  cbn [number odd_multiples_from]. constructor; [exact multiple_stands |].
  apply same; [now apply same_short_sum | exact step_stands].
Qed.

Lemma same_odd_multiples : forall point numbers, two_stand point numbers ->
  all_stand three_stand (P521Schnorr_Export_oddMultiples point) (odd_multiples numbers).
Proof.
  intros point numbers point_stands. pose proof (same_with_denominator _ _ point_stands) as first_stands.
  exact (same_multiples_from (literal (lean_number 8)) _ _ _ _ first_stands (same_twice _ _ first_stands)).
Qed.

Lemma same_chunk : forall scalar chunk, integer (P521Schnorr_Export_chunkOf scalar chunk) = chunk_of (integer scalar) (integer chunk).
Proof.
  intros scalar chunk. unfold P521Schnorr_Export_chunkOf, chunk_of, chunk_bits.
  rewrite integer_mod by (rewrite integer_pow; numerals; reflexivity). rewrite integer_div, !integer_pow, integer_mul.
  numerals. reflexivity.
Qed.

Lemma same_chunk_digits : forall window scalar chunk place, 2 <= window -> integer (literal (lean_number (Z.to_nat window))) = window ->
  integer chunk = place -> chunk_window place = window ->
  all_stand digit_stands (P521Schnorr_Export_digitsOf (literal (lean_number (Z.to_nat window))) (P521Schnorr_Export_chunkOf scalar chunk))
    (chunk_digits (integer scalar) place).
Proof.
  intros window scalar chunk place is_window window_is chunk_is known_window. unfold chunk_digits. rewrite known_window.
  rewrite <- chunk_is, <- same_chunk.
  pose proof (same_digits (literal (lean_number (Z.to_nat window))) (P521Schnorr_Export_chunkOf scalar chunk)) as same.
  rewrite window_is in same. exact (same is_window).
Qed.

Lemma same_point_digits : forall scalar,
  all_stand digit_stands (P521Schnorr_Export_digitsOf (literal (lean_number 5)) scalar) (point_digits (integer scalar)).
Proof.
  intros scalar. pose proof (same_digits (literal (lean_number 5)) scalar) as same.
  replace (integer (literal (lean_number 5))) with 5 in same by (numerals; reflexivity). apply same. lia.
Qed.

(* The plan, part by part. *)
Lemma same_plan : forall tables table_values generator_scalar point_scalar point numbers,
  tables_stand tables table_values -> two_stand point numbers ->
  plan_stands (P521Schnorr_Export_planOf tables generator_scalar point_scalar point)
    (plan_of table_values (integer generator_scalar) (integer point_scalar) numbers).
Proof.
  intros tables table_values generator_scalar point_scalar point numbers tables_are point_stands.
  unfold plan_of. cbn [map].
  change (P521Schnorr_Export_planOf tables generator_scalar point_scalar point)
    with (P521Schnorr_Export_Plan_mk (P521Schnorr_Export_oddMultiples (P521Schnorr_Export_affineOpposite point))
            (P521Schnorr_Export_digitsOf (literal (lean_number 5)) point_scalar) tables
            (P521Schnorr_Export_digitsOf (literal (lean_number (Z.to_nat 10))) (P521Schnorr_Export_chunkOf generator_scalar (literal zero)))
            (P521Schnorr_Export_digitsOf (literal (lean_number (Z.to_nat 10))) (P521Schnorr_Export_chunkOf generator_scalar (literal one)))
            (P521Schnorr_Export_digitsOf (literal (lean_number (Z.to_nat 5))) (P521Schnorr_Export_chunkOf generator_scalar (literal two)))).
  unfold plan_stands. cbn [plan_multiples plan_digits plan_chunk_digits plan_tables].
  split; [exact (same_odd_multiples _ _ (same_affine_opposite _ _ point_stands)) |].
  split; [exact (same_point_digits point_scalar) |]. split; [exact tables_are |].
  split; [apply same_chunk_digits; [lia | numerals; reflexivity | numerals; reflexivity | reflexivity] |].
  split; [apply same_chunk_digits; [lia | numerals; reflexivity | numerals; reflexivity | reflexivity] |].
  apply same_chunk_digits; [lia | numerals; reflexivity | numerals; reflexivity | reflexivity].
Qed.

(* The choice between the two runs, whatever they are: Rocq must not compute them to compare them. *)
Lemma same_choice_of_run : forall fast whole fast_numbers whole_numbers,
  three_stand fast fast_numbers -> three_stand whole whole_numbers ->
  three_stand (cond P521Schnorr_Export_Jacobian (P521Schnorr_Export_isInfinity fast) whole fast)
    (if is_infinity fast_numbers then whole_numbers else fast_numbers).
Proof.
  intros fast whole fast_numbers whole_numbers fast_stands whole_stands.
  exact (sum_of_choice _ _ _ _ _ _ (same_infinity _ _ fast_stands) whole_stands fast_stands).
Qed.

(* Rocq opens the definition of the result first, and the two runs last: a run opened is 257 places. *)
Strategy expand [P521Schnorr_Export_resultOf P521Schnorr_Export_generatorMinusPoint generator_minus_point].
Strategy opaque [P521Schnorr_Export_run run_of].

Lemma lean_result : forall plan, P521Schnorr_Export_resultOf plan
  = cond P521Schnorr_Export_Jacobian (P521Schnorr_Export_isInfinity (P521Schnorr_Export_run Bool_false plan))
      (P521Schnorr_Export_run Bool_true plan) (P521Schnorr_Export_run Bool_false plan).
Proof. reflexivity. Qed.

Lemma same_result : forall plan values, plan_stands plan values ->
  three_stand (P521Schnorr_Export_resultOf plan) (if is_infinity (run_of false values) then run_of true values else run_of false values).
Proof.
  intros plan values plan_holds. rewrite lean_result.
  exact (same_choice_of_run _ _ _ _ (same_run Bool_false false plan values eq_refl plan_holds)
           (same_run Bool_true true plan values eq_refl plan_holds)).
Qed.

(* Lean's s G - e P and the one of the C: three numbers that are the same modulo p. *)
Theorem same_generator_minus_point : forall tables table_values generator_scalar point_scalar point numbers,
  tables_stand tables table_values -> two_stand point numbers ->
  three_stand (P521Schnorr_Export_generatorMinusPoint tables generator_scalar point_scalar point)
    (generator_minus_point table_values (integer generator_scalar) (integer point_scalar) numbers).
Proof.
  intros tables table_values generator_scalar point_scalar point numbers tables_are point_stands.
  pose proof (same_plan tables table_values generator_scalar point_scalar point numbers tables_are point_stands) as plan_holds.
  exact (same_result _ _ plan_holds).
Qed.

(* ---- The test of the tables ---- *)

Lemma same_spaced : forall step step_numbers, three_stand step step_numbers ->
  forall others values, all_stand two_stand others values -> forall before before_numbers, two_stand before before_numbers ->
  truth (P521Schnorr_Export_areSpaced step before others) = are_spaced step_numbers before_numbers values.
Proof.
  intros step step_numbers step_stands others values they_stand.
  induction they_stand as [| next others value other_values next_stands _ same]; intros before before_numbers before_stands;
    [reflexivity |].
  change (P521Schnorr_Export_areSpaced step before (List_cons_inst1 _ next others))
    with (Bool_and (P521Schnorr_Export_isPoint (P521Schnorr_Export_shortSum (P521Schnorr_Export_withDenominator before) step) next)
            (P521Schnorr_Export_areSpaced step next others)).
  rewrite same_and, (same next value next_stands). cbn [are_spaced]. f_equal.
  exact (same_is_point _ _ _ _ (same_short_sum _ _ _ _ (same_with_denominator _ _ before_stands) step_stands) next_stands).
Qed.

Lemma same_count : forall (table : List_inst1 P521Schnorr_Export_Affine) values, all_stand two_stand table values ->
  number (List_length_inst1 _ table) = length values.
Proof.
  intros table values they_stand. induction they_stand as [| first others value other_values _ _ same]; [reflexivity |].
  cbn [length]. rewrite <- same. reflexivity.
Qed.

Lemma same_odd_table : forall count table values, all_stand two_stand table values ->
  truth (P521Schnorr_Export_areOddMultiples count table) = are_odd_multiples (number count) values.
Proof.
  intros count table values they_stand. destruct they_stand as [| first others value other_values first_stands others_stand];
    [reflexivity |].
  change (P521Schnorr_Export_areOddMultiples count (List_cons_inst1 _ first others))
    with (Bool_and (Nat_beq (HAdd_hAdd_inst7 _ _ _ (instHAdd_inst1 Lean.Nat instAddNat) (List_length_inst1 _ others) (literal one)) count)
            (P521Schnorr_Export_areSpaced (P521Schnorr_Export_twice (P521Schnorr_Export_withDenominator first)) first others)).
  rewrite same_and, same_question, integer_add. numerals. cbn [are_odd_multiples]. f_equal.
  - rewrite (same_count _ _ others_stand). destruct (Nat.eqb_spec (length other_values + 1) (number count)); [apply Z.eqb_eq | apply Z.eqb_neq]; lia.
  - exact (same_spaced _ _ (same_twice _ _ (same_with_denominator _ _ first_stands)) _ _ others_stand _ _ first_stands).
Qed.

Lemma same_doubled_times : forall count point numbers, three_stand point numbers ->
  three_stand (P521Schnorr_Export_doubledTimes count point) (doubled_times (number count) numbers).
Proof.
  intros count point numbers point_stands. induction count as [| count same]; [exact point_stands |]. exact (same_twice _ _ same).
Qed.

Lemma same_next_base : forall table next values next_values, all_stand two_stand table values -> all_stand two_stand next next_values ->
  truth (P521Schnorr_Export_isNextBase table next) = is_next_base values next_values.
Proof.
  intros table next values next_values table_stands next_stands.
  exact (same_is_point _ _ _ _
           (same_doubled_times (literal (lean_number 256)) _ _ (same_with_denominator _ _ (entry_at_a_place _ _ table_stands (literal zero))))
           (entry_at_a_place _ _ next_stands (literal zero))).
Qed.
