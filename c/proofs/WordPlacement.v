(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Where a choice between two arrays of words writes. The library writes `p521_select_words(limbs, mask,
   plus_one, limbs, 9)`: the result may be the array chosen when the answer is yes, the other one, a third
   array, or the only array of the three. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Program.
Local Open Scope Z_scope.

Inductive word_placement : Type :=
  | words_apart (yes_share no_share : share)
  | selected_is_yes (no_share : share)
  | selected_is_no (yes_share : share)
  | one_array_for_all.

Definition words_placed (layout : word_placement) (selected if_yes if_no : val) : Prop :=
  match layout with
  | words_apart yes_share no_share => readable_share yes_share /\ readable_share no_share
  | selected_is_yes no_share => readable_share no_share /\ selected = if_yes
  | selected_is_no yes_share => readable_share yes_share /\ selected = if_no
  | one_array_for_all => selected = if_yes /\ selected = if_no
  end.

Definition words_before (layout : word_placement) (selected_share : share) (selected if_yes if_no : val)
    (yes_words no_words : list Z) (count : Z) : mpred :=
  match layout with
  | words_apart yes_share no_share =>
      data_at_ selected_share (tarray tulong count) selected *
      data_at yes_share (tarray tulong count) (words yes_words) if_yes *
      data_at no_share (tarray tulong count) (words no_words) if_no
  | selected_is_yes no_share =>
      data_at selected_share (tarray tulong count) (words yes_words) selected *
      data_at no_share (tarray tulong count) (words no_words) if_no
  | selected_is_no yes_share =>
      data_at selected_share (tarray tulong count) (words no_words) selected *
      data_at yes_share (tarray tulong count) (words yes_words) if_yes
  | one_array_for_all =>
      !! (yes_words = no_words) && data_at selected_share (tarray tulong count) (words yes_words) selected
  end%logic.

Definition kept_words (layout : word_placement) (if_yes if_no : val) (yes_words no_words : list Z)
    (count : Z) : mpred :=
  match layout with
  | words_apart yes_share no_share =>
      data_at yes_share (tarray tulong count) (words yes_words) if_yes *
      data_at no_share (tarray tulong count) (words no_words) if_no
  | selected_is_yes no_share => data_at no_share (tarray tulong count) (words no_words) if_no
  | selected_is_no yes_share => data_at yes_share (tarray tulong count) (words yes_words) if_yes
  | one_array_for_all => emp
  end%logic.
