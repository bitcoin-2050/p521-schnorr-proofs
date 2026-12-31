(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The copy of words in C, `p521_copy_words` of src/limbs.h. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Specification Program Specs Operands PointMemory.
Local Open Scope Z_scope.

Lemma body_copy_words : semax_body Vprog Gprog f_p521_copy_words copy_words_spec.
Proof.
  start_function. rename H into is_placed.
  pose proof (reading_share_alone_is_readable _ destination_share _ _ ltac:(assumption) is_placed) as is_readable.
  destruct layout as [source_share|]; cbn [value_before kept_value reading_share_alone placed_alone] in *.
  - forward_for_simple_bound count (EX copied : Z,
      PROP ()
      LOCAL (temp _destination destination; temp _source source;
             temp _word_count (Vlong (Int64.repr count)))
      SEP (data_at destination_share (tarray tulong count)
             (words (sublist 0 copied numbers) ++ Zrepeat Vundef (count - copied)) destination;
           data_at source_share (tarray tulong count) (words numbers) source))%assert.
    + entailer!. rewrite data_at__tarray. apply derives_refl.
    + forward.
      { entailer!. rewrite Znth_words by lia. exact I. }
      rewrite Znth_words by lia.
      forward.
      entailer!. apply derives_refl'. f_equal. unfold words. list_solve.
    + entailer!. apply derives_refl'. f_equal. unfold words. list_solve.
  - subst source.
    forward_for_simple_bound count (EX copied : Z,
      PROP ()
      LOCAL (temp _destination destination; temp _source destination;
             temp _word_count (Vlong (Int64.repr count)))
      SEP (data_at destination_share (tarray tulong count) (words numbers) destination))%assert.
    + entailer!.
    + forward.
      { entailer!. rewrite Znth_words by lia. exact I. }
      rewrite Znth_words by lia.
      forward.
      entailer!. apply derives_refl'. f_equal. unfold words. list_solve.
    + entailer!.
Qed.
