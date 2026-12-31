(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Every function keeps its promise, with the same list of promises for all: no function counts on a
   promise that is not proved here, except the two of `assumed_specs`, which ASSUMPTIONS.md describes. *)

Require Import VST.floyd.proofauto.
From P521SchnorrGenerated Require Import library.
From P521SchnorrC Require Import Program Specs Int128 WordCopies Columns FieldAdd FieldMul ConstantTime
  FieldLinear FieldSquare RunDoubling CanonicalForm FieldQuestions FieldChoices FieldRoot
  FieldInversion FieldBytes Keccak Sponge Framing PointSpecs EncodingSpecs PointCopies PointQuestions PointDouble
  PointAddition Encoding ScalarSpecs ScalarReading PublicNumbers WnafDigits ScalarArithmeticSpecs
  ScalarArithmetic WideColumns ScalarFold ScalarProduct MultiplicationSpecs RunningSums OddMultiples
  MultiplicationPlan MultiplicationRun PublicKeySpecs PublicKey VerifySpecs Verify.

#[export] Existing Instance NullExtension.Espec.

Theorem every_function_keeps_its_promise :
  semax_func Vprog Gprog (Genv.globalenv prog) proved_functions proved_specs.
Proof.
  unfold proved_functions, proved_specs, point_functions, point_specs, encoding_functions, encoding_specs,
    scalar_functions, scalar_specs, arithmetic_functions, arithmetic_specs, multiplication_functions,
    multiplication_specs, key_functions, key_specs,
    verify_functions, verify_specs.
  cbn [app].
  semax_func_cons body_uint128_set.
  semax_func_cons body_uint128_add_word.
  semax_func_cons body_uint128_add.
  semax_func_cons body_uint128_add_product.
  semax_func_cons body_uint128_shift_right.
  semax_func_cons body_uint128_low_word.
  semax_func_cons body_take_limb.
  semax_func_cons body_copy_words.
  semax_func_cons body_store_sums.
  semax_func_cons body_field_add.
  semax_func_cons body_field_mul.
  semax_func_cons body_mask_from_bit.
  semax_func_cons body_mask_if_zero.
  semax_func_cons body_mask_is_yes.
  semax_func_cons body_select_word.
  semax_func_cons body_select_words.
  semax_func_cons body_zero_words.
  semax_func_cons body_field_copy.
  semax_func_cons body_field_sub.
  semax_func_cons body_field_negate.
  semax_func_cons body_field_double.
  semax_func_cons body_field_mul_small.
  semax_func_cons body_field_square_inlined.
  semax_func_cons body_field_square.
  semax_func_cons body_field_square_repeatedly.
  semax_func_cons body_double_run.
  semax_func_cons body_ripple_carry.
  semax_func_cons body_turn_prime_into_zero.
  semax_func_cons body_canonical_limbs.
  semax_func_cons body_field_is_zero.
  semax_func_cons body_field_is_odd.
  semax_func_cons body_field_equals.
  semax_func_cons body_field_select.
  semax_func_cons body_field_negate_if.
  semax_func_cons body_field_sqrt.
  semax_func_cons body_field_invert.
  semax_func_cons body_limbs_from_bytes.
  semax_func_cons body_bytes_from_limbs.
  semax_func_cons body_field_to_bytes.
  semax_func_cons body_is_below_prime.
  semax_func_cons body_field_from_bytes.
  semax_func_cons body_rotate_left.
  semax_func_cons body_keccak_theta.
  semax_func_cons body_keccak_rho_pi.
  semax_func_cons body_keccak_chi.
  semax_func_cons body_keccak_permute.
  semax_func_cons body_keccak_xor_byte.
  semax_func_cons body_keccak_byte.
  semax_func_cons body_shake256_init.
  semax_func_cons body_shake256_absorb.
  semax_func_cons body_shake256_squeeze.
  semax_func_cons body_absorb_length.
  semax_func_cons body_absorb_field.
  semax_func_cons body_start_hash.
  semax_func_cons body_hash_fields_of_profile.
  semax_func_cons body_hash_fields.
  semax_func_cons body_challenge.
  semax_func_cons body_affine_copy.
  semax_func_cons body_jacobian_copy.
  semax_func_cons body_affine_generator.
  semax_func_cons body_jacobian_infinity.
  semax_func_cons body_affine_negate.
  semax_func_cons body_jacobian_negate.
  semax_func_cons body_affine_to_jacobian.
  semax_func_cons body_curve_right_side.
  semax_func_cons body_affine_is_on_curve.
  semax_func_cons body_affine_from_x_and_parity.
  semax_func_cons body_jacobian_is_infinity.
  semax_func_cons body_jacobian_equals_affine.
  semax_func_cons body_jacobian_equals.
  semax_func_cons body_jacobian_double.
  semax_func_cons body_bring_to_common_denominator.
  semax_func_cons body_finish_addition.
  semax_func_cons body_jacobian_add_affine_unchecked.
  semax_func_cons body_jacobian_add_unchecked.
  semax_func_cons body_jacobian_add_checked.
  semax_func_cons body_jacobian_add_affine_checked.
  semax_func_cons body_copy_bytes.
  semax_func_cons body_encode_point.
  semax_func_cons body_decode_coordinate.
  semax_func_cons body_decode_point.
  semax_func_cons body_split_signature.
  semax_func_cons body_join_signature.
  semax_func_cons body_subtract_limbs.
  semax_func_cons body_is_below_order.
  semax_func_cons body_scalar_from_bytes.
  semax_func_cons body_public_number_from_bytes.
  semax_func_cons body_public_number_word.
  semax_func_cons body_public_number_bits.
  semax_func_cons body_public_number_slice.
  semax_func_cons body_wnaf_digits.
  semax_func_cons body_scalar_copy.
  semax_func_cons body_scalar_to_bytes.
  semax_func_cons body_scalar_zero_mask.
  semax_func_cons body_scalar_is_zero.
  semax_func_cons body_scalar_odd_mask.
  semax_func_cons body_scalar_select.
  semax_func_cons body_subtract_order_once.
  semax_func_cons body_scalar_add.
  semax_func_cons body_scalar_negate.
  semax_func_cons body_carry_wide_columns.
  semax_func_cons body_bits_from_521.
  semax_func_cons body_fold_at_bit_521.
  semax_func_cons body_scalar_reduce_wide.
  semax_func_cons body_scalar_from_bytes_reduced.
  semax_func_cons body_scalar_mul.
  semax_func_cons body_running_double.
  semax_func_cons body_running_add.
  semax_func_cons body_running_add_affine.
  semax_func_cons body_odd_multiple_index.
  semax_func_cons body_odd_multiples.
  semax_func_cons body_plan_chunk.
  semax_func_cons body_plan_init.
  semax_func_cons body_chunk_table.
  semax_func_cons body_plan_add_chunk_term.
  semax_func_cons body_running_add_multiple.
  semax_func_cons body_plan_run.
  semax_func_cons body_generator_minus_point.
  semax_func_cons body_zero_bytes.
  semax_func_cons body_start_detail.
  semax_func_cons body_public_key_zero.
  semax_func_cons body_public_key_status.
  semax_func_cons body_public_key_set.
  semax_func_cons body_public_key_parse.
  semax_func_cons body_public_key_serialize.
  semax_func_cons body_decode_parts.
  semax_func_cons body_read_wire.
  semax_func_cons body_decode_signature.
  semax_func_cons body_public_key_point.
  semax_func_cons body_equation_holds.
  semax_func_cons body_verify_parts.
  semax_func_cons body_verify_wire.
  semax_func_cons body_schnorr_verify.
Qed.
