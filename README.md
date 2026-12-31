# bitcoin2050-p521-schnorr-proofs

Machine-checked proofs about `bitcoin2050-p521-schnorr`, the Schnorr signatures on P-521, in C and in Rust. The two libraries are proved against one statement of what they must compute. Each proof is tied to the exact source it read, by its SHA-256.

**The verification of a signature is proved, in Rust and in C.** In Rust, for any bytes given as a key, a message and a signature, the crate accepts exactly when draft 6 of libp521 accepts, and never panics. In C, for a key that `p521_schnorr_public_key_parse` read and any bytes given as a message and a signature, `p521_schnorr_verify` returns `P521_SCHNORR_OK` exactly when the draft accepts, and does nothing that C leaves undefined ([the theorems](#the-verification-of-a-signature)).

**The proofs cover the functions of the tables below, and nothing else.** Signing, the making of keys, the batch, the modules `tweak`, `derivation`, `musig2`, `adaptor` and `frost`, the time that the code takes and the machine code have no proof here: the libraries test them. No proof here says that nobody can forge a signature.

**The signatures are not post-quantum.** P-521 is an elliptic curve: a large quantum computer breaks it. No proof here changes that.

## What is proved

| Language | Function | What it gives, modulo p = 2^521 - 1 | Theorem |
| --- | --- | --- | --- |
| Rust and C | `FieldElement::add`, `p521_field_add` | the sum | `P521Schnorr.Rust.add_spec`, `FieldAdd.body_field_add` |
| Rust and C | `FieldElement::mul`, `p521_field_mul` | the product | `P521Schnorr.Rust.mul_spec`, `FieldMul.body_field_mul` |
| Rust and C | `FieldElement::sub`, `p521_field_sub` | the difference | `P521Schnorr.Rust.sub_spec`, `FieldLinear.body_field_sub` |
| Rust and C | `FieldElement::negate`, `p521_field_negate` | the opposite | `P521Schnorr.Rust.negate_spec`, `FieldLinear.body_field_negate` |
| Rust and C | `FieldElement::double`, `p521_field_double` | twice the element | `P521Schnorr.Rust.double_spec`, `FieldLinear.body_field_double` |
| Rust and C | `FieldElement::mul_small`, `p521_field_mul_small` | the element times a number of at most 16 | `P521Schnorr.Rust.mulSmall_spec`, `FieldLinear.body_field_mul_small` |
| Rust and C | `FieldElement::square`, `p521_field_square` | the square | `P521Schnorr.Rust.square_spec`, `FieldSquare.body_field_square` |
| Rust and C | `FieldElement::square_repeatedly`, `p521_field_square_repeatedly` | the square of the square, and so on `count` times | `P521Schnorr.Rust.squareRepeatedly_spec`, `FieldSquare.body_field_square_repeatedly` |
| Rust | `FieldElement::invert` | the inverse, and zero for zero | `P521Schnorr.Rust.invert_spec` |
| C | `p521_field_invert` | the power p - 2, the inverse since p is prime | `FieldInversion.body_field_invert` |
| Rust and C | `FieldElement::canonical_limbs`, `p521_field_canonical_limbs` | the only form of the element below p | `P521Schnorr.Rust.canonicalLimbs_spec`, `CanonicalForm.body_canonical_limbs` |
| Rust and C | `FieldElement::is_zero`, `p521_field_is_zero` | whether the element is zero | `P521Schnorr.Rust.isZero_spec`, `FieldQuestions.body_field_is_zero` |
| Rust and C | `FieldElement::is_odd`, `p521_field_is_odd` | whether its form below p is odd | `P521Schnorr.Rust.isOdd_spec`, `FieldQuestions.body_field_is_odd` |
| Rust and C | `FieldElement::equals`, `p521_field_equals` | whether two elements are the same | `P521Schnorr.Rust.equals_spec`, `FieldQuestions.body_field_equals` |
| Rust and C | `FieldElement::select`, `p521_field_select` | one element or the other, by a mask | `P521Schnorr.Rust.select_spec`, `FieldChoices.body_field_select` |
| Rust and C | `FieldElement::negate_if`, `p521_field_negate_if` | the element or its opposite, by a mask | `P521Schnorr.Rust.negateIf_spec`, `FieldChoices.body_field_negate_if` |
| Rust | `FieldElement::sqrt` | a square root, or nothing exactly when there is none | `P521Schnorr.Rust.sqrt_spec` |
| C | `p521_field_sqrt` | the power (p + 1) / 4 and 1 when its square is the element; 0 otherwise, with the element left alone | `FieldRoot.body_field_sqrt` |
| Rust and C | `FieldElement::from_bytes`, `p521_field_from_bytes` | the element of 66 bytes, refused exactly when their number is p or more | `P521Schnorr.Rust.fromBytes_spec`, `FieldBytes.body_field_from_bytes` |
| Rust and C | `FieldElement::to_bytes`, `p521_field_to_bytes` | the 66 bytes of its form below p | `P521Schnorr.Rust.toBytes_spec`, `FieldBytes.body_field_to_bytes` |
| Rust | `FieldElement::from_small` | the element of a number of 32 bits | `P521Schnorr.Rust.fromSmall_spec` |
| Rust | `FieldElement::ZERO`, `FieldElement::ONE` | zero and one | `P521Schnorr.Rust.limbsOf_zero`, `P521Schnorr.Rust.one_spec` |
| Rust | `FieldElement::from_tight_limbs` | nine limbs as they are, refused exactly when one is too large | `P521Schnorr.Rust.fromTightLimbs_spec` |
| Rust | `FieldElement::limbs` | the nine limbs as they are | `P521Schnorr.Rust.limbs_spec` |

**That is every function of `src/field.rs`, and every function of `src/field.h` that the library calls.** The private ones are proved on the way.

This holds for all elements of the field, in the form that the code keeps them, and the elements that come out have the same form. The Rust never panics. The C reads and writes only the memory it was given, and does nothing undefined.

The inverse and the square root rest on p, the `fieldPrime` of the specification, being prime. That is proved too, by the test of Lucas and Lehmer, which the kernel computes (`P521Schnorr.fieldPrime_isPrime`). It is proved in Lean only: the theorems of the inverse and of the square root in C say which power the function computes, and, for the root, that its square was compared with the element; that the power is the inverse, or a root whenever there is one, is the fact about p.

In C, the result may be one of the operands, and the two operands may be one element. The library does it: of its 254 calls to these functions, 82 write over an operand, the additions of points and the numbers modulo n counted. The theorems hold for the five ways to place three elements, three points or three scalars, that are either the same or apart, and for the two ways to place a result and one operand (`c/proofs/Operands.v`). The checker reads every call of the library and refuses one that no theorem covers; it also refuses a call of the repeated square, the inverse, the square root, the comparison or the choice between two scalars that writes over its operand, since their theorems ask for a result apart.

The statements are in [specification/P521Schnorr/Arithmetic.lean](specification/P521Schnorr/Arithmetic.lean), in words of ordinary arithmetic. Read them first: a proof is worth what its statement says.

In C, the functions that these call are proved as well. Their theorems say what each step writes, in the words of `c/proofs/Specs.v`, and `Linking.every_function_keeps_its_promise` joins them all: every function is proved with the same list of promises, and only two promises are left without a proof, the two functions that go through `volatile` ([ASSUMPTIONS.md](ASSUMPTIONS.md), point 9). The constants are read from the memory: `Constants.constants_hold_what_the_specification_says` says that those the source writes are zero in the field, the offsets of ρ and the constants of ι that FIPS 202 computes, the three texts of the draft with their spans and the limbs of n, and `Constants.constants_are_variables_of_the_program` that they are variables of the library, only read.

| Function of the C | Theorem |
| --- | --- |
| `p521_uint128_set` | `Int128.body_uint128_set` |
| `p521_uint128_add_word` | `Int128.body_uint128_add_word` |
| `p521_uint128_add` | `Int128.body_uint128_add` |
| `p521_uint128_add_product` | `Int128.body_uint128_add_product` |
| `p521_uint128_shift_right` | `Int128.body_uint128_shift_right` |
| `p521_uint128_low_word` | `Int128.body_uint128_low_word` |
| `p521_copy_words` | `WordCopies.body_copy_words` |
| `p521_field_store_sums` | `FieldAdd.body_store_sums` |
| `p521_take_limb` | `Columns.body_take_limb` |
| `p521_field_square_inlined` | `FieldSquare.body_field_square_inlined` |
| `p521_mask_from_bit` | `ConstantTime.body_mask_from_bit` |
| `p521_mask_if_zero` | `ConstantTime.body_mask_if_zero` |
| `p521_mask_is_yes` | `ConstantTime.body_mask_is_yes` |
| `p521_select_word` | `ConstantTime.body_select_word` |
| `p521_select_words` | `ConstantTime.body_select_words` |
| `p521_zero_words` | `FieldLinear.body_zero_words` |
| `p521_field_copy` | `FieldLinear.body_field_copy` |
| `p521_double_run` | `RunDoubling.body_double_run` |
| `p521_field_ripple_carry` | `CanonicalForm.body_ripple_carry` |
| `p521_field_turn_prime_into_zero` | `CanonicalForm.body_turn_prime_into_zero` |
| `p521_limbs_from_bytes` | `FieldBytes.body_limbs_from_bytes` |
| `p521_bytes_from_limbs` | `FieldBytes.body_bytes_from_limbs` |
| `p521_is_below_prime` | `FieldBytes.body_is_below_prime` |

## SHAKE256 and the hashes of the draft

| Language | Function | What it gives | Theorem |
| --- | --- | --- | --- |
| Rust | `permute` | Keccak-f[1600] of the state | `P521Schnorr.Rust.permute_spec` |
| Rust | `theta`, `rho_and_pi`, `chi_and_iota` | the steps θ, π after ρ, and ι after χ | `P521Schnorr.Rust.theta_spec`, `P521Schnorr.Rust.rhoAndPi_spec`, `P521Schnorr.Rust.chiAndIota_spec` |
| Rust | `column_parity`, `column_correction`, `corrected_lane`, `moved_lane`, `mixed_lane` | what these steps read and give at each place: `C[x]`, `D[x]`, and the lane of θ, of π after ρ, and of ι after χ | `P521Schnorr.Rust.columnParity_spec`, `P521Schnorr.Rust.columnCorrection_spec`, `P521Schnorr.Rust.correctedLane_spec`, `P521Schnorr.Rust.movedLane_spec`, `P521Schnorr.Rust.mixedLane_spec` |
| Rust | `Shake256::new`, `Shake256::absorb` | the state of the sponge after any bytes | `P521Schnorr.Rust.new_spec`, `P521Schnorr.Rust.absorb_spec` |
| Rust | `Shake256::absorb_byte`, `Shake256::absorb_lane`, `Shake256::advance`, `lane_of_bytes` | the same after one byte, and after eight bytes where a lane begins; the end of a block; the lane that eight bytes hold | `P521Schnorr.Rust.absorbByte_spec`, `P521Schnorr.Rust.absorbLane_spec`, `P521Schnorr.Rust.advance_spec`, `P521Schnorr.Rust.laneOfBytes_spec` |
| Rust | `Shake256::squeeze` | SHAKE256 of every byte absorbed, for any length | `P521Schnorr.Rust.squeeze_spec` |
| Rust | `absorb_length`, `absorb_field`, `start_hash` | `U64(L)`, `F(x)` and the start of every hash of the draft | `P521Schnorr.Rust.absorbLength_spec`, `P521Schnorr.Rust.absorbField_spec`, `P521Schnorr.Rust.startHash_spec` |
| Rust | `hash_three_fields` | `D(L, tag, x1, x2, x3)` | `P521Schnorr.Rust.hashThreeFields_spec` |
| Rust | `challenge` | `D(32, "schnorr/challenge", C(R), C(P), m)`, the challenge of a signature | `P521Schnorr.Rust.challenge_spec` |
| C | `p521_keccak_permute`, with `p521_keccak_theta`, `p521_keccak_rho_pi`, `p521_keccak_chi` and `p521_rotate_left` | Keccak-f[1600] of the state, with the work space wiped | `Keccak.body_keccak_permute`, `Keccak.body_keccak_theta`, `Keccak.body_keccak_rho_pi`, `Keccak.body_keccak_chi`, `Keccak.body_rotate_left` |
| C | `p521_shake256_init`, `p521_shake256_absorb`, with `p521_keccak_xor_byte` | the state of the sponge after any bytes; no byte may sit at NULL | `Sponge.body_shake256_init`, `Sponge.body_shake256_absorb`, `Sponge.body_keccak_xor_byte` |
| C | `p521_shake256_squeeze`, with `p521_keccak_byte` | SHAKE256 of every byte absorbed, for any length, and the sponge wiped | `Sponge.body_shake256_squeeze`, `Sponge.body_keccak_byte` |
| C | `p521_absorb_length`, `p521_absorb_field`, `p521_start_hash` | `U64(L)`, `F(x)` and the start of every hash of the draft | `Framing.body_absorb_length`, `Framing.body_absorb_field`, `Framing.body_start_hash` |
| C | `p521_hash_fields_of_profile`, `p521_hash_fields` | `D(L, tag, x1, ..., xN)` for any list of fields | `Framing.body_hash_fields_of_profile`, `Framing.body_hash_fields` |
| C | `p521_challenge` | `D(32, "schnorr/challenge", C(R), C(P), m)` | `Framing.body_challenge` |

**That is every function of `src/keccak.rs`.** `Shake256::xor_byte` and `low_byte` are proved on the way (`P521Schnorr.Rust.xorByte_spec`, `P521Schnorr.Rust.lowByte_spec`).

SHAKE256 is written in [specification/P521Schnorr/Shake.lean](specification/P521Schnorr/Shake.lean) as FIPS 202 gives it, for messages of bytes: the five steps on lanes, the sponge on blocks of 136 bytes, the padding of Appendix B.2. The offsets of ρ and the constants of ι are computed there by Algorithms 2 and 5; the kernel checks that the tables of the crate hold the same numbers. The hashes of the draft are in [specification/P521Schnorr/Draft.lean](specification/P521Schnorr/Draft.lean). The theorems hold for every message, every tag and every length asked for, and the Rust never panics.

The C absorbs one byte at a time, the Rust one byte or the eight bytes of a lane, and both permute when a block is full; the specification absorbs whole blocks. `rust/P521SchnorrRust/SpongeBytes.lean` and `c/proofs/SpongeBytes.v` show that all give the same state and the same output. The C is proved against [c/proofs/SpecificationShake.v](c/proofs/SpecificationShake.v), the Rocq text of `Shake.lean` and `Draft.lean`, and `c/import/SameHash.v` proves that this text says the same functions as Lean does ([below](#the-c-and-the-specification-in-lean)); the tests of the checker also compute both texts and compare them with Python's `hashlib`. In C, the work space of the permutation and the sponge after squeezing are wiped through `p521_wipe` (point 9 of [ASSUMPTIONS.md](ASSUMPTIONS.md)), and the tables of the permutation and the texts of the draft are read from global variables, whose values `Constants.constants_hold_what_the_specification_says` checks against the specification.

## The points of the curve

A point is infinity, or two numbers x and y below p with `y^2 = x^3 - 3x + b` modulo p. Their addition is written in [specification/P521Schnorr/Curve.lean](specification/P521Schnorr/Curve.lean) with whole numbers. It is proved to be the one of the elliptic curve of Mathlib with the same equation, which is a commutative group there:

| Of the specification | What is proved | Theorem |
| --- | --- | --- |
| `CurvePoint` | its points on the curve are the points of Mathlib, one for one, and there are n of them | `P521Schnorr.groupPoint_injective`, `P521Schnorr.groupPoint_surjective`, `P521Schnorr.card_points` |
| `basePoint`, `groupOrder` | the base point G has the order n, and n is prime | `P521Schnorr.addOrderOf_basePoint`, `P521Schnorr.groupOrder_isPrime` |
| `pointSum` | the sum of the group, for equal points, opposite points and infinity too | `P521Schnorr.groupPoint_pointSum` |
| `oppositePoint` | the opposite of the group | `P521Schnorr.groupPoint_oppositePoint` |
| `pointMultiple` | the multiple of the group | `P521Schnorr.groupPoint_pointMultiple` |

Then each function of the crate, for any points of the curve, against this specification. Each function of the C is proved to compute the formula of the table below, wherever its result is, and [this formula is the one of the specification](#the-c-and-the-specification-in-lean):

| Language | Function | What it gives | Theorem |
| --- | --- | --- | --- |
| Rust | `JacobianPoint::double` | P + P, for every point | `P521Schnorr.Rust.jacobianDouble_spec` |
| Rust | `JacobianPoint::add_checked` | P + Q, for any two points | `P521Schnorr.Rust.addChecked_spec` |
| Rust | `JacobianPoint::add_unchecked`, `JacobianPoint::add_affine_unchecked` | P + Q when both are finite and have a different x; infinity in every other case, where it can be wrong | `P521Schnorr.Rust.addUnchecked_spec`, `P521Schnorr.Rust.addAffineUnchecked_spec` |
| Rust | `JacobianPoint::negate`, `AffinePoint::negate` | the opposite point | `P521Schnorr.Rust.jacobianNegate_spec`, `P521Schnorr.Rust.affineNegate_spec` |
| Rust | `JacobianPoint::is_infinity` | whether the point is infinity | `P521Schnorr.Rust.isInfinity_spec` |
| Rust | `JacobianPoint::equals_affine`, `AffinePoint::equals` | whether two points are the same | `P521Schnorr.Rust.equalsAffine_spec`, `P521Schnorr.Rust.affineEquals_spec` |
| Rust | `JacobianPoint::equals` | whether two points are the same and not infinity | `P521Schnorr.Rust.jacobianEquals_spec` |
| Rust | `AffinePoint::to_jacobian`, `JacobianPoint::to_affine` | the same point in the other coordinates, and nothing for infinity | `P521Schnorr.Rust.toJacobian_spec`, `P521Schnorr.Rust.toAffine_spec` |
| Rust | `AffinePoint::from_x_and_parity` | the point with this x and this parity of y, and nothing exactly when there is none | `P521Schnorr.Rust.fromXAndParity_spec` |
| Rust | `AffinePoint::is_on_curve`, `AffinePoint::from_coordinates` | whether two coordinates are those of a point, and this point | `P521Schnorr.Rust.isOnCurve_spec`, `P521Schnorr.Rust.fromCoordinates_spec` |
| Rust | `AffinePoint::x_coordinate`, `AffinePoint::y_coordinate` | the coordinates as they are | `P521Schnorr.Rust.xCoordinate_spec`, `P521Schnorr.Rust.yCoordinate_spec` |
| Rust | `AffinePoint::GENERATOR`, `JacobianPoint::INFINITY` | the base point G, and infinity | `P521Schnorr.Rust.generator_spec`, `P521Schnorr.Rust.infinity_spec` |
| C | `p521_jacobian_double` | `doubled` | `PointDouble.body_jacobian_double` |
| C | `p521_jacobian_add_checked`, `p521_jacobian_add_affine_checked` | `checkedSum` | `PointAddition.body_jacobian_add_checked`, `PointAddition.body_jacobian_add_affine_checked` |
| C | `p521_jacobian_add_unchecked` | `uncheckedSum` | `PointAddition.body_jacobian_add_unchecked` |
| C | `p521_jacobian_add_affine_unchecked` | `uncheckedSumWithAffine` | `PointAddition.body_jacobian_add_affine_unchecked` |
| C | `p521_bring_to_common_denominator`, `p521_finish_addition` | the first and the last steps of these sums | `PointAddition.body_bring_to_common_denominator`, `PointAddition.body_finish_addition` |
| C | `p521_jacobian_negate`, `p521_affine_negate` | `oppositeY`, with the same x | `PointCopies.body_jacobian_negate`, `PointCopies.body_affine_negate` |
| C | `p521_jacobian_is_infinity` | whether z is zero modulo p | `PointQuestions.body_jacobian_is_infinity` |
| C | `p521_jacobian_equals_affine` | `isAffinePoint` | `PointQuestions.body_jacobian_equals_affine` |
| C | `p521_jacobian_equals` | `isSamePoint` | `PointAddition.body_jacobian_equals` |
| C | `p521_curve_right_side`, `p521_affine_is_on_curve` | `x^3 - 3x + b`, and `isOnCurve` | `PointQuestions.body_curve_right_side`, `PointQuestions.body_affine_is_on_curve` |
| C | `p521_affine_from_x_and_parity` | `yOfParity`, and 0 when it finds none | `PointQuestions.body_affine_from_x_and_parity` |
| C | `p521_affine_generator`, `p521_jacobian_infinity` | `generatorX` and `generatorY`, and (1, 1, 0) | `PointCopies.body_affine_generator`, `PointCopies.body_jacobian_infinity` |
| C | `p521_affine_to_jacobian`, `p521_affine_copy`, `p521_jacobian_copy` | the same point | `PointCopies.body_affine_to_jacobian`, `PointCopies.body_affine_copy`, `PointCopies.body_jacobian_copy` |

**That is every function of `src/point.rs`, and every function of `src/point.h`.** The Rust never panics, for any point of the curve in the form that the code keeps. The C holds for one operand given twice, and for a result written over an operand: `p521_jacobian_add_checked` even copies a point onto itself, when it adds infinity to it. The constants 1, b and G are read from the memory, and `PointConstants.curve_constants_hold_what_the_specification_says` says that the source writes them there (`PointConstants.curve_constants_are_variables_of_the_program`). The two short additions are the fast ones: their theorems say exactly when they can be trusted, and that they answer infinity otherwise.

That n is prime is proved by the certificates of Lucas, which the kernel checks. The kernel also computes `n G`, and that no point has y = 0. So the curve has n points, neither more nor less: every point but infinity has the order n.

## The bytes of a point and of a signature

[specification/P521Schnorr/Encoding.lean](specification/P521Schnorr/Encoding.lean) says which bytes the draft writes, and what a reader answers to any bytes: the point or the signature that they encode, or the first reason to refuse them. Every byte string has one answer and only one (`PointReading`, `P521Schnorr.pointReading_isUnique`; `SignatureReading`, `P521Schnorr.signatureReading_isUnique`). So a theorem that gives the answer of the code says all: what it accepts, what it refuses, and why.

| Language | Function | What it gives | Theorem |
| --- | --- | --- | --- |
| Rust | `encode_point` | C(P) | `P521Schnorr.Rust.encodePoint_spec` |
| Rust | `decode_coordinate`, `decode_point` | x and the parity of y, then the point, or the reason to refuse 66 bytes | `P521Schnorr.Rust.decodeCoordinate_spec`, `P521Schnorr.Rust.decodePoint_spec` |
| Rust | `PublicKey::from_bytes` | the key, or the reason to refuse bytes of any length | `P521Schnorr.Rust.publicKeyFromBytes_spec` |
| Rust | `Scalar::from_bytes` | the number of 66 bytes, refused exactly when it is n or more | `P521Schnorr.Rust.scalarFromBytes_spec` |
| Rust | `SignatureParts::split` | the bytes of C(R) and of S(s) in a signature | `P521Schnorr.Rust.split_spec` |
| Rust | `SignatureParts::join` | the signature made of both, when the first byte of S(s) is below 128: it is 0 or 1 | `P521Schnorr.Rust.join_spec` |
| Rust | `read_wire` | both parts, or the reason to refuse bytes of any length | `P521Schnorr.Rust.readWire_spec` |
| Rust | `decode_parts` | R and s, or the reason to refuse them, when no reserved bit is set in C(R): `split` leaves none | `P521Schnorr.Rust.decodeParts_spec` |
| Rust | `readSignature`: `read_wire`, then `decode_parts`, as `PublicKey::verify` calls them | R and s, or the reason to refuse bytes of any length | `P521Schnorr.Rust.readSignature_spec` |
| C | `p521_encode_point` | `pointEncoding` | `Encoding.body_encode_point` |
| C | `p521_decode_coordinate`, `p521_decode_point` | `pointAnswer`: the point, or the first reason to refuse 66 bytes | `Encoding.body_decode_coordinate`, `Encoding.body_decode_point` |
| C | `p521_split_signature` | `noncePointBytes` and `responseBytes` | `Encoding.body_split_signature` |
| C | `p521_join_signature` | `joinedBytes`, when no reserved bit is set in C(R) and the first byte of S(s) is 0 or 1 | `Encoding.body_join_signature` |
| C | `p521_copy_bytes` | the same bytes, in another place | `Encoding.body_copy_bytes` |
| C | `p521_scalar_from_bytes` | the limbs of the number of 66 bytes, refused exactly when it is n or more; nothing is reduced | `ScalarReading.body_scalar_from_bytes` |
| C | `p521_is_below_order`, `p521_subtract_limbs` | whether limbs are below n; the difference of two numbers in limbs and its borrow | `ScalarReading.body_is_below_order`, `ScalarReading.body_subtract_limbs` |
| C | `p521_schnorr_public_key_parse` | the key, or the first reason to refuse bytes of any length; a refused key is zeroed | `PublicKey.body_public_key_parse` |
| C | `p521_schnorr_public_key_serialize`, `p521_public_key_set` | the 66 bytes C(P) of a key; a key written from its point | `PublicKey.body_public_key_serialize`, `PublicKey.body_public_key_set` |
| C | `p521_public_key_status`, `p521_public_key_zero`, `p521_start_detail`, `p521_zero_bytes` | the status of a refusal, a zeroed key, the detail of an error at the place given or at the library's own, bytes zeroed | `PublicKey.body_public_key_status`, `PublicKey.body_public_key_zero`, `PublicKey.body_start_detail`, `PublicKey.body_zero_bytes` |

**That is every function of `src/encoding.h`.**

## The numbers modulo n, in C

The secret key, the nonce and the response of a signature are numbers modulo n, the order of the base point. In C, **every function of `src/scalar.h` is proved**. A scalar in memory is the nine limbs of 58 bits of a number below n, and the result of each function is the number that its name says, below n again: nothing is left to reduce, and no carry is lost. The reduction folds a number of 1,044 bits three times at bit 521, then takes n away at most once; the theorem covers every such number: the product of two scalars, the 66 bytes drawn for a nonce, the 32 bytes of a challenge.

| Function of the C | What it gives | Theorem |
| --- | --- | --- |
| `p521_scalar_add`, `p521_scalar_mul` | the sum and the product modulo n, wherever the result is | `ScalarArithmetic.body_scalar_add`, `ScalarProduct.body_scalar_mul` |
| `p521_scalar_negate` | the opposite modulo n, zero for zero, in place or not | `ScalarArithmetic.body_scalar_negate` |
| `p521_scalar_from_bytes_reduced` | the number of at most 130 bytes, modulo n | `ScalarProduct.body_scalar_from_bytes_reduced` |
| `p521_scalar_to_bytes`, `p521_scalar_copy` | the 66 bytes of a scalar; the same scalar | `ScalarArithmetic.body_scalar_to_bytes`, `ScalarArithmetic.body_scalar_copy` |
| `p521_scalar_zero_mask`, `p521_scalar_is_zero`, `p521_scalar_odd_mask` | whether it is zero, whether it is odd | `ScalarArithmetic.body_scalar_zero_mask`, `ScalarArithmetic.body_scalar_is_zero`, `ScalarArithmetic.body_scalar_odd_mask` |
| `p521_scalar_select` | one scalar or the other, by a mask | `ScalarArithmetic.body_scalar_select` |
| `p521_scalar_reduce_wide`, `p521_subtract_order_once` | a number of 1,044 bits modulo n; a number below 2 n modulo n | `ScalarProduct.body_scalar_reduce_wide`, `ScalarArithmetic.body_subtract_order_once` |
| `p521_carry_wide_columns` | the limbs of the number that eighteen columns of 127 bits stand for | `WideColumns.body_carry_wide_columns` |
| `p521_bits_from_521`, `p521_fold_at_bit_521` | the bits from 521 up; these bits times 2^521 - n, added to the others | `ScalarFold.body_bits_from_521`, `ScalarFold.body_fold_at_bit_521` |

`ScalarConstants.scalar_constants_hold_what_the_specification_says` says that the source writes zero and the limbs of 2^521 - n where these functions read them (`ScalarConstants.scalar_constants_are_variables_of_the_program`). The making of a signature calls these functions; that it calls them as the draft asks is not proved.

## The C and the specification in Lean

Lean and Rocq do not read each other's proofs. So the formulas of the points and the bytes of the encodings are written once more in plain words, in [specification/P521Schnorr/Export.lean](specification/P521Schnorr/Export.lean), and the multiplication, SHAKE256 and the verdict in [ExportProduct.lean](specification/P521Schnorr/ExportProduct.lean), [ExportHash.lean](specification/P521Schnorr/ExportHash.lean) and [ExportVerification.lean](specification/P521Schnorr/ExportVerification.lean). They are proved on both sides: Lean proves that they are those of the specification, and Rocq, which reads these files as Lean exports them, proves that they are those that the C is proved against.

| Of these files | What it is | In Lean | In Rocq |
| --- | --- | --- | --- |
| `doubled` | P + P, for every point | `P521Schnorr.Exported.doubled_standsFor` | `SamePoints.same_double` |
| `checkedSum` | P + Q, for any two points | `P521Schnorr.Exported.checkedSum_standsFor` | `SamePoints.same_checked_sum` |
| `uncheckedSum`, `uncheckedSumWithAffine` | P + Q when both are finite and have a different x; infinity in every other case | `P521Schnorr.Exported.uncheckedSum_standsFor`, `P521Schnorr.Exported.uncheckedSumWithAffine_standsFor` | `SamePoints.same_unchecked_sum`, `SamePoints.same_unchecked_sum_with_affine` |
| `oppositeY` | the y of the opposite point | `P521Schnorr.Exported.oppositeY_standsFor` | `SamePoints.same_opposite` |
| `isAffinePoint`, `isSamePoint` | whether two points are the same; not infinity, for the second one | `P521Schnorr.Exported.isAffinePoint_iff`, `P521Schnorr.Exported.isSamePoint_iff` | `SamePoints.same_affine_point`, `SamePoints.same_point_equality` |
| `isOnCurve` | whether two numbers are, modulo p, a point of the curve | `P521Schnorr.Exported.isOnCurve_iff` | `SameEncodings.same_curve` |
| `generatorX`, `generatorY` | the base point G | `P521Schnorr.Exported.generatorX_eq`, `P521Schnorr.Exported.generatorY_eq` | `SameEncodings.same_generator_x`, `SameEncodings.same_generator_y` |
| `yOfParity` | the y of this parity for this x, and nothing exactly when there is none | `P521Schnorr.Exported.yOfParity_spec` | `SameEncodings.same_y_of_parity` |
| `pointEncoding` | C(P) | `P521Schnorr.Exported.pointEncoding_eq` | `SameEncodings.same_point_encoding` |
| `pointAnswer` | the reading that 66 bytes deserve | `P521Schnorr.Exported.pointAnswer_isReading` | `SameEncodings.same_decoded_point` |
| `noncePointBytes`, `responseBytes` | the bytes of C(R) and of S(s) in a signature | `P521Schnorr.Exported.noncePointBytes_eq`, `P521Schnorr.Exported.responseBytes_eq` | `SameEncodings.same_nonce_point_bytes`, `SameEncodings.same_response_bytes` |
| `joinedBytes` | the signature made of both | `P521Schnorr.Exported.joinedBytes_eq` | `SameEncodings.same_joined_bytes` |
| `digitsOf` | the signed digits of a number below 2^256 | `P521Schnorr.Exported.digitsOf_areDigits` | `SameProduct.same_digits` |
| `areTables` | a test of the three tables: when it says yes, each point is the odd multiple of G, of `2^256 G` or of `2^512 G` that it must be | `P521Schnorr.Exported.areTables_areMultiples` | `SameTables.tables_of_the_source_pass`: it says yes for the points of the source |
| `generatorMinusPoint` | s G - e P, for any tables that pass this test, every point P, every s of 521 bits and every e of 256 bits | `P521Schnorr.Exported.generatorMinusPoint_standsFor` | `SameProduct.same_generator_minus_point` |
| `isPoint` | whether this result is the point R, that is whether `s G = R + e P` | `P521Schnorr.Exported.generatorMinusPoint_isPoint_iff` | `SameProduct.same_is_point` |
| `shake` | SHAKE256, for every message and every length | `P521Schnorr.Exported.shake_eq` | `SameHash.same_shake256` |
| `hashOfDraft`, `challengeOf` | `D(L, tag, x1, ..., xN)` and the challenge of a signature | `P521Schnorr.Exported.hashOfDraft_eq`, `P521Schnorr.Exported.challengeOf_eq` | `SameHash.same_draft_hash`, `SameHash.same_challenge` |
| `accepts` | yes exactly when the draft accepts, for any bytes given as a key, a message and a signature | `P521Schnorr.Exported.accepts_iff` | `SameVerdict.verdict_with_the_tables_of_the_source`: with the 520 points of the source, it is `accepted_by_c` of [c/proofs/VerifyFormulas.v](c/proofs/VerifyFormulas.v), for any bytes |

The exported text is [c/import/specification.txt](c/import/specification.txt). The checker exports it from Lean again and refuses any difference. Nothing here says again in Rocq that n is prime, that the curve has n points or that the addition is a group: the theorems of Lean say it of the same formulas.

## The verification of a signature

[specification/P521Schnorr/Verification.lean](specification/P521Schnorr/Verification.lean) says in a few lines what the draft accepts: the key encodes a point P, the signature encodes a point R and a number s below n, and `s G = R + e P`, where e is the challenge.

| Language | Function | What it gives | Theorem |
| --- | --- | --- | --- |
| Rust | `verifyBytes`: `PublicKey::from_bytes`, then `PublicKey::verify` | yes exactly when the draft accepts these bytes as the signature of this message by this key, for any bytes of any length | `P521Schnorr.Rust.verifyBytes_spec` |
| Rust | `PublicKey::verify`, `verify_parts` | the same for a key already read, and the first reason of each refusal | `P521Schnorr.Rust.verify_spec`, `P521Schnorr.Rust.verifyParts_spec` |
| Rust | `generator_minus_point` | s G - e P, for every point P, every s of 521 bits and every e of 256 bits | `P521Schnorr.Rust.generatorMinusPoint_spec` |
| Rust | `VERIFICATION_TABLE` | the 520 odd multiples of G, `2^256 G` and `2^512 G`, as they are in the file of the crate | `P521Schnorr.Rust.verificationTable_spec` |
| Rust | `PublicNumber::from_bytes`, `PublicNumber::bits`, `PublicNumber::slice` | a number of at most 72 bytes, some of its bits, some of its words | `P521Schnorr.Rust.publicNumberFromBytes_spec`, `P521Schnorr.Rust.bits_spec`, `P521Schnorr.Rust.slice_spec` |
| Rust | `PublicNumber::wnaf_digits` | signed digits that stand for the number, each one zero, or odd and below half of the window | `P521Schnorr.Rust.wnafDigits_spec` |
| C | `p521_public_number_from_bytes`, `p521_public_number_word` | a number of at most 72 bytes in nine words; a word at any place, zero past the ninth | `PublicNumbers.body_public_number_from_bytes`, `PublicNumbers.body_public_number_word` |
| C | `p521_public_number_bits`, `p521_public_number_slice` | 1 to 32 bits from any place; whole words from a place | `PublicNumbers.body_public_number_bits`, `PublicNumbers.body_public_number_slice` |
| C | `p521_wnaf_digits` | exactly the digits of `signed_digits` ([c/proofs/SignedDigits.v](c/proofs/SignedDigits.v)), written place by place as Algorithm 3.35 of Hankerson, Menezes and Vanstone finds them, and a place above which every digit is zero | `WnafDigits.body_wnaf_digits` |
| C | `p521_generator_minus_point` | `generatorMinusPoint`, which is s G - e P ([the C and the specification in Lean](#the-c-and-the-specification-in-lean)) | `MultiplicationRun.body_generator_minus_point` |
| C | `p521_odd_multiples` | P, 3P, ..., 15P | `OddMultiples.body_odd_multiples` |
| C | `p521_plan_init`, `p521_plan_chunk` | the odd multiples of -P, the digits of e and those of the three chunks of s | `MultiplicationPlan.body_plan_init`, `MultiplicationPlan.body_plan_chunk` |
| C | `p521_plan_run`, `p521_plan_add_chunk_term`, `p521_running_add_multiple` | the sum of every digit times its point, from the highest place to the lowest, with the additions asked for | `MultiplicationRun.body_plan_run`, `MultiplicationRun.body_plan_add_chunk_term`, `MultiplicationRun.body_running_add_multiple` |
| C | `p521_running_double`, `p521_running_add`, `p521_running_add_affine` | one doubling and one addition of this sum; the first term is copied | `RunningSums.body_running_double`, `RunningSums.body_running_add`, `RunningSums.body_running_add_affine` |
| C | `p521_odd_multiple_index`, `p521_chunk_table` | the place of a digit in its table; the table of a chunk | `RunningSums.body_odd_multiple_index`, `RunningSums.body_chunk_table` |
| C | `p521_decode_parts` | R and s read from the two parts of a signature, or the first reason to refuse them | `Verify.body_decode_parts` |
| C | `p521_read_wire` | C(R) and S(s), or the reason to refuse bytes of any length: a length other than 131, or a reserved bit set | `Verify.body_read_wire` |
| C | `p521_decode_signature` | `p521_read_wire`, then `p521_decode_parts`: R and s, or the first reason to refuse bytes of any length | `Verify.body_decode_signature` |
| C | `p521_public_key_point` | the point of a key read, and whether it is on the curve | `Verify.body_public_key_point` |
| C | `p521_equation_holds` | whether `s G - e P` is the point R | `Verify.body_equation_holds` |
| C | `p521_verify_parts` | the first reason to refuse R and s, or else whether `s G = R + e P`, e being the challenge of the draft | `Verify.body_verify_parts` |
| C | `p521_verify_wire`, `p521_schnorr_verify` | `verify_status` of [c/proofs/VerifyFormulas.v](c/proofs/VerifyFormulas.v): for a key read and any bytes given as a message and a signature, the status of the verification. The detail of an error goes to the place given, or to the function's own; the theorem does not say what it holds | `Verify.body_verify_wire`, `Verify.body_schnorr_verify` |
| C | the verdict | for a key that `p521_schnorr_public_key_parse` read from its bytes, `verify_status` is `P521_SCHNORR_OK` exactly when `accepted_by_c` accepts these bytes, the message and the signature | `Verify.verify_status_is_accepted_by_c` |

**That is every function of `src/verify_multiply.h` and of `src/verify.h`.** `p521_challenge` is in [SHAKE256 and the hashes of the draft](#shake256-and-the-hashes-of-the-draft), and `p521_public_key_set` with the public key, above.

The theorem of the C closes in four steps. `p521_schnorr_verify` returns `verify_status` for the tables in memory (`Verify.body_schnorr_verify`), and these are the 520 points of the source (`TableMemory.tables_hold_the_points_of_the_source`), which pass the test of `Export` (`SameTables.tables_of_the_source_pass`). `verify_status` is `P521_SCHNORR_OK` exactly when `accepted_by_c` says yes (`Verify.verify_status_is_accepted_by_c`). With these points, `accepted_by_c` is `accepts` of the exported text, for any bytes (`SameVerdict.verdict_with_the_tables_of_the_source`), and `accepts` says yes exactly when the draft accepts (`P521Schnorr.Exported.accepts_iff`). The last step is the only one that a reader joins: the first theorem is of Rocq, the second one of Lean, about the same function ([ASSUMPTIONS.md](ASSUMPTIONS.md), point 3).

Both libraries multiply with the short additions first, and start again with the complete ones when they end on infinity. The theorems of the multiplication cover both: a sum of the first kind is right, or it is infinity and stays so. The multiples P, 3P, ..., 15P are made with the short additions and are never checked by the code: they are right because every point has the order n.

The 520 points of the C are read from what `clightgen` makes of `src/precomputed_tables.h`. `TableMemory.tables_are_variables_of_the_program` says that the three tables are variables of the library, only read, and `TableMemory.tables_hold_the_points_of_the_source` that the memory holds their points when the program starts. Rocq computes that these points pass the test of `Export`, first a quick form of it (`TableConstants.written_tables_pass`), and that their limbs are in the form that the additions ask for (`TableConstants.written_tables_hold`). One bit changed in one point breaks the proof: a test of the checker does it.

## What you must believe

A proof rests on what it does not check: the translators, the compilers, a statement written twice, that the loops of the C end, and a few axioms. [ASSUMPTIONS.md](ASSUMPTIONS.md) says all of it, point by point.

## Check them yourself

One command replays every proof from nothing, in Docker. Clone the code beside the proofs, then run it:

```sh
git clone https://github.com/bitcoin-2050/p521-schnorr-proofs
git clone https://github.com/bitcoin-2050/p521-schnorr-rs
git clone https://github.com/bitcoin-2050/p521-schnorr
cd p521-schnorr-proofs && ./reproduce.sh
```

It starts with the Rust: its 119 theorems take about eight minutes on two cores of a 64-bit ARM processor. It prints a line for each check, then the name of each theorem.

Then comes the C: `./reproduce.sh c --quick` replays its 169 theorems, in about an hour and a half on one processor.

Without `--quick`, it puts mistakes in the C as well, one at a time, and the proofs must see each of them.

The first time, the command also builds the tools, in about half an hour on four cores: they take 11 GB of disk, and the proofs 8 GB of memory. Every tool is at a fixed version, and once they are built, nothing more is downloaded.

- `./reproduce.sh rust` replays the proofs of the Rust alone, and `./reproduce.sh c` those of the C.
- The proofs keep the SHA-256 of each source file they read. The command takes the last commit of the code that has these files, and says which one.
- The proofs of the C use CompCert, by INRIA, free for research, teaching and personal use, not for a commercial one. The command says so before it downloads it.

### Without Docker

This command replays everything too and ends with the list of the theorems and their axioms. It refuses a source that changed, a proof left open and any other axiom. It also refuses a theorem that no longer says what [statements/](statements) records, and a file that Git does not follow. In a clone:

```sh
tools/check_proofs.py --crate ../p521-schnorr-rs --library ../p521-schnorr --aeneas <folder of Aeneas>
```

`--aeneas` translates the Rust again and compares. `--crate` alone checks the Rust, `--library` alone the C.

It needs these versions:

| For | Tool | Version |
| --- | --- | --- |
| Rust | Lean | 4.36.0 |
| Rust | Mathlib | 4.36.0 |
| Rust | Aeneas and its Charon | commit `6aaefc2b` |
| C | Rocq | 9.2.1 |
| C | CompCert (`clightgen`), opam package `coq-compcert` | 3.18 |
| C | VST, opam package `coq-vst` | 2.17 |
| C | `rocq-lean-import`, which reads the export of Lean | 0.0.2 |

CompCert is free for research, teaching and personal use, not for a commercial one: read its license. No file of CompCert is here, and none that `clightgen` wrote.

Lake downloads the Lean packages into `.lake/packages`, and `lake exe cache get` spares you compiling Mathlib. The commands of this page suppose that the two libraries are cloned beside this repository; give their folders if they are elsewhere.

The checker has its own tests. Some of them change one instruction of the code, a shift, a loop or a limb, and see that the proof fails, or leave it alone and see that it passes:

```sh
P521_LIBRARY=../p521-schnorr python3 -m unittest discover tests
```

## The files

| | |
| --- | --- |
| `specification/` | What the code must compute, and which bytes it must read and write, in Lean, without any library |
| `rust/` | The translation of the crate, and its proofs in Lean |
| `c/` | The proofs of the C in Rocq, the files that choose what `clightgen` reads, and in `c/import/` the text exported from Lean with the proof that the C speaks of the same functions |
| `theorems.json` | The theorems, and the axioms they may use |
| `statements/` | What each theorem says, printed by Lean and Rocq, and the SHA-256 of the files that define its words |

## License

Copyright 2026 Mounir R'Quiba. MIT: keep the LICENSE file if you reuse this work.

To report a bug or send a change, read [CONTRIBUTING.md](CONTRIBUTING.md) first. Part of [Bitcoin 2050](https://bitcoin2050.org).
