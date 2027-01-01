# 1. Numbers modulo p

A point of the curve is two numbers, and each is a remainder modulo p = 2^521 - 1. Everything else is made of their additions, products and inverses. A carry lost once in a billion cases is an error that tests can miss: a good signature refused, or a bad one accepted. Here the result is right for every number.

The code keeps such a number in nine limbs: nine machine words, each worth 58 bits.

```text
number  =  limb 0  +  limb 1 × 2^58  +  limb 2 × 2^116  +  …  +  limb 8 × 2^464
```

The limbs have some room: the limbs 0 to 7 stay below 2^59, the last one below 2^58. So one number can be written in several ways, until the code asks for its only form below p.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes, modulo p | Rust | C |
| --- | --- | --- |
| The sum | `FieldElement::add`<br>[add_spec](../rust/P521SchnorrRust/FieldAdd.lean#L142) | `p521_field_add`<br>[body_field_add](../c/proofs/FieldAdd.v#L173) |
| The difference | `FieldElement::sub`<br>[sub_spec](../rust/P521SchnorrRust/FieldSmall.lean#L202) | `p521_field_sub`<br>[body_field_sub](../c/proofs/FieldLinear.v#L113) |
| The opposite | `FieldElement::negate`<br>[negate_spec](../rust/P521SchnorrRust/FieldSmall.lean#L253) | `p521_field_negate`<br>[body_field_negate](../c/proofs/FieldLinear.v#L179) |
| Twice the number | `FieldElement::double`<br>[double_spec](../rust/P521SchnorrRust/FieldSmall.lean#L58) | `p521_field_double`<br>[body_field_double](../c/proofs/FieldLinear.v#L194) |
| The number times a small one, of at most 16 | `FieldElement::mul_small`<br>[mulSmall_spec](../rust/P521SchnorrRust/FieldSmall.lean#L108) | `p521_field_mul_small`<br>[body_field_mul_small](../c/proofs/FieldLinear.v#L225) |
| The product | `FieldElement::mul`<br>[mul_spec](../rust/P521SchnorrRust/FieldMul.lean#L260) | `p521_field_mul`<br>[body_field_mul](../c/proofs/FieldMul.v#L61) |
| The square | `FieldElement::square`<br>[square_spec](../rust/P521SchnorrRust/FieldSquare.lean#L212) | `p521_field_square`<br>[body_field_square](../c/proofs/FieldSquare.v#L150)<br>`p521_field_square_inlined`<br>[body_field_square_inlined](../c/proofs/FieldSquare.v#L46) |
| The square of the square, and so on | `FieldElement::square_repeatedly`<br>[squareRepeatedly_spec](../rust/P521SchnorrRust/FieldPower.lean#L25) | `p521_field_square_repeatedly`<br>[body_field_square_repeatedly](../c/proofs/FieldSquare.v#L167) |
| The inverse, and zero for zero | `FieldElement::invert`<br>[invert_spec](../rust/P521SchnorrRust/FieldPower.lean#L97) | `p521_field_invert`<br>[body_field_invert](../c/proofs/FieldInversion.v#L142) |
| A square root, or nothing when there is none | `FieldElement::sqrt`<br>[sqrt_spec](../rust/P521SchnorrRust/Answers.lean#L219) | `p521_field_sqrt`<br>[body_field_sqrt](../c/proofs/FieldRoot.v#L37) |
| The only form below p | `FieldElement::canonical_limbs`<br>[canonicalLimbs_spec](../rust/P521SchnorrRust/Canonical.lean#L327) | `p521_field_canonical_limbs`<br>[body_canonical_limbs](../c/proofs/CanonicalForm.v#L601) |
| Is it zero? | `FieldElement::is_zero`<br>[isZero_spec](../rust/P521SchnorrRust/Answers.lean#L125) | `p521_field_is_zero`<br>[body_field_is_zero](../c/proofs/FieldQuestions.v#L85) |
| Is it odd? | `FieldElement::is_odd`<br>[isOdd_spec](../rust/P521SchnorrRust/Answers.lean#L141) | `p521_field_is_odd`<br>[body_field_is_odd](../c/proofs/FieldQuestions.v#L133) |
| Are two numbers the same? | `FieldElement::equals`<br>[equals_spec](../rust/P521SchnorrRust/Answers.lean#L164) | `p521_field_equals`<br>[body_field_equals](../c/proofs/FieldQuestions.v#L156) |
| One number or the other | `FieldElement::select`<br>[select_spec](../rust/P521SchnorrRust/Answers.lean#L192) | `p521_field_select`<br>[body_field_select](../c/proofs/FieldChoices.v#L29) |
| The number or its opposite | `FieldElement::negate_if`<br>[negateIf_spec](../rust/P521SchnorrRust/Answers.lean#L202) | `p521_field_negate_if`<br>[body_field_negate_if](../c/proofs/FieldChoices.v#L90) |
| A number read from 66 bytes, refused if it is p or more | `FieldElement::from_bytes`<br>[fromBytes_spec](../rust/P521SchnorrRust/Bytes.lean#L495) | `p521_field_from_bytes`<br>[body_field_from_bytes](../c/proofs/FieldBytes.v#L633) |
| Its 66 bytes | `FieldElement::to_bytes`<br>[toBytes_spec](../rust/P521SchnorrRust/Bytes.lean#L179) | `p521_field_to_bytes`<br>[body_field_to_bytes](../c/proofs/FieldBytes.v#L913) |
| Zero and one | `FieldElement::ZERO`<br>[limbsOf_zero](../rust/P521SchnorrRust/FieldSmall.lean#L247)<br>`FieldElement::ONE`<br>[one_spec](../rust/P521SchnorrRust/Making.lean#L56) | |
| A number of 32 bits | `FieldElement::from_small`<br>[fromSmall_spec](../rust/P521SchnorrRust/Making.lean#L26) | |
| Nine limbs taken as they are, refused if one is too large | `FieldElement::from_tight_limbs`<br>[fromTightLimbs_spec](../rust/P521SchnorrRust/Making.lean#L133) | |
| The nine limbs as they are | `FieldElement::limbs`<br>[limbs_spec](../rust/P521SchnorrRust/Making.lean#L155) | |

One fact of mathematics is under the inverse and the square root:

| What is proved | In Lean |
| --- | --- |
| p is prime | `fieldPrime`<br>[fieldPrime_isPrime](../rust/P521SchnorrRust/Prime.lean#L27) |

<details>
<summary>The 22 small steps in C that these functions call, each with its theorem</summary>

| What it computes | C |
| --- | --- |
| **Numbers of 128 bits, made of two words:** set to a word | `p521_uint128_set`<br>[body_uint128_set](../c/proofs/Int128.v#L17) |
| plus a word | `p521_uint128_add_word`<br>[body_uint128_add_word](../c/proofs/Int128.v#L59) |
| plus another number of 128 bits | `p521_uint128_add`<br>[body_uint128_add](../c/proofs/Int128.v#L317) |
| plus the product of two words | `p521_uint128_add_product`<br>[body_uint128_add_product](../c/proofs/Int128.v#L203) |
| moved right by some bits | `p521_uint128_shift_right`<br>[body_uint128_shift_right](../c/proofs/Int128.v#L284) |
| its low word | `p521_uint128_low_word`<br>[body_uint128_low_word](../c/proofs/Int128.v#L24) |
| **Limbs:** one limb taken from a sum, and the carry left | `p521_take_limb`<br>[body_take_limb](../c/proofs/Columns.v#L17) |
| nine sums written as a number, carries passed on | `p521_field_store_sums`<br>[body_store_sums](../c/proofs/FieldAdd.v#L84) |
| the carries passed from limb to limb | `p521_field_ripple_carry`<br>[body_ripple_carry](../c/proofs/CanonicalForm.v#L433) |
| p itself turned into zero | `p521_field_turn_prime_into_zero`<br>[body_turn_prime_into_zero](../c/proofs/CanonicalForm.v#L522) |
| limbs read from bytes | `p521_limbs_from_bytes`<br>[body_limbs_from_bytes](../c/proofs/FieldBytes.v#L335) |
| bytes written from limbs | `p521_bytes_from_limbs`<br>[body_bytes_from_limbs](../c/proofs/FieldBytes.v#L827) |
| whether 66 bytes are below p | `p521_is_below_prime`<br>[body_is_below_prime](../c/proofs/FieldBytes.v#L531) |
| a step of the inverse: a run of ones twice as long in the exponent | `p521_double_run`<br>[body_double_run](../c/proofs/RunDoubling.v#L16) |
| **Copies:** words copied | `p521_copy_words`<br>[body_copy_words](../c/proofs/WordCopies.v#L10) |
| words set to zero | `p521_zero_words`<br>[body_zero_words](../c/proofs/FieldLinear.v#L15) |
| a number copied | `p521_field_copy`<br>[body_field_copy](../c/proofs/FieldLinear.v#L28) |
| **Choices without a branch:** a mask from a bit | `p521_mask_from_bit`<br>[body_mask_from_bit](../c/proofs/ConstantTime.v#L20) |
| a mask that says whether a word is zero | `p521_mask_if_zero`<br>[body_mask_if_zero](../c/proofs/ConstantTime.v#L68) |
| whether a mask says yes | `p521_mask_is_yes`<br>[body_mask_is_yes](../c/proofs/ConstantTime.v#L80) |
| one word or the other, by a mask | `p521_select_word`<br>[body_select_word](../c/proofs/ConstantTime.v#L83) |
| the same for a list of words | `p521_select_words`<br>[body_select_words](../c/proofs/ConstantTime.v#L123) |

</details>

## Exactly what they say

- **Every number.** The theorems hold for all numbers in the form above, which the code calls tight, and the results have this form again. They cover every function of `src/field.rs`, and every function of `src/field.h` that the library calls.
- **In Rust**, the functions never panic, overflow or read out of bounds.
- **In C**, they read and write only the memory they were given, and do nothing that C leaves undefined.
- **The inverse and the square root.** They need p to be prime. That is proved by the test of Lucas and Lehmer, which the kernel of Lean computes. The theorems in C say which power is computed: p - 2 for the inverse, (p + 1) / 4 for the root. The root also compares its square with the number, and answers 0 if they differ.
- **A result written over an operand.** The C does it often: of its 254 calls to these functions, 82 write over an operand, the additions of points and the numbers modulo n counted. The theorems hold for the five ways to place three numbers that are either the same or apart, and for the two ways to place a result and one operand ([Operands.v](../c/proofs/Operands.v)). The checker reads every call of the library and refuses one that no theorem covers. The repeated square, the inverse, the square root, the comparison and the choice between two scalars ask for a result apart, and the checker refuses any other call of them.
- **The words used** are those of ordinary arithmetic: read [Arithmetic.lean](../specification/P521Schnorr/Arithmetic.lean) first.

---

[All the blocks](../README.md#what-is-proved) · [Numbers modulo n →](2-numbers-modulo-n.md)
