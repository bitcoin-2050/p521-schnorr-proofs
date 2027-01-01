# 2. Numbers modulo n

The curve has n points, and n is prime. The secret key, the nonce and the response of a signature are numbers modulo n. A verification reads one of them, the response s, and must refuse it when it is n or more: otherwise two different numbers could stand for one response, and make two signatures out of one.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| A number read from 66 bytes, refused if it is n or more | `Scalar::from_bytes`<br>[scalarFromBytes_spec](../rust/P521SchnorrRust/ScalarReading.lean#L211) | `p521_scalar_from_bytes`<br>[body_scalar_from_bytes](../c/proofs/ScalarReading.v#L373) |
| Is it below n? | | `p521_is_below_order`<br>[body_is_below_order](../c/proofs/ScalarReading.v#L299) |
| The difference of two numbers in limbs, and its borrow | | `p521_subtract_limbs`<br>[body_subtract_limbs](../c/proofs/ScalarReading.v#L253) |

| What is proved | In Lean |
| --- | --- |
| n is prime | `groupOrder`<br>[groupOrder_isPrime](../rust/P521SchnorrRust/OrderPrime.lean#L23) |

Signing uses these functions. Each is proved. That signing calls them as the draft asks is not.

<details>
<summary>The rest of the arithmetic in C: 17 theorems</summary>

| What it computes | C |
| --- | --- |
| The sum modulo n | `p521_scalar_add`<br>[body_scalar_add](../c/proofs/ScalarArithmetic.v#L337) |
| The product modulo n | `p521_scalar_mul`<br>[body_scalar_mul](../c/proofs/ScalarProduct.v#L147) |
| The opposite modulo n, and zero for zero | `p521_scalar_negate`<br>[body_scalar_negate](../c/proofs/ScalarArithmetic.v#L388) |
| The number of at most 130 bytes, modulo n | `p521_scalar_from_bytes_reduced`<br>[body_scalar_from_bytes_reduced](../c/proofs/ScalarProduct.v#L93) |
| Its 66 bytes | `p521_scalar_to_bytes`<br>[body_scalar_to_bytes](../c/proofs/ScalarArithmetic.v#L82) |
| The same number, copied | `p521_scalar_copy`<br>[body_scalar_copy](../c/proofs/ScalarArithmetic.v#L64) |
| Is it zero? As a mask | `p521_scalar_zero_mask`<br>[body_scalar_zero_mask](../c/proofs/ScalarArithmetic.v#L147) |
| Is it zero? As a yes or a no | `p521_scalar_is_zero`<br>[body_scalar_is_zero](../c/proofs/ScalarArithmetic.v#L167) |
| Is it odd? As a mask | `p521_scalar_odd_mask`<br>[body_scalar_odd_mask](../c/proofs/ScalarArithmetic.v#L179) |
| One number or the other, by a mask | `p521_scalar_select`<br>[body_scalar_select](../c/proofs/ScalarArithmetic.v#L194) |
| A number of 1,044 bits, modulo n | `p521_scalar_reduce_wide`<br>[body_scalar_reduce_wide](../c/proofs/ScalarProduct.v#L56) |
| A number below 2n, modulo n | `p521_subtract_order_once`<br>[body_subtract_order_once](../c/proofs/ScalarArithmetic.v#L222) |
| The limbs of a product, from its eighteen columns | `p521_carry_wide_columns`<br>[body_carry_wide_columns](../c/proofs/WideColumns.v#L138) |
| The bits from 521 up | `p521_bits_from_521`<br>[body_bits_from_521](../c/proofs/ScalarFold.v#L72) |
| These bits times 2^521 - n, added to the others | `p521_fold_at_bit_521`<br>[body_fold_at_bit_521](../c/proofs/ScalarFold.v#L220) |
| The constants written in the source are zero and the limbs of 2^521 - n | [scalar_constants_hold_what_the_specification_says](../c/proofs/ScalarConstants.v#L68) |
| These constants are variables of the library, declared read-only | [scalar_constants_are_variables_of_the_program](../c/proofs/ScalarConstants.v#L15) |

</details>

## Exactly what they say

- **The form.** A number modulo n is nine limbs of 58 bits, below n. The result of each function is below n again: nothing is left to reduce, and no carry is lost.
- **Reading.** 66 bytes are refused exactly when their number is n or more. Nothing is reduced.
- **The reduction** folds a number of 1,044 bits three times at bit 521, then takes n away at most once. The theorem covers every such number: the product of two scalars, the 66 bytes drawn for a nonce, the 32 bytes of a challenge.
- **In place.** The sum, the product, the opposite and the copy are right wherever the result is, over an operand too.
- **In C**, the functions read and write only the memory they were given, and do nothing undefined. They are all the functions of `src/scalar.h`.
- **n is prime** by the certificates of Lucas, which the kernel of Lean checks.

---

[← Numbers modulo p](1-numbers-modulo-p.md) · [All the blocks](../README.md#what-is-proved) · [Points of the curve →](3-points.md)
