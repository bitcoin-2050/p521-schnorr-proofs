# 6. The multiplication s G - e P

A signature is right when s G = R + e P: G is the base point of the curve, P the key, R and s the two parts of the signature, e the [challenge](5-shake256.md). So the code computes s G - e P, and looks whether it is R. This is where a verification spends most of its work, and where the code is the most elaborate.

```text
e, 256 bits  ──▶ signed digits ──▶ P, 3P, 5P, …, 15P                    computed each time
s, 521 bits  ──▶ three chunks ──▶ signed digits ──▶ multiples of
                                                    G, 2^256 G, 2^512 G  read in a table of 520 points
```

The multiples of G are in a table that the library carries. One wrong bit in one of its 520 points, and some good signatures would be refused while others pass. So the table is proved too, every point of it.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| **s G - e P** | `generator_minus_point`<br>[generatorMinusPoint_spec](../rust/P521SchnorrRust/Product.lean#L339) | `p521_generator_minus_point`<br>[body_generator_minus_point](../c/proofs/MultiplicationRun.v#L493) |
| **The table** | | |
| Its 520 points are the odd multiples of G, 2^256 G and 2^512 G (in C: they pass the test that says so) | `VERIFICATION_TABLE`<br>[verificationTable_spec](../rust/P521SchnorrRust/TablesReading.lean#L135) | [written_tables_pass](../c/proofs/TableConstants.v#L38) |
| Their limbs have the form that the additions ask for | | [written_tables_hold](../c/proofs/TableConstants.v#L80) |
| The memory holds these points when the program starts | | [tables_hold_the_points_of_the_source](../c/proofs/TableMemory.v#L180) |
| They are variables of the library, declared read-only | | [tables_are_variables_of_the_program](../c/proofs/TableMemory.v#L159) |
| **The digits** | | |
| A number of at most 72 bytes | `PublicNumber::from_bytes`<br>[publicNumberFromBytes_spec](../rust/P521SchnorrRust/PublicNumbers.lean#L140) | `p521_public_number_from_bytes`<br>[body_public_number_from_bytes](../c/proofs/PublicNumbers.v#L300) |
| Some of its bits | `PublicNumber::bits`<br>[bits_spec](../rust/P521SchnorrRust/PublicNumbers.lean#L266) | `p521_public_number_bits`<br>[body_public_number_bits](../c/proofs/PublicNumbers.v#L124) |
| Some of its words | `PublicNumber::slice`<br>[slice_spec](../rust/P521SchnorrRust/PublicNumbers.lean#L173) | `p521_public_number_slice`<br>[body_public_number_slice](../c/proofs/PublicNumbers.v#L198)<br>`p521_public_number_word`<br>[body_public_number_word](../c/proofs/PublicNumbers.v#L38) |
| Its signed digits: each one zero, or odd and small | `PublicNumber::wnaf_digits`<br>[wnafDigits_spec](../rust/P521SchnorrRust/SignedDigits.lean#L129) | `p521_wnaf_digits`<br>[body_wnaf_digits](../c/proofs/WnafDigits.v#L206) |
| **The steps, in C** | | |
| P, 3P, 5P, …, 15P | | `p521_odd_multiples`<br>[body_odd_multiples](../c/proofs/OddMultiples.v#L97) |
| The multiples of -P, the digits of e and those of s | | `p521_plan_init`<br>[body_plan_init](../c/proofs/MultiplicationPlan.v#L107)<br>`p521_plan_chunk`<br>[body_plan_chunk](../c/proofs/MultiplicationPlan.v#L27) |
| The sum of every digit times its point | | `p521_plan_run`<br>[body_plan_run](../c/proofs/MultiplicationRun.v#L353) |
| The term of one digit, added to the sum | | `p521_plan_add_chunk_term`<br>[body_plan_add_chunk_term](../c/proofs/MultiplicationRun.v#L185)<br>`p521_running_add_multiple`<br>[body_running_add_multiple](../c/proofs/MultiplicationRun.v#L66) |
| One doubling, one addition of the sum | | `p521_running_double`<br>[body_running_double](../c/proofs/RunningSums.v#L19)<br>`p521_running_add`<br>[body_running_add](../c/proofs/RunningSums.v#L48)<br>`p521_running_add_affine`<br>[body_running_add_affine](../c/proofs/RunningSums.v#L77) |
| The place of a digit in its table, and the table of a chunk | | `p521_odd_multiple_index`<br>[body_odd_multiple_index](../c/proofs/RunningSums.v#L109)<br>`p521_chunk_table`<br>[body_chunk_table](../c/proofs/RunningSums.v#L126) |

## Exactly what they say

- **Every case.** The theorems hold for every point P of the curve, every s of 521 bits and every e of 256 bits.
- **Fast, then safe.** Both libraries use the [fast additions](3-points.md) first. When the sum ends on infinity, they start again with the complete ones. The theorems cover both: a fast sum is right, or it is infinity and stays so.
- **The multiples of P** are made with the fast additions, and the code never checks them. They are right because every point has the order n.
- **The digits.** In Rust, they stand for the number, each one zero, or odd and below half of the window. In C, they are exactly those of [SignedDigits.v](../c/proofs/SignedDigits.v), written place by place as Algorithm 3.35 of Hankerson, Menezes and Vanstone finds them, with a place above which every digit is zero.
- **The bits and the words.** In C, bits are taken 1 to 32 at a time, from any place. A word past the ninth is zero.
- **The table of the C** is read from what `clightgen` makes of `src/precomputed_tables.h`. Rocq computes that its points pass a test, and [the last page](8-one-specification.md) proves what this test means. One bit changed in one point breaks the proof: a test of the checker does it.
- **In C**, the functions read and write only the memory they were given, and do nothing undefined. They include every function of `src/verify_multiply.h`.

---

[← SHAKE256 and the challenge](5-shake256.md) · [All the blocks](../README.md#what-is-proved) · [The whole verification →](7-whole-verification.md)
