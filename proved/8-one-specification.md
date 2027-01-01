# 8. One specification for the Rust and the C

The Rust is proved in Lean and the C in Rocq. These two programs do not read each other's proofs, so what the code must compute is written once for each. If the two texts differed by one detail, both proofs would still pass, and the Rust and the C could still disagree. The theorems of this page close this gap.

```text
the Rust ◀─proof─▶ the specification in Lean ◀─proved in Lean─▶ the same, in plain words
                                                                     │ exported to a file, read by Rocq
the C ◀──proof──▶ the formulas in Rocq ◀─────proved in Rocq────▶ the text that came from Lean
```

## Theorems

Each link leads to the line where the theorem is stated. A line has two theorems: in Lean, the text is the specification; in Rocq, the text is what the C is proved against.

| Of the text | In Lean | In Rocq |
| --- | --- | --- |
| **The verdict** | | |
| **Yes exactly when the draft accepts**, for any bytes | `accepts`<br>[accepts_iff](../rust/P521SchnorrRust/ExportedVerification.lean#L125) | `accepts`<br>[verdict_with_the_tables_of_the_source](../c/import/SameVerdict.v#L129) |
| **The multiplication** | | |
| s G - e P, for any tables that pass the test below | `generatorMinusPoint`<br>[generatorMinusPoint_standsFor](../rust/P521SchnorrRust/ExportedProduct.lean#L314) | `generatorMinusPoint`<br>[same_generator_minus_point](../c/import/SameProduct.v#L471) |
| Is the result the point R? | `isPoint`<br>[generatorMinusPoint_isPoint_iff](../rust/P521SchnorrRust/ExportedProduct.lean#L346) | `isPoint`<br>[same_is_point](../c/import/SameProduct.v#L99) |
| A test of the tables. Lean: if it says yes, each point is the multiple of G that it must be. Rocq: it says yes for the tables of the C | `areTables`<br>[areTables_areMultiples](../rust/P521SchnorrRust/ExportedTables.lean#L222) | `areTables`<br>[tables_of_the_source_pass](../c/import/SameTables.v#L71) |
| The signed digits of a number below 2^256 | `digitsOf`<br>[digitsOf_areDigits](../rust/P521SchnorrRust/ExportedDigits.lean#L220) | `digitsOf`<br>[same_digits](../c/import/SameProduct.v#L200) |
| **The hashes** | | |
| SHAKE256, for every message and every length | `shake`<br>[shake_eq](../rust/P521SchnorrRust/ExportedHash.lean#L206) | `shake`<br>[same_shake256](../c/import/SameHash.v#L347) |
| The hashes of the draft | `hashOfDraft`<br>[hashOfDraft_eq](../rust/P521SchnorrRust/ExportedHash.lean#L215) | `hashOfDraft`<br>[same_draft_hash](../c/import/SameHash.v#L386) |
| The challenge of a signature | `challengeOf`<br>[challengeOf_eq](../rust/P521SchnorrRust/ExportedHash.lean#L220) | `challengeOf`<br>[same_challenge](../c/import/SameHash.v#L397) |
| **The bytes** | | |
| The bytes of a point | `pointEncoding`<br>[pointEncoding_eq](../rust/P521SchnorrRust/ExportedEncodings.lean#L32) | `pointEncoding`<br>[same_point_encoding](../c/import/SameEncodings.v#L158) |
| The reading that 66 bytes deserve | `pointAnswer`<br>[pointAnswer_isReading](../rust/P521SchnorrRust/ExportedEncodings.lean#L144) | `pointAnswer`<br>[same_decoded_point](../c/import/SameEncodings.v#L223) |
| The bytes of R in a signature | `noncePointBytes`<br>[noncePointBytes_eq](../rust/P521SchnorrRust/ExportedEncodings.lean#L197) | `noncePointBytes`<br>[same_nonce_point_bytes](../c/import/SameEncodings.v#L238) |
| The bytes of s in a signature | `responseBytes`<br>[responseBytes_eq](../rust/P521SchnorrRust/ExportedEncodings.lean#L205) | `responseBytes`<br>[same_response_bytes](../c/import/SameEncodings.v#L246) |
| The signature made of both | `joinedBytes`<br>[joinedBytes_eq](../rust/P521SchnorrRust/ExportedEncodings.lean#L214) | `joinedBytes`<br>[same_joined_bytes](../c/import/SameEncodings.v#L254) |
| **The points** | | |
| P + P, for every point | `doubled`<br>[doubled_standsFor](../rust/P521SchnorrRust/ExportedPoints.lean#L45) | `doubled`<br>[same_double](../c/import/SamePoints.v#L139) |
| P + Q, for any two points | `checkedSum`<br>[checkedSum_standsFor](../rust/P521SchnorrRust/ExportedPoints.lean#L190) | `checkedSum`<br>[same_checked_sum](../c/import/SamePoints.v#L244) |
| P + Q, the fast way | `uncheckedSum`<br>[uncheckedSum_standsFor](../rust/P521SchnorrRust/ExportedPoints.lean#L67) | `uncheckedSum`<br>[same_unchecked_sum](../c/import/SamePoints.v#L169) |
| The same, when Q is given by x and y alone | `uncheckedSumWithAffine`<br>[uncheckedSumWithAffine_standsFor](../rust/P521SchnorrRust/ExportedPoints.lean#L117) | `uncheckedSumWithAffine`<br>[same_unchecked_sum_with_affine](../c/import/SamePoints.v#L185) |
| The y of the opposite point | `oppositeY`<br>[oppositeY_standsFor](../rust/P521SchnorrRust/ExportedPoints.lean#L266) | `oppositeY`<br>[same_opposite](../c/import/SamePoints.v#L262) |
| Are two points the same? | `isAffinePoint`<br>[isAffinePoint_iff](../rust/P521SchnorrRust/ExportedPoints.lean#L242) | `isAffinePoint`<br>[same_affine_point](../c/import/SamePoints.v#L265) |
| Are they the same, and not infinity? | `isSamePoint`<br>[isSamePoint_iff](../rust/P521SchnorrRust/ExportedPoints.lean#L226) | `isSamePoint`<br>[same_point_equality](../c/import/SamePoints.v#L275) |
| Are two numbers a point of the curve? | `isOnCurve`<br>[isOnCurve_iff](../rust/P521SchnorrRust/ExportedPoints.lean#L288) | `isOnCurve`<br>[same_curve](../c/import/SameEncodings.v#L43) |
| The y of this parity for this x, or nothing when there is none | `yOfParity`<br>[yOfParity_spec](../rust/P521SchnorrRust/ExportedEncodings.lean#L127) | `yOfParity`<br>[same_y_of_parity](../c/import/SameEncodings.v#L95) |
| The x of the base point G | `generatorX`<br>[generatorX_eq](../rust/P521SchnorrRust/ExportedPoints.lean#L280) | `generatorX`<br>[same_generator_x](../c/import/SameEncodings.v#L28) |
| The y of the base point G | `generatorY`<br>[generatorY_eq](../rust/P521SchnorrRust/ExportedPoints.lean#L281) | `generatorY`<br>[same_generator_y](../c/import/SameEncodings.v#L30) |

## Exactly what they say

- **The text** is in four files of Lean: [Export.lean](../specification/P521Schnorr/Export.lean) for the points and the bytes, [ExportProduct.lean](../specification/P521Schnorr/ExportProduct.lean) for the multiplication, [ExportHash.lean](../specification/P521Schnorr/ExportHash.lean) for the hashes and [ExportVerification.lean](../specification/P521Schnorr/ExportVerification.lean) for the verdict.
- **The file between the two** is [specification.txt](../c/import/specification.txt). The checker exports it from Lean again, and refuses any difference.
- **The tables.** The theorem of the multiplication holds for any tables that pass the test. Then each point is the odd multiple of G, of 2^256 G or of 2^512 G that it must be. Rocq computes that the 520 points of the C pass it.
- **Only in Lean.** That n is prime, that the curve has n points and that the addition is a group is not proved again in Rocq: the theorems of Lean say it of the same formulas.
- **The numbers modulo p** do not go through this text. The C is proved against [Specification.v](../c/proofs/Specification.v), a few lines written from the Lean ones. That they say the same thing is believed: point 3 of [ASSUMPTIONS.md](../ASSUMPTIONS.md#what-you-must-believe) says it, and names what carries the text from Lean to Rocq.
- The theorems in Rocq rest on no axiom, only on a rule of its kernel for what comes from Lean, `definitional UIP`: two proofs of one equality are the same, as they are in Lean.

---

[← The whole verification](7-whole-verification.md) · [All the blocks](../README.md#what-is-proved)
