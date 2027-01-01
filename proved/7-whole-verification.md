# 7. The whole verification

This is the result that the other blocks lead to. For any bytes given as a key, a message and a signature, the code accepts exactly when draft 6 of libp521 accepts. On a blockchain, one signature that some nodes accept and others refuse splits the network in two.

```text
key, 66 bytes ─────────▶ the point P ─────┐
signature, 131 bytes ──▶ the point R, s ──┼──▶ is s G = R + e P ?
R, key and message ────▶ the challenge e ─┘
```

[Verification.lean](../specification/P521Schnorr/Verification.lean) says in a few lines what the draft accepts: the key encodes a point P, the signature encodes a point R and a number s below n, and s G = R + e P.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| **The verdict, from the bytes** | `verifyBytes`<br>[verifyBytes_spec](../rust/P521SchnorrRust/Verify.lean#L221) | [verify_status_is_accepted_by_c](../c/proofs/Verify.v#L512) |
| The answer for a key already read | `PublicKey::verify`<br>[verify_spec](../rust/P521SchnorrRust/Verify.lean#L173) | `p521_schnorr_verify`<br>[body_schnorr_verify](../c/proofs/Verify.v#L487) |
| The same inside the library, without the public function | | `p521_verify_wire`<br>[body_verify_wire](../c/proofs/Verify.v#L425) |
| The answer for R and s already read | `verify_parts`<br>[verifyParts_spec](../rust/P521SchnorrRust/Verify.lean#L94) | `p521_verify_parts`<br>[body_verify_parts](../c/proofs/Verify.v#L301) |
| Is s G - e P the point R? | | `p521_equation_holds`<br>[body_equation_holds](../c/proofs/Verify.v#L223) |
| Every function of the library keeps what the proofs of the others rely on | | [every_function_keeps_its_promise](../c/proofs/Linking.v#L17) |

## Exactly what they say

**In Rust.** `verifyBytes` is `PublicKey::from_bytes`, then `PublicKey::verify`. For any bytes of any length, both return, without a panic, and accept exactly when the draft accepts. A refusal gives its first cause.

**In C.** For a key that `p521_schnorr_public_key_parse` read, and any bytes given as a message and a signature, `p521_schnorr_verify` returns `P521_SCHNORR_OK` exactly when the draft accepts, and otherwise the first cause of refusal. It reads and writes only the memory it was given, and does nothing that C leaves undefined. The detail of an error goes to the place given, or to the function's own: the theorem does not say what it holds. The theorem says what the function answers when it answers. That its loops end is read in the code: each one runs up to a bound.

**How the theorem of the C closes.** Four steps lead from the code to the draft:

1. `p521_schnorr_verify` returns `verify_status`, for the tables in memory (`body_schnorr_verify`), and these are the 520 points of the source ([the table](6-multiplication.md)).
2. `verify_status` is `P521_SCHNORR_OK` exactly when `accepted_by_c` says yes (`verify_status_is_accepted_by_c`). Both are in [VerifyFormulas.v](../c/proofs/VerifyFormulas.v).
3. With these points, `accepted_by_c` is the function `accepts` of the text exported from Lean, for any bytes.
4. `accepts` says yes exactly when the draft accepts.

[The last page](8-one-specification.md) has the theorems of steps 3 and 4. The reader joins them: one is of Rocq, the other of Lean, about the same function.

**Joining the C.** Every function is proved with the same list of promises: it may rely on the promise of a function that it calls. `every_function_keeps_its_promise` joins them all. Only two promises are left without a proof, those of the two functions that go through `volatile` (point 9 of [ASSUMPTIONS.md](../ASSUMPTIONS.md#what-you-must-believe)).

The theorems cover every function of `src/verify.h`. With the functions of the other pages, that is all that the library runs, in both languages, to verify one signature, from the bytes it receives to its answer.

---

[← The multiplication](6-multiplication.md) · [All the blocks](../README.md#what-is-proved) · [One specification →](8-one-specification.md)
