# 5. SHAKE256 and the challenge

The challenge e is a hash of the point R, the key and the message. It ties the signature to this message and this key. If it left one of them out, a signature could serve for another message or another key. The hash is SHAKE256, from the standard FIPS 202.

```text
bytes ─▶ blocks of 136 bytes ─▶ each block mixed into a state of 25 words,
                                then the whole state permuted ─▶ output, of any length
```

The permutation is called Keccak-f[1600]. It repeats five steps, which the standard names θ, ρ, π, χ and ι.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| **The challenge** | | |
| **The challenge of a signature**, 32 bytes | `challenge`<br>[challenge_spec](../rust/P521SchnorrRust/Framing.lean#L128) | `p521_challenge`<br>[body_challenge](../c/proofs/Framing.v#L343) |
| A hash of the draft, for three fields in Rust and any list in C | `hash_three_fields`<br>[hashThreeFields_spec](../rust/P521SchnorrRust/Framing.lean#L107) | `p521_hash_fields`<br>[body_hash_fields](../c/proofs/Framing.v#L300)<br>`p521_hash_fields_of_profile`<br>[body_hash_fields_of_profile](../c/proofs/Framing.v#L228) |
| The start of every hash of the draft | `start_hash`<br>[startHash_spec](../rust/P521SchnorrRust/Framing.lean#L95) | `p521_start_hash`<br>[body_start_hash](../c/proofs/Framing.v#L164) |
| A field, with its length before it | `absorb_field`<br>[absorbField_spec](../rust/P521SchnorrRust/Framing.lean#L83) | `p521_absorb_field`<br>[body_absorb_field](../c/proofs/Framing.v#L89) |
| A length, on eight bytes | `absorb_length`<br>[absorbLength_spec](../rust/P521SchnorrRust/Framing.lean#L59) | `p521_absorb_length`<br>[body_absorb_length](../c/proofs/Framing.v#L63) |
| **SHAKE256** | | |
| A new state | `Shake256::new`<br>[new_spec](../rust/P521SchnorrRust/Sponge.lean#L35) | `p521_shake256_init`<br>[body_shake256_init](../c/proofs/Sponge.v#L102) |
| The state after any bytes | `Shake256::absorb`<br>[absorb_spec](../rust/P521SchnorrRust/Sponge.lean#L209) | `p521_shake256_absorb`<br>[body_shake256_absorb](../c/proofs/Sponge.v#L151) |
| The output, for any length | `Shake256::squeeze`<br>[squeeze_spec](../rust/P521SchnorrRust/Sponge.lean#L349) | `p521_shake256_squeeze`<br>[body_shake256_squeeze](../c/proofs/Sponge.v#L290) |
| One byte mixed in | `Shake256::absorb_byte`<br>[absorbByte_spec](../rust/P521SchnorrRust/Sponge.lean#L165)<br>`Shake256::xor_byte`<br>[xorByte_spec](../rust/P521SchnorrRust/Sponge.lean#L57) | `p521_keccak_xor_byte`<br>[body_keccak_xor_byte](../c/proofs/Sponge.v#L40) |
| Eight bytes mixed in at once | `Shake256::absorb_lane`<br>[absorbLane_spec](../rust/P521SchnorrRust/Sponge.lean#L177)<br>`lane_of_bytes`<br>[laneOfBytes_spec](../rust/P521SchnorrRust/Sponge.lean#L124) | |
| The end of a block | `Shake256::advance`<br>[advance_spec](../rust/P521SchnorrRust/Sponge.lean#L133) | |
| One byte of the output | `low_byte`<br>[lowByte_spec](../rust/P521SchnorrRust/Sponge.lean#L268) | `p521_keccak_byte`<br>[body_keccak_byte](../c/proofs/Sponge.v#L74) |
| **The permutation** | | |
| Keccak-f[1600] of the state | `permute`<br>[permute_spec](../rust/P521SchnorrRust/Keccak.lean#L287) | `p521_keccak_permute`<br>[body_keccak_permute](../c/proofs/Keccak.v#L250) |
| θ | `theta`<br>[theta_spec](../rust/P521SchnorrRust/Keccak.lean#L151) | `p521_keccak_theta`<br>[body_keccak_theta](../c/proofs/Keccak.v#L40) |
| ρ, then π | `rho_and_pi`<br>[rhoAndPi_spec](../rust/P521SchnorrRust/Keccak.lean#L214) | `p521_keccak_rho_pi`<br>[body_keccak_rho_pi](../c/proofs/Keccak.v#L118) |
| χ in C; χ, then ι in Rust | `chi_and_iota`<br>[chiAndIota_spec](../rust/P521SchnorrRust/Keccak.lean#L274) | `p521_keccak_chi`<br>[body_keccak_chi](../c/proofs/Keccak.v#L158) |
| What these steps read and give at each place | `column_parity`<br>[columnParity_spec](../rust/P521SchnorrRust/Keccak.lean#L55)<br>`column_correction`<br>[columnCorrection_spec](../rust/P521SchnorrRust/Keccak.lean#L111)<br>`corrected_lane`<br>[correctedLane_spec](../rust/P521SchnorrRust/Keccak.lean#L126)<br>`moved_lane`<br>[movedLane_spec](../rust/P521SchnorrRust/Keccak.lean#L202)<br>`mixed_lane`<br>[mixedLane_spec](../rust/P521SchnorrRust/Keccak.lean#L253) | `p521_rotate_left`<br>[body_rotate_left](../c/proofs/Keccak.v#L19) |
| **The constants of the C** | | |
| The constants written in the source are those of the specification | | [constants_hold_what_the_specification_says](../c/proofs/Constants.v#L329) |
| They are variables of the library, declared read-only | | [constants_are_variables_of_the_program](../c/proofs/Constants.v#L299) |

## Exactly what they say

- **Any message, any length.** The theorems hold for every message, every tag and every length asked for. They cover every function of `src/keccak.rs`.
- **The hashes of the draft** are `D(L, tag, x1, …, xN)`: L bytes of output, for a tag and a list of fields. The challenge is `D(32, "schnorr/challenge", C(R), C(P), m)`, where C(R) and C(P) are the [66 bytes of the two points](4-reading.md) and m is the message.
- **The specification** is in [Shake.lean](../specification/P521Schnorr/Shake.lean), as FIPS 202 gives it, and in [Draft.lean](../specification/P521Schnorr/Draft.lean). The constants of ρ and ι are computed there by the algorithms of the standard, and the kernel checks that the tables of the crate hold the same numbers.
- **By bytes or by blocks.** The C takes one byte at a time, the Rust one or eight, and the specification whole blocks. Two files, both called `SpongeBytes`, prove that all give the same output.
- **The constants of the C** are zero in the field, the constants of ρ and ι, the three texts of the draft with their lengths, and the limbs of n.
- **In Rust**, the functions never panic. **In C**, they read and write only the memory they were given, and do nothing undefined. An empty message may have a null pointer. The state is wiped after the output, and so is the work space of the permutation: that is the promise of `p521_wipe`, which is believed (point 9 of [ASSUMPTIONS.md](../ASSUMPTIONS.md#what-you-must-believe)).
- The tests of the checker also run the specification, and compare its outputs with those of `hashlib`, in Python.

---

[← Reading a key and a signature](4-reading.md) · [All the blocks](../README.md#what-is-proved) · [The multiplication →](6-multiplication.md)
