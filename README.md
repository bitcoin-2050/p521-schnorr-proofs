# bitcoin2050-p521-schnorr-proofs

**The Rust crate and the C library accept a Schnorr signature on P-521 exactly when draft 6 of libp521 accepts it. This is proved, and Lean and Rocq check the proofs.**

P-521 is an elliptic curve, like the one Bitcoin uses, with larger numbers. Two libraries verify its Schnorr signatures, one in [Rust](https://github.com/bitcoin-2050/p521-schnorr-rs) and one in [C](https://github.com/bitcoin-2050/p521-schnorr). The proofs cover the whole verification, from the bytes received to the answer: any bytes given as a key, a message and a signature.

They read version 1.0.0 of each library. The C is now at version 1.1.1, and its code that verifies these signatures is the same. That version can also verify a second signature format, off by default, which these proofs do not cover.

The proofs of SHRINCS are in [shrincs-proofs](https://github.com/bitcoin-2050/shrincs-proofs).

- **288 theorems**: 119 in Lean, for the Rust and the mathematics, and 169 in Rocq, for the C. Lean and Rocq are programs that check proofs.
- **33,400 lines**, without a single `sorry` or `Admitted`, the two words that stand for a missing proof.
- **The mathematics too**: p and n are prime, the curve has n points, and they form a group.

## What is proved

One short page for each block: first the numbers and the points, then the steps of a verification, in order.

| | Block | What it does | Lean | Rocq |
| --- | --- | --- | ---: | ---: |
| 1 | [Numbers modulo p](proved/1-numbers-modulo-p.md) | Adds, multiplies and inverts the coordinates of the points. | 24 | 41 |
| 2 | [Numbers modulo n](proved/2-numbers-modulo-n.md) | Reads the number s of a signature, and computes with such numbers. | 2 | 20 |
| 3 | [Points of the curve](proved/3-points.md) | Adds two points, special cases included. | 26 | 22 |
| 4 | [Reading a key and a signature](proved/4-reading.md) | Turns bytes into points and numbers, or says why it refuses them. | 11 | 17 |
| 5 | [SHAKE256 and the challenge](proved/5-shake256.md) | Ties the signature to its message and its key. | 23 | 18 |
| 6 | [The multiplication](proved/6-multiplication.md) | Computes s G - e P, the heavy part of the work. | 6 | 21 |
| 7 | [**The whole verification**](proved/7-whole-verification.md) | Runs the steps above, and gives the verdict. | 3 | 6 |
| 8 | [One specification](proved/8-one-specification.md) | Proves that the Rust and the C follow the same text. | 24 | 24 |
| | | **Theorems** | **119** | **169** |

## Replay the proofs

One command replays everything from nothing, in Docker. The code goes beside the proofs:

```sh
git clone https://github.com/bitcoin-2050/p521-schnorr-proofs
git clone https://github.com/bitcoin-2050/p521-schnorr-rs
git clone https://github.com/bitcoin-2050/p521-schnorr
cd p521-schnorr-proofs && ./reproduce.sh --quick
```

It takes about two hours, half an hour more the first time, 11 GB of disk and 8 GB of memory. Without `--quick`, it also puts mistakes in the code, one at a time, and the proofs must refuse each of them: several hours more. [More on replaying](reproduce/README.md): one language alone, without Docker.

## What it rests on

You trust the kernels of Lean and Rocq, the tools that read the Rust and the C, the export that carries the specification from Lean to Rocq, and your compiler. You also trust two small functions of the C that go through `volatile`, `p521_hide_from_optimiser` and `p521_wipe`. A few lines on the numbers modulo p are written once for Lean and once for Rocq: that they say the same is believed. That the loops of the C end is read in the code, not proved. The proofs speak of the verification, in version 1.0.0 of the C: signing, the other modules and the security of the scheme itself are outside, and a large quantum computer breaks P-521. [ASSUMPTIONS.md](ASSUMPTIONS.md) says each point exactly.

## Where things are

| Folder | What is in it |
| --- | --- |
| [`specification`](specification/P521Schnorr) | what the code must compute, in Lean: short, and made to be read |
| [`rust`](rust/P521SchnorrRust) | the proofs of the Rust, and those of the mathematics |
| [`c/proofs`](c/proofs), [`c/import`](c/import) | the proofs of the C, and the text that comes from Lean |
| [`statements`](statements) | what each theorem says, printed by Lean and Rocq |
| [`reproduce`](reproduce), [`tools`](tools), [`tests`](tests) | the command, the checker and its tests |

Copyright 2026 Mounir R'Quiba. [MIT](LICENSE). To report a bug or send a change, read [CONTRIBUTING.md](CONTRIBUTING.md). Part of [Bitcoin 2050](https://bitcoin2050.org).
