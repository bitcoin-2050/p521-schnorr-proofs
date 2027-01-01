# Replaying the proofs

`./reproduce.sh`, at the root of the repository, replays every proof from nothing in Docker. Clone the code beside the proofs first, as the [README](../README.md#replay-the-proofs) shows.

## How long it takes

| Command | What it does | Time |
| --- | --- | --- |
| `./reproduce.sh --quick` | replays every proof, in Rust and in C | about two hours |
| `./reproduce.sh` | the same, then puts mistakes in the code, which the proofs must refuse | several hours more |
| `./reproduce.sh rust` | the proofs of the Rust alone | the 119 theorems take about eight minutes on two cores |
| `./reproduce.sh c --quick` | the proofs of the C alone | the 169 theorems take about an hour and a half on one processor |

These times are those of a 64-bit ARM processor. The first time, the command also builds the tools, in about half an hour on four cores. They take 11 GB of disk, and the proofs 8 GB of memory. Every tool is at a fixed version, and once they are built, nothing more is downloaded.

It starts with the Rust. It prints a line for each check, then the name of each theorem. Then comes the C.

## Mistakes put in the code

Without `--quick`, the command changes the code, one instruction at a time, and replays the proofs. Each change must make a proof fail: a proof that still passed on wrong code would prove nothing.

## Good to know

- **The right version of the code.** The proofs keep the SHA-256 of each source file they read. The command takes the last commit of the code that has these files, and says which one.
- **CompCert.** The proofs of the C use it. It is made by INRIA, and free for research, teaching and personal use, not for a commercial one. The command says so before it downloads it.

## Without Docker

This command replays everything too and ends with the list of the theorems and their axioms. It refuses a source that changed, a proof left open and any other axiom. It also refuses a theorem that no longer says what [statements](../statements) records, and a file that Git does not follow. It reads the code as it is in its folder: the C must be at version 1.0.0, the one that the proofs are about. In a clone:

```sh
git -C ../p521-schnorr checkout v1.0.0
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

No file of CompCert is in this repository, and none that `clightgen` wrote: read its license.

Lake downloads the Lean packages into `.lake/packages`, and `lake exe cache get` spares you compiling Mathlib. The commands of this page suppose that the two libraries are cloned beside this repository; give their folders if they are elsewhere.

The checker has its own tests. Some of them change one instruction of the code, a shift, a loop or a limb, and see that the proof fails, or leave it alone and see that it passes:

```sh
P521_LIBRARY=../p521-schnorr python3 -m unittest discover tests
```
