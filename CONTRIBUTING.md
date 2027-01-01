# Contributing

Bug reports and small, focused fixes are welcome. Read this page first: a pull request that breaks one of these rules is closed without review.

These rules are for contributions from outside.

## Language models

You may use one as a tool. The change is still yours, and you answer for it:

- you know the language, and you could have written the change yourself;
- you have read every line, you know what it does and what it touches, and you can explain it without help;
- you write the pull request, the issues, the comments and the answers yourself, in your own words. If you quote a model, say so, and say why it matters;
- no agent opens a pull request or an issue, comments or reviews on its own;
- no tool is named as the author or a co-author of a commit.

A contribution that does not follow this can be closed without review. Your English does not need to be perfect.

## Before you write code

- Open an issue first, and wait for an answer. Only an obvious fix of a few lines can skip it.
- One pull request, one subject. No reformatting, renaming or cleanup along the way.
- No new dependency: Lean with Mathlib and Aeneas, Rocq with CompCert and VST, and nothing else.
- No code copied from another project, whatever its license. Name the work you learned from.

## Proofs

- No `sorry`, no `Admitted`, no axiom that is not in `theorems.json`. The checker refuses them.
- A statement is written in words of ordinary arithmetic, and says nothing of how the code works.
- A new theorem goes into `theorems.json` and into the page of its block, in [proved](proved), in the same change. What it assumes goes into `ASSUMPTIONS.md`.
- `python3 tools/proved_pages.py --write` then puts the lines of the links and the counts of the README right.
- Whole names, short lemmas, one step per lemma. Comments say why, not what.
- No file of CompCert, and none that `clightgen` wrote: its license does not allow it here.
- The files of `rust/P521SchnorrRust/Translation` are written by `tools/translate_rust.sh`, never by hand, except `FunsExternal.lean`.

This must pass, without a warning:

```sh
tools/check_proofs.py --crate ../p521-schnorr-rs --library ../p521-schnorr --aeneas <folder of Aeneas>
P521_LIBRARY=../p521-schnorr python3 -m unittest discover tests
```

## Tests

Every change of the checker comes with its tests. The name of a test starts with what it proves (`test_passing_` and so on):

- `passing_` the expected path works
- `breaking_` the wrong path is refused, with the exact error
- `neutral_` what must not change does not
- `inverse_` the other way round: code made wrong on purpose breaks its proof
- `derived_` a consequence holds: an invariant, a format, an order

Never change an existing test to make it pass.

## Bitcoin rules

Anything that touches consensus, a protocol or a file format cites its source: a BIP, a specification, or a block of the main chain that shows it. "Everyone does it" is not a source.

## Commits

- Your real name, and a sign-off on each commit (`git commit -s`). It certifies the [Developer Certificate of Origin](https://developercertificate.org): the work is yours to give.
- A short subject that says what changed. The body says why.
- Your contribution is under the license of this repository.

## What gets closed

- Typo-only pull requests, badges, mass renames, dependency bumps nobody asked for.
- Changes with no issue, no test, or no reason given.
- Advertising, tokens, and requests for an airdrop or a listing.

No answer is promised within a given time, and a good patch can still be refused.

## Conduct

Talk about the code, not the person. Insults, harassment and spam get the account blocked.

## Security

Never open an issue for a vulnerability. See [SECURITY.md](SECURITY.md).
