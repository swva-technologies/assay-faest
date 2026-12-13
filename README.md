# assay-faest

A Lean 4 model of the FAEST signature scheme on
[Assay](https://github.com/swva-technologies/assay). The goal is the reference
specification as executable Lean, checked byte for byte against the official known-answer
tests, with theorems on the same definitions. So far only the parameter sets are modelled:
key generation, signing and verification are not written yet, and the known-answer tests
check only the files' layout, lengths, seeds and messages (see the status below).

**Target.** The reference implementation, its tag and commit, and the specification's
version: recorded in [`docs/PLAN.md`](docs/PLAN.md).

## Status

| Item | Status |
|------|--------|
| Parameter sets | twelve sets, sizes proved equal to the specification's tables |
| Key generation, signing, verification | not started |
| Known-answer tests | layout of all 1,200 tests checked; contents pending |
| Correctness and security theorems | not started |

Each theorem's status (Proved, Proved under assumption, Statement only, Tested) is in
[`docs/API_SURFACE.md`](docs/API_SURFACE.md); cite results only with it.

## Building

```bash
./scripts/setup_lean_env.sh     # elan and the Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache
lake build                      # the FAEST library
./scripts/fetch_kat.sh          # the reference's KATs into kat/reference/ (data only)
lake exe kat                    # known-answer tests (KAT_KEYGEN_TESTS, KAT_SIGN_TESTS,
                                #   KAT_VERIFY_TESTS, KAT_REJECT_TESTS, KAT_FIRST,
                                #   KAT_FILES=<name>,...)
```

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`: the build without warnings, no `sorry`, no `axiom` declarations, manifest
drift, hypothesis consumption, the axiom audit, the headline statement freeze, the naming
rule and the known-answer tests.
