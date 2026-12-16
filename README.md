# assay-faest

A Lean 4 model of the FAEST signature scheme on
[Assay](https://github.com/swva-technologies/assay). The goal is the reference
specification as executable Lean, checked byte for byte against the official known-answer
tests, with theorems on the same definitions. So far the parameter sets, the one-way
function, key generation, the CRT multiplication tables of the VOLE commitment, signing and
verification are modelled; the correctness and security theorems are not started (see the
status below).

**Target.** The reference implementation, its tag and commit, and the specification's
version: recorded in [`docs/PLAN.md`](docs/PLAN.md).

## Status

| Item | Status |
|------|--------|
| Parameter sets | twelve sets, sizes proved equal to the specification's tables |
| Key generation, signing, verification | all three done (Tested) |
| CRT multiplication tables | derived in Lean; all eight sets equal the reference's headers (Tested: `lake exe crt_tables`, not a theorem) |
| Known-answer tests | all 1,200 key pairs and signed messages match, all 1,200 signatures verify, rejection cases are refused (Tested) |
| Correctness and security theorems | under way: the fields are `GaloisField 2 λ`, and the byte embedding is a field homomorphism; the small VOLEs are Assay's VOLE, and the verifier's VOLE is `Q = V + u · W_CRT Δ'` given the prover's seeds and consistent corrections; the VOLE hash is, element by element, Assay's polynomial-evaluation hash (Proved). Over uniform field keys that hash sends a nonzero input to zero for at most a `(ℓ' - 1)/2^λ + 2^-4λ` share of them, but carrying that bound over to the keys read from the challenge (with its 64-bit `s_4`) is not yet proved |

Each theorem's status (Proved, Proved under assumption, Statement only, Tested) is in
[`docs/API_SURFACE.md`](docs/API_SURFACE.md); cite results only with it.

## Building

```bash
./scripts/setup_lean_env.sh     # elan and the Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache
lake build                      # the FAEST library
./scripts/fetch_kat.sh          # the reference's KATs and table headers into kat/reference/ (data only)
lake exe crt_tables             # the derived CRT tables against the reference's headers
lake exe kat                    # known-answer tests (KAT_KEYGEN_TESTS, KAT_SIGN_TESTS,
                                #   KAT_VERIFY_TESTS, KAT_REJECT_TESTS, KAT_FIRST,
                                #   KAT_FILES=<name>,...)
```

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`: the build without warnings, no `sorry`, no `axiom` declarations, manifest
drift, hypothesis consumption, the axiom audit, the headline statement freeze, the naming
rule, the CRT table check and the known-answer tests.
