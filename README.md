# assay-faest

A Lean 4 model of the FAEST signature scheme on
[Assay](https://github.com/swva-technologies/assay). The goal is the reference
specification as executable Lean, checked byte for byte against the official known-answer
tests, with theorems on the same definitions. Key generation, signing and verification of all
twelve parameter sets reproduce all 1,200 known-answer tests and agree with the reference on
fresh inputs. EUF-CMA of the byte-level signatures is reduced, with the hashes as random
oracles, to named key-recovery and PRG problems plus statistical terms, and honest signatures
verify (both proved given the CRT tables' gate count, which is tested; see the status below).

**Target.** The reference implementation, its tag and commit, and the specification's
version: recorded in [`docs/PLAN.md`](docs/PLAN.md).

## Status

| Item | Status |
|------|--------|
| Parameter sets | twelve sets, sizes proved equal to the specification's tables |
| Key generation, signing, verification | all three done (Tested) |
| CRT multiplication tables | derived in Lean; all eight sets equal the reference's headers (Tested: `lake exe crt_tables`, not a theorem) |
| Known-answer tests | all 1,200 key pairs and signed messages match, all 1,200 signatures verify, rejection cases are refused (Tested) |
| Differential tests | on fresh random inputs the model and the reference implementation (built under AddressSanitizer and UBSan) produce the same keys and signed messages and the same verdicts on honest and modified signatures, for all twelve sets (Tested: `lake exe diff`) |
| Correctness | honest signatures verify, for every parameter set: `verify (sign …) = true` for keys from key generation (Proved given the tables' gate count, which is Tested), and Tested by the known-answer and differential tests |
| Security theorems | the fields are `GaloisField 2 λ`, and the byte embedding is a field homomorphism; the small VOLEs are Assay's VOLE, and the verifier's VOLE is `Q = V + u · W_CRT Δ'` given the prover's seeds and consistent corrections; the VOLE hash is, element by element, Assay's polynomial-evaluation hash (Proved); over uniform challenge bytes that hash sends a nonzero input to zero for at most a `(ℓ' - 1)/2^λ + 2^-4λ` share of them (Proved); the VOLE commitment is extractably binding with random-oracle hashes (Proved; for FAEST-EM up to the success of a named adversary in the specification's almost-injectivity game of the PRG, which is not assumed), the QuickSilver check with masks is Assay's, and the proof is EUF-NMA in the random-oracle model for any constraints of degree at most seven (Proved); the key `Δ = W_CRT · Δ'` is injective on the grinding-valid challenges (Proved).  The derived CRT tables pass the lift check on every parameter set (Proved: the tree moduli are distinct irreducibles); they compute the product `u · Δ` of `F_{2^λ}` on every parameter set (Proved), and their tree moduli have the trees' depths (Proved); their gate count (one gate per bit of `c_mult`) is Tested. An accepted byte-level signature is an accepting transcript of that proof, for the bit constraints and the AES circuit of the public key (Proved). The one-way function's constraints are polynomials of degree at most seven in the witness bits that vanish at a binary witness exactly when it holds a key mapping the input to the output, and at the extended witness of every accepted key (Proved). With the verifier's hash functions as random oracles, a byte-level forger forges with probability at most that of a named solver recovering a key of the one-way function from the public key, plus the round errors and collision terms (Proved; no hardness assumed); for FAEST-EM the key is one with `E_x(k) ⊕ k = y` and the binding term adds the success of a named adversary in the specification's almost-injectivity game of the PRG, which is not assumed. EUF-CMA of the byte-level signatures is reduced to the same key recovery, plus collision, programming and salt terms (Proved under assumption: the named signing-simulator assumption `SimulatesSigner`, which the specification's proof gets from the hiding of the VOLE commitment; not proved here). With `H5` a random oracle, as in the specification's proof, EUF-CMA needs no such assumption: it is reduced to two named key-recovery solvers, the PRG's multi-key challenge advantages of named reductions on the GGM trees, and statistical terms (Proved given the tables' gate count, which is Tested; no hardness assumed); for FAEST-EM the solvers recover a key with `E_x(k) ⊕ k = y`, and the bound adds the success of a named adversary in the PRG's almost-injectivity game, which is not assumed |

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
./scripts/build_reference.sh    # the reference, under ASan and UBSan, into .lake/reference/
lake exe diff                   # differential tests against it on fresh inputs
```

CI runs Assay's shared gates (`assay-gates.yml`) at the Assay commit pinned in
`lakefile.lean`: the build without warnings, no `sorry`, no `axiom` declarations, manifest
drift, hypothesis consumption, the axiom audit, the headline statement freeze, the naming
rule, the CRT table check, the known-answer tests and the differential tests against the
reference.
