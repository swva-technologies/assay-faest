# Plan

## Target

| Item | Value |
|------|-------|
| Reference repository | github.com/faest-sign/faest-ref (MIT) |
| Tag and commit | `v3.0.0`, commit `ebefcbd` (2026-08-31): the version whose known-answer tests NIST published for round 3 |
| Specification | FAEST version 3.0, `FAEST_specifications.pdf` of the NIST round-3 package (SHA-256 `a880ae59c1f35e0a54a83316de85e2b70bf3ca80f1b4b593340008bc4ef9107b`) |
| Known-answer tests | `KAT/` of NIST's `FAEST_round3.zip` (SHA-256 `cd3d2228db4244a825e8931daf90c1ca6f795184339358f1b32c4f14fd64bc48`): 12 sets × 100 tests, `sm = msg ‖ sig`; fetched and checked by `scripts/fetch_kat.sh` |
| CRT tables | `Reference_Implementation/faest_128f/tables/*.h` of the same package (eight headers, identical in all twelve implementation folders), fetched with the KATs |

Later tags (`v3.0.1` to `v3.0.4`) change build and platform code; none of their changelog
entries changes the bytes of keys or signatures, and the model follows `v3.0.0`.

## The scheme contract

A scheme joins Assay when this repository has (Assay `docs/DEVELOPMENT.md` § 4.5):

| # | Item | Status |
|---|------|--------|
| 1 | A pinned target (above) | done |
| 2 | The pinned chain: Assay at a commit, `lean-toolchain` equal to Assay's | done |
| 3 | Parameter sets as data, sizes proved equal to the specification's tables | done (`FAEST/Parameters.lean`) |
| 4 | Executable key generation, signing and verification on byte arrays | key generation (`FAEST/KeyGen.lean`), signing (`FAEST/Sign.lean`), verification (`FAEST/Verify.lean`) |
| 5 | All official known-answer tests reproduced through `Assay.Kat.Runner` | all 1,200 key pairs and signed messages, all 1,200 signatures accepted, rejection cases refused |
| 6 | Specification quirks recorded (`docs/DEVELOPMENT.md`) | as found |
| 7 | Bridge theorems, or each executable function listed as tested only | as written (`docs/API_SURFACE.md`) |
| 8 | Correctness: honest signatures verify, for every parameter set | done given the tables' gate count (`t.f.size = nMult`, Tested): `verify_sign`, `verify_sign_keygen` (`FAEST/Correctness.lean`) |
| 9 | Security: the scheme's notion as a bound on a named reduction under named assumptions | done given the tables' gate count (`t.f.size = nMult`, Tested): EUF-CMA of all twelve sets with the hashes as random oracles, reduced to named key-recovery solvers and named PRG reductions plus statistical terms (`FAEST/RomUnforgeable.lean`; `docs/API_SURFACE.md`) |
| 10 | The shared gates in CI (`assay-gates.yml`) | done |
| 11 | Differential tests against the reference (`Assay.Kat.Differential`) | done: all twelve sets agree on fresh and modified inputs, the reference under the sanitizers |

## Milestones

One pull request per milestone, each with every test passing locally.

| # | Milestone | Content |
|---|-----------|---------|
| F0 | Scaffolding | Target, parameter sets with their sizes proved, KAT layout check in CI (done, PR 1) |
| F1 | One-way function and key generation | The OWF on VCVio's Rijndael (AES-128/192/256; Rijndael-128, -192 and -256 with equal block and key for the EM sets), key generation on the NIST generator; all 1,200 public and secret keys match (done) |
| F2 | CRT multiplication tables | The tables of `VOLECommit` (`F`, `G`, `W_TREE`, `W_GATE`, `W_CRT`, the tree moduli, `M_TREE`; Appendix B) derived in Lean by a port of the reference's generator `vole_mult_tables.py`; all eight table sets equal the reference's headers word for word, and the tables compute `u · Δ mod p` on every basis pair (done) |
| F3 | Signing | `F_{2^λ}` and the witness extension, the PRG, the leaf commitments, the batch all-but-one vector commitment with `T_open`, the VOLE commitment with the CRT masks, the OWF constraints, the QuickSilver prover, grinding, the encoding; all 1,200 signed messages match (done). One pull request: only signatures have known-answer tests |
| F4 | Verification | Verification; all 1,200 signatures accepted, rejection cases refused (done) |
| F5 | Proofs | One pull request per item: F5.1 the fields are `GaloisField 2 λ` (through `Assay.BinaryField`) and `byteCombine` is the embedding of the AES field sending `x` to `β` (done); F5.2 the OWF circuit is AES (done: the constraints are polynomials of degree at most seven in the witness bits, vanishing at a binary witness exactly when it holds a key `k` with `owf k x = y`, and at the extended witness of every accepted key); F5.3 the executable VOLE is `Assay.Vole`'s with the CRT masks (done: the small VOLEs, the verifier's rows and columns and the CRT lift, `FAEST/VoleModel.lean`; the masks, `FAEST/MaskCorrelation.lean`); F5.4 the prover's polynomials are QuickSilver's (done: `FAEST/QuickSilverCheck.lean`, `FAEST/SymbolicCircuit.lean`); F5.5 honest signatures verify (done: `FAEST/BavcCorrectness.lean`, `FAEST/Correctness.lean`); F5.6 soundness of the QuickSilver check as used, and beyond it EUF-NMA and EUF-CMA in the random-oracle model (done: `FAEST/FiatShamirBound.lean`, `FAEST/ByteNma.lean`, `FAEST/RomUnforgeable.lean`; the bounds assume the tables' gate count, which is Tested) |
