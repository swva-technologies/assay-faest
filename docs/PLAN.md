# Plan

## Target

| Item | Value |
|------|-------|
| Reference repository | github.com/faest-sign/faest-ref (MIT) |
| Tag and commit | `v3.0.0`, commit `ebefcbd` (2026-08-31): the version whose known-answer tests NIST published for round 3 |
| Specification | FAEST version 3.0, `FAEST_specifications.pdf` of the NIST round-3 package (SHA-256 `a880ae59c1f35e0a54a83316de85e2b70bf3ca80f1b4b593340008bc4ef9107b`) |
| Known-answer tests | `KAT/` of NIST's `FAEST_round3.zip` (SHA-256 `cd3d2228db4244a825e8931daf90c1ca6f795184339358f1b32c4f14fd64bc48`): 12 sets × 100 tests, `sm = msg ‖ sig`; fetched and checked by `scripts/fetch_kat.sh` |

Later tags (`v3.0.1` to `v3.0.4`) change build and platform code; none of their changelog
entries changes the bytes of keys or signatures, and the model follows `v3.0.0`.

## The scheme contract

A scheme joins Assay when this repository has (Assay `docs/DEVELOPMENT.md` § 4.5):

| # | Item | Status |
|---|------|--------|
| 1 | A pinned target (above) | done |
| 2 | The pinned chain: Assay at a commit, `lean-toolchain` equal to Assay's | done |
| 3 | Parameter sets as data, sizes proved equal to the specification's tables | done (`FAEST/Parameters.lean`) |
| 4 | Executable key generation, signing and verification on byte arrays | key generation (`FAEST/KeyGen.lean`) |
| 5 | All official known-answer tests reproduced through `Assay.Kat.Runner` | all 1,200 key pairs |
| 6 | Specification quirks recorded (`docs/DEVELOPMENT.md`) | as found |
| 7 | Bridge theorems, or each executable function listed as tested only | as written (`docs/API_SURFACE.md`) |
| 8 | Correctness: honest signatures verify, for every parameter set | |
| 9 | Security: the scheme's notion as a bound on a named reduction under named assumptions | |
| 10 | The shared gates in CI (`assay-gates.yml`) | done |

## Milestones

One pull request per milestone, each with every test passing locally.

| # | Milestone | Content |
|---|-----------|---------|
| F0 | Scaffolding | Target, parameter sets with their sizes proved, KAT layout check in CI (done, PR 1) |
| F1 | One-way function and key generation | The OWF on VCVio's Rijndael (AES-128/192/256; Rijndael-128, -192 and -256 with equal block and key for the EM sets), key generation on the NIST generator; all 1,200 public and secret keys match (done) |
| F2 | Fields and the witness | `F_{2^λ}` and its subfields, the OWF's witness extension |
| F3 | VOLE and commitments | The PRG, the leaf commitments, the batch all-but-one vector commitment with `T_open`, VOLE on `Assay.Vole` (the conversion proved equal to Assay's `voleU`/`voleV`) |
| F4 | Signing | The OWF constraints, QuickSilver (`Assay.Vole.QuickSilver`), grinding, the encoding; all 1,200 signed messages match |
| F5 | Verification | Verification; all 1,200 signatures accepted, rejection cases |
| F6 | Proofs | Field arithmetic is `GaloisField`, the OWF circuit is AES, the VOLE correlation, honest signatures verify; then soundness of the QuickSilver check as used |
