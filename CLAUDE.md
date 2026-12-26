# CLAUDE.md — assay-faest project guidance

> This file and `AGENTS.md` must remain byte-identical below this header. When
> updating one, update both in the same commit.

## What this project is

assay-faest is a Lean 4 model of the FAEST signature scheme on the Assay framework
(github.com/swva-technologies/assay) and VCVio: an executable model that reproduces the
reference's known-answer tests byte for byte, and proofs about the construction. The target
(reference repository, tag, commit, specification version) is in `docs/PLAN.md`.

The Lean library and namespace are `FAEST`. Never declare anything in a top-level
`Torsor` namespace (Mathlib has `class Torsor`); Assay's namespace is `Assay`.

For state, see `docs/PLAN.md` (milestones and the scheme contract), `docs/API_SURFACE.md`
(headline declarations and status) and `docs/DEVELOPMENT.md` (design and specification
quirks).

## Build and run

```bash
./scripts/setup_lean_env.sh
source ~/.elan/env
lake exe cache get              # Mathlib build cache (blocked in some cloud sessions)
lake build
lake build FAEST.Parameters   # one module
.lake/packages/assay/gates/axiom_audit.sh FAEST
lake env lean scripts/HeadlineStatements.lean
./scripts/fetch_kat.sh
lake exe crt_tables
lake exe kat
./scripts/build_reference.sh   # the reference, under ASan and UBSan, into .lake/reference/
lake exe diff                   # differential tests against it (DIFF_CASES, DIFF_FILES, ...)
```

**Dependencies.** `lakefile.lean` requires Assay at a pinned commit; Mathlib and VCVio come
through it. To move them, bump Assay first, then this pin, keep `lean-toolchain` equal to
Assay's, and pin the workflow in `.github/workflows/lean4-build.yml` to the same commit.

Before committing any `.lean` file, build that module with `lake build <Module.Path>`.

## Source layout

```
FAEST.lean               Root import file
FAEST/
  Parameters.lean        The twelve version-3.0 parameter sets; sizes proved equal to the tables
  Owf.lean               The one-way function on VCVio's Rijndael (executable); output size
  KeyGen.lean            Key generation (executable): the key's rejection loop, the key pair
  Crt/Poly.lean          F_2[x] on naturals, irreducibility, bit-row linear maps, left inverses
  Crt/Field4.lean        F_4 and F_4[x], for the tower constructions
  Crt/Bilinear.lean      Bilinear algorithms; the cost search and the knapsack over places
  Crt/Algorithms.lean    The algorithms of the chosen plans, place residues, F_4 towers
  Crt/Tables.lean        The CRT multiplication tables (Appendix B), derived; their identity checks
  Field.lean             F_{2^λ} and F_{2^{3λ}} on Assay.BinaryField; the byte embedding
  FieldAlgebra.lean      The fields are GaloisField 2 λ; the byte embedding is a field homomorphism
  Hash.lean              The oracles H0..H5 (SHAKE), the AES counter-mode PRG, the trees' layout
  Bavc.lean              The batch all-but-one vector commitment: GGM tree, leaf commitments, opening
  Vole.lean              The VOLE commitment: small VOLEs, corrections, CRT masks, the lifted rows
  UniversalHash.lean     The VOLE hash and the degree-7 ZK hash
  WordBits.lean          What the word-level parity, bits, table product and column transpose compute (proofs)
  VoleModel.lean         The small VOLEs are Assay's VOLE; Q = V + u ⊗ Δ' on the rows, the columns and after the CRT lift (proofs)
  VoleResponse.lean      The verifier's rows and masks depend only on the seeds off the hidden leaves (proofs)
  LeafCommitBinding.lean Few hash keys let a leaf commitment have two seeds; the PRG's output size (proofs)
  VoleExtraction.lean    The extractor reads the seeds and the response back from the known H1 queries, all sets (proofs)
  VoleBinding.lean       Extractable binding with H0, H1 random oracles: (τ+1)Q²/2^(2λ) + Qτ/2^λ; FAEST-EM with the PRG's almost-injectivity game (proofs)
  VoleHashModel.lean     The VOLE hash is Assay's polynomial-evaluation hash, element by element (proofs)
  VoleHashChallenge.lean Challenge bytes are the hash's key; the hash catches nonzero inputs over them (proofs)
  ZkHashModel.lean       The ZK hash batches the constraints by two-point powers; few challenges cancel a nonzero vector (proofs)
  ConstraintList.lean    Every sink takes the same constraint list: the system commutes with maps of sinks (proofs)
  QuickSilverCheck.lean  The prover and verifier hash that list; the check with Assay's mask polynomial (proofs)
  FiatShamirBound.lean   EUF-NMA of the proof via Assay's responseGames, generic in the constraints; round errors (proofs)
  ProverAlgebra.lean     The prover's coefficient arrays as polynomials in Δ; top coefficients (proofs)
  SboxAlgebra.lean       The S-box polynomials on embedded bytes: S(x), and the inverse S-box check (proofs)
  OwfCircuit.lean        The encryption constraints on bytes: each round's S-box check is the AES state (proofs)
  SymbolicCircuit.lean   Each constraint is checkPoly of constraintPolys, of degree 2 or 7 (proofs)
  KeySchedule.lean       The key schedule's constraints hold iff the witness holds the AES schedule (proofs)
  OwfConstraints.lean    The constraints are the AES circuit: soundness on binary witnesses, completeness (proofs)
  CrtArith.lean          pmod and pmul are the remainder and product in F_2[x]; residues as bit blocks (proofs)
  CrtEuclid.lean         Long division, the extended-Euclid inverse, gcd and x^(2^k) in F_2[x]; the Rabin test is correct (proofs)
  CrtModuli.lean         The tree moduli are distinct, of total degree λ - w_grind (kernel computation on structural mirrors)
  CrtLiftColumns.lean    The lift columns are the CRT basis; the derived tables pass the lift check (proofs)
  CrtGauss.lean          Gauss-Jordan elimination over F_2 returns a left inverse of injective rows (proofs)
  CrtBilinear.lean       Bilinear algorithms as XOR-bilinear maps, fixed by their values on basis pairs (proofs)
  CrtPlaces.lean         The reduction rows of a place compute the residue modulo its modulus (proofs)
  CrtSmallAlgs.lean      The cost tables step by step; the small product algorithms on basis pairs (kernel computation)
  CrtTowers.lean         The tower check, the irreducibles of degree 6 and 8, the towers' fixed parts as literals
  CrtTowers/             The 39 tower cores of degree 6 and 8 on basis pairs, one per theorem (kernel computation)
  CrtPlaceAlgs.lean      Every place algorithm computes the residue of the product at its place (proofs)
  CrtInterpolation.lean  Residues at the tree moduli and the places determine a product: CRT injectivity (proofs)
  CrtSearch.lean         The knapsack search picks good places with distinct keys covering the degree (proofs)
  CrtAssembly.lean       The assembled rows are injective; buildTables computes the product modulo p (proofs)
  CrtPrune.lean          Pruning zero, duplicate and unused gates keeps every gate row's value (proofs)
  CrtBasis.lean          The derived tables compute u · Δ in F_{2^λ}; the tree moduli's degrees (proofs)
  CrtLift.lean           Reducing modulo the tree moduli inverts W_CRT: Δ is injective on grinding-valid challenges; rawKey (proofs)
  VerifierTranscript.lean The verifier with hash functions; an accepted signature is an accepting ResponseAccepts transcript (proofs)
  ByteOracle.lean        The verifier's hashes as random oracles on bytes (byteSpec); verifyQ; the byte EUF-NMA experiment
  ByteReduction.lean     The router: a byte-level forger as a forger against the chained random oracle (chainForger)
  RouterInvariant.lean   The router's mirror, snapshots and chained cache stay consistent (proofs)
  ByteLink.lean          A verifying forgery at the end of a routed run is an accepted chained proof, unless binding breaks (proofs)
  ByteNma.lean           EUF-NMA of the byte-level signatures: named key-recovery solver plus round and collision terms; FAEST-EM with E_x(k) ⊕ k key recovery and the PRG's almost-injectivity game (proofs)
  ByteSign.lean          Signing with the hashes as random oracles (signBy, signQ); the byte-level scheme byteSigAlg
  ByteSalt.lean          Fresh randomness hides H3: a private H3 per signature (proofs)
  ByteProgram.lean       The challenge hashes sampled and written over the cache; per-signature distance (proofs)
  ByteProgramGame.lean   The chosen-message experiment with programmed challenges (proofs)
  ByteSimulator.lean     The signing simulator from the public key: queries, then programming chall_3
  ByteOverlay.lean       The simulator's game: byte EUF-NMA of the overlay forger plus a chain collision (proofs)
  ByteUnforgeable.lean   EUF-CMA under the named signing-simulator assumption SimulatesSigner; to OWF key recovery (proofs)
  ByteGrind.lean         The programming signer draws its grinding challenges first, in distribution (proofs)
  GgmTree.lean           The GGM tree node by node: a recursion on the node index; hidden paths closed upwards (proofs)
  GgmOpening.lean        The opening reads only nodes off the hidden paths (proofs)
  BavcCorrectness.lean   The honest opening reconstructs the commitment h and the seeds off the hidden leaves (proofs)
  GgmView.lean           The GGM tree with its hidden seeds' expansions (EM: commitment and expansion) as Assay's keyed tree; the view (proofs)
  GgmSigner.lean         The signer from the tree's view; its paths and hidden seeds give way to uniform strings, PRG hybrid (proofs)
  CrtProduct.lean        The CRT tables compute the product u · Δ: gates, recombination, linearity in u (proofs)
  MaskCorrelation.lean   The masks' VOLE correlation q̄ = v̄ + ū · Δ for honest commitments (proofs)
  HonestTranscript.lean  Honest signatures give the verifier the prover's transcript; the honest ã_0 (proofs)
  Correctness.lean       Honest signatures verify: verify (sign …) = true, every parameter set (proofs)
  H5Oracle.lean          The gate hash H5 as a random oracle; the signer with H5 answered by a world (H5 table)
  H5Judge.lean           The verifier with H5 as an oracle; the signer's game against a table is the ideal derivation game (proofs)
  LeafShift.lean         Moving a hidden leaf's expansion moves u and the rows; the verifier's rows qRowsOf (proofs)
  MaskShift.lean         Moving the small VOLEs' u moves the masks' low bits (proofs)
  MaskPreimage.lean      Every key-sized value is a lifted mask plus a multiple of the tree moduli (proofs)
  MaskEntry.lean         The VOLE hash is linear and ã_1..ã_6 absorb mask shifts (proofs)
  VerifierA0.lean        Signing with the verifier's ã_0 instead of the prover's (proofs)
  GateShift.lean         The gate hashes at L_e and L_e ⊕ u' and their override (proofs)
  SwapConstruction.lean  The witness swap at given challenges: the shifts that turn the real view into the zero witness's (proofs)
  ViewShift.lean         Masking the GGM tree view's hidden outputs keeps the hybrid view's law (proofs)
  GateSwap.lean          Gate hashes in the swap; the view shift is invariant in distribution (proofs)
  DomainSigner.lean      The tree signer in the fresh-derivation game, in normal form (proofs)
  SignatureSwap.lean     One signature: real signer and dummy-witness signer close in total variation (proofs)
  IvCollision.lean       A signing repeats an H5 derivation only on an IV collision (proofs)
  DummyWorld.lean        The whole game: tree signer ≤ key-free signer plus the per-signature and repeat terms (proofs)
  KeyFreeTable.lean      The key-free game's judge is a chosen-message game over a uniform H5 table (proofs)
  KeyRecovery.lean       An overlap in the key-free game reveals the key: the named overlapSolver (proofs)
  KeyFreeHonest.lean     The key-free signer with honest chall_1, chall_2 queries (proofs)
  KeyFreeSim.lean        The key-free signer is the programming signer of a simulator from the public key (proofs)
  RomUnforgeable.lean    EUF-CMA with H5 a random oracle, no simulator assumption: key recovery + PRG + statistical terms; FAEST-EM with E_x(k) ⊕ k key recovery and the PRG's almost-injectivity game (proofs)
  Witness.lean           The extended witness
  Prover.lean            The QuickSilver prover for the OWF, on polynomials in Δ
  Sign.lean              Signing (executable): challenges, grinding, encoding
  Verify.lean            Verification (executable): reconstruction, the QuickSilver check at Δ
  KatScheme.lean         The parameter sets as Assay signature schemes, for the known-answer and differential tests
scripts/
  setup_lean_env.sh      Lean environment setup
  HeadlineStatements.lean Headline statement freeze
  KnownAnswerTests.lean  Known-answer tests (`lake exe kat`) on Assay's runner
  Differential.lean      Differential tests against the reference (`lake exe diff`) on Assay's runner
  CrtTables.lean         The derived CRT tables against the reference's headers (`lake exe crt_tables`)
  fetch_kat.sh           Fetches NIST's round-3 KATs and table headers, checked by SHA-256
  build_reference.sh     Unpacks the reference from the same package, builds its drivers under ASan and UBSan
docs/
  PLAN.md                Target and milestones
  API_SURFACE.md         Headline declarations and status
  DEVELOPMENT.md         Design and specification quirks
```

## Conventions

- `autoImplicit := false`; import only the Mathlib modules needed, never `import Mathlib`.
- Every file under `FAEST/` starts with `module`, imports its API with `public import`,
  and opens `@[expose] public section`. `scripts/*.lean` are not modules.
- One commit per completed work unit; every commit builds.
- No `axiom`, no `sorry`. Cryptographic assumptions are `Prop`-valued hypotheses.
- Generic results go upstream: a lemma that does not mention FAEST belongs in Assay, a
  generic primitive (a block cipher, a hash, a generator) in VCVio's `VCVio/Algorithms/`.
- Names describe content, never provenance: no workstream, phase, audit, step, session or
  temporary markers in identifiers (Assay's `gates/check_naming.sh` in CI).
- Executable code on byte arrays; each executable function is proved equal to a
  mathematical specification or listed as tested only in `docs/API_SURFACE.md`.

## Absolute policies

- **Security-by-docstring prohibition.** An identifier named after a security property must
  prove it or carry it as an explicit hypothesis.
- **Release messaging.** Every external claim states the result's status from
  `docs/API_SURFACE.md`: Proved, Proved under assumption (name the assumption), Statement
  only (never cited), Tested.
- **Pull requests.** No agent-session URLs in PR bodies or review comments.
- **Findings about the reference.** A crash, an out-of-bounds access or a divergence from the
  specification is reported to the maintainer before anything else, and stays out of public
  repositories until its disclosure.

## Pre-merge checks

CI calls Assay's reusable workflow `assay-gates.yml` with roots `FAEST`: the build
without warnings, no `sorry`, no `axiom` declarations, manifest drift, hypothesis
consumption, the axiom audit, the headline statement freeze, the naming rule on new
declarations, the CRT table check (`lake exe crt_tables`), the known-answer tests
(`lake exe kat`) and the differential tests against the reference built under the sanitizers
(`lake exe diff`).
