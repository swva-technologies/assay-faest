# Design

How the model is organised, which parts are executable and which are specifications, and
each place where the specification document, the reference code and the model disagree.

## Parameters

`FAEST.ParamSet` holds the inputs of Tables 3.2 and 3.3 of the specification; every other
size is derived by the specification's formulas (`ell`, `constraints`, `sigBits`, …), and
the theorems in `FAEST/Parameters.lean` check the derived values against both the tables
and the reference's `meson.build`. The FAEST-EM sets have no key schedule (`ske = 0`), a
single block (`β = 1`) and the block size of `λ` (`nst = λ / 32`); their OWF input and
output are `λ` bits.

## The one-way function and key generation

`FAEST.owf` follows the reference's `owf.c`: AES-λ of the input block (and, for `λ > 128`,
of the input with the low bit of byte 0 flipped) under the secret key; for the EM sets,
`E_x(k) ⊕ k` with the public input as the cipher key. FAEST-EM-192 uses Rijndael with 24-byte
blocks and keys (`FAEST.rijndael192`, VCVio's Rijndael at `Nb = Nk = 6`); the EM-192 key
pairs are the only test of that shape.

Key generation draws the OWF key first and the input second, although the secret key stores
the input first (`sk = x ‖ k`). The key is redrawn while bits 0 and 1 of its first byte are
both set. The model bounds the redraws at `keygenFuel = 256` attempts so that it is a total
function.

## The CRT multiplication tables

`VOLECommit` masks `u · Δ` with tables of a bilinear algorithm (Appendix B of the
specification): `F` and `G` (the gates' linear forms on `u` and on the `λ - w_grind` tree
residue bits `Δ'` of `Δ`), `W_TREE` and `W_GATE` (the output rows on the tree residue
products and on the gates), `W_CRT` (the lift of `Δ'` to `Δ`), the tree moduli and their
product `M_TREE`. The reference carries them as 1.2 MB of C headers. The model derives them
(`FAEST/Crt/`) by a port of the generator that ships in NIST's package
(`Reference_Implementation/table_generator/vole_mult_tables.py`, whose `--all` output equals
the headers token for token). The generator is part of the FAEST team's reference
implementation (github.com/faest-sign/faest-ref, MIT licence, © Sebastian Ramacher, AIT
Austrian Institute of Technology); the Lean port follows its algorithms and tie-breaking, and
this repository redistributes none of its files:

* `Poly.lean`: `F₂[x]` on natural numbers, Rabin's irreducibility test, linear maps as bit
  rows, a left inverse by Gauss–Jordan elimination;
* `Field4.lean`: `F₄` and `F₄[x]`, for the towers;
* `Bilinear.lean`: the cost search (block splits, Montgomery's five-term formula, short
  products, and an exact multiple-choice knapsack over places for the Chinese remainder
  theorem);
* `Algorithms.lean`: the algorithms of the chosen plans, the residue at each place, the `F₄`
  towers for irreducibles of degree 6 and 8;
* `Tables.lean`: the tree moduli, the places outside them, the assembled and pruned tables.

The derivation is deterministic only with the generator's tie-breaking, which the port keeps:
the first candidate found wins everywhere (strict improvement); the knapsack keeps its states
in insertion order, as a Python dictionary does; the `F₄` tuples run in `itertools.product`
order; a left inverse takes the first unused pivot row. `lake exe crt_tables` derives all eight
sets (under a second each) and checks every word against the reference's headers, the CRT lift
from the stored `W_CRT` alone, and the identity `u · (W_CRT Δ') mod p` on every basis pair,
which by bilinearity covers all inputs.

## Signing

`FAEST.sign` follows the reference's `faest_sign` (`faest_impl.c`) stage by stage; each stage
was compared with an instrumented build of the reference on the first test of `faest_128f`
before the known-answer tests were run.

* `Field.lean`: `F_{2^λ}` and `F_{2^{3λ}}` as `Assay.BinaryField` (128 and 192 bits modulo
  `x^7 + x^2 + x + 1` plus the top term, 256 bits modulo `x^10 + x^5 + x^2 + 1` plus it; the
  wide fields modulo the reference's pentanomials), and the byte embedding `byteCombine`
  with the reference's `β`, a root of the AES polynomial.
* `Hash.lean`: every oracle is SHAKE (128 for `λ = 128`) of the input and a domain byte; the
  PRG is AES-λ in counter mode (AES also for the EM sets), the tweak added to the IV's last
  32-bit word and only the first word incremented. Also the trees' layout (`k`, `τ₁`, `L`).
* `Bavc.lean`: one GGM tree of `2L - 1` nodes in heap order, with the leaves of the `τ` small
  trees interleaved (`posInTree`); leaf commitments and `h`; the opening walks the tree
  bottom-up, records the sibling of every node with exactly one marked child, and fails beyond
  `T_open` nodes (the reference's unsigned test `nh - 2τ + 1 > T_open` is mirrored, wrap
  included).
* `Vole.lean`: `convert_to_vole` per small tree, the corrections, and the CRT masks with the
  derived tables (`FAEST.ParamSet.tables`, derived once per parameter set); the rows `V_row`
  are the columns of `V` lifted by `W_CRT`. The VOLE length is `ℓ̂ = ℓ + N_mask · d_0` with
  `d_0` the depth of the first small tree, which is `k - 1` when `τ₁ = 0` (FAEST-128s and
  EM-128s).
* `UniversalHash.lean`: the VOLE hash (five Horner evaluations) and the degree-7 ZK hash.
* `Witness.lean`: the extended witness (key-schedule words, then the states after ShiftRows in
  the even rounds; the secret key and the states for the EM sets).
* `Prover.lean`: the QuickSilver prover. The reference unrolls products of polynomials in `Δ`
  by hand (a committed bit is `tag + value·Δ`, a public constant `c·Δ`); the model multiplies
  the polynomials (`FAEST.Poly`), so the coefficients agree whatever order the reference
  multiplies in, and only the degrees at which constants and key bytes enter (`Δ^7` for the
  S-box constant, `Δ^6` for a round key byte) are mirrored. Bits are wires: linear maps act on
  values and tags alike, constants on the values only.
* `Sign.lean`: the challenges, grinding (bounded at `grindFuel = 2^24` counters; the reference
  loops without a bound) and the encoding.

The executable code computes on natural numbers and byte arrays and does not call
`Assay.Vole`; the proofs below show that it computes `Assay.Vole`'s VOLE and QuickSilver's
polynomials. Signing costs from about a second (`faest_128f`, `faest_em_128f`) to about 45 s
(`faest_256s`) per signature, mostly in VCVio's AES, which the PRG calls once per leaf.

## Proofs

* `FieldAlgebra.lean`: the field of each parameter set is Assay's `field128`, `field192` or
  `field256`, whose moduli are irreducible, so `Assay.BinaryField.elem` identifies its numbers
  below `2^λ` with `GaloisField 2 λ`. The kernel checks that the reference's `β` is a root of
  the AES modulus (on Assay's structurally recursive `mulBits`; the executable `mul` uses
  `Nat.log2`, which the kernel does not reduce), so `x ↦ β` lifts to an algebra
  homomorphism `byteEmbedding` from `F_{2^8}`, and `byteCombineBits` computes it: it is
  injective and multiplicative, and `sqBits` squares the bits of a byte (all 256 bytes,
  checked by the kernel). The wide fields `F_{2^{3λ}}` of the leaf commitments are not
  identified: no proof uses them. In module files the kernel cannot unfold core's
  `Array.range`, so `byteBits` is written as a literal array.
* `VoleModel.lean`: the reference's `convert_to_vole` halves its leaf strings level by level;
  after `j` levels entry `idx` is the sum of the block of `2^j` leaves from `2^j · idx`
  (`Assay.Vole.blockSum_succ`), so row `v_j` is the sum of the leaves whose bit `j` is set,
  Assay's `voleV` with leaf `x` labelled by the bits of `x`. The verifier relabels the leaves by
  `x ↦ x ⊕ δ` and zeroes the hidden one, which gives Assay's `voleQ`
  (`Assay.Vole.voleV_xorPerm`). Bit strings are numbers with XOR, read as vectors over `ZMod 2`
  by `Assay.Vole.natBits`. Over all trees (`smallVoles`, `verifierRows`, extracted from
  `voleCommit` and `voleReconstruct` with the bytes unchanged), the verifier's row `d` of tree
  `i` is the prover's plus `u_i + c_i` where bit `Σ_{t<i} depth t + d` of `chall_3` is set,
  provided the verifier holds the prover's seeds off the hidden leaves. With consistent
  corrections (`u_i + c_i = u_0` on the first `ℓ` bits) column `x` of `Q` is column `x` of `V`
  plus `Δ'` where bit `x` of `u_0` is set, and after the CRT lift plus `W_CRT Δ'`. The reference
  lifts the columns to `λ - w_grind` bits only (`vole.c`), while `Δ = W_CRT Δ'` has `λ`; the
  derived `W_CRT` has zero rows above `λ - w_grind` for every parameter set (checked by
  `crtLiftHolds_tables`, below), so the two agree. `WordBits.lean` proves what the word-level
  helpers compute: `parity` is XOR-linear, bit `j` of `matMulTbl` is the parity of table row `j`
  on the input, `bits` lists the set bits, and `columnsOf` transposes. The masks' correlation
  is `MaskCorrelation.lean` (below).
* `VoleHashModel.lean`: `voleHash` runs Assay's Horner loop in five lanes at once (`hornerFold`), so
  in `F_{2^λ}` output `r` is `sd_r · P(s_0) + P(s_{r+1}) + x_{ℓ'+r}` with `P` the polynomial of
  the first `ℓ'` inputs, leading first: row `r` of Assay's `polyHash` (`elem_voleHash`). Assay's
  `catchesNonzero_polyHash` then bounds the keys that send a nonzero input to zero by a
  `(ℓ' - 1)/2^λ + 2^-4λ` share. The key read from `chall_1` has the 64-bit `s_4` in place of a
  field element; the bound does not use `s_1, …, s_4`, so it holds for that key space too.
* `VoleResponse.lean`: `voleReconstruct` is `bavcReconstruct` followed by `voleResponse`, the
  verifier's rows and masks from the leaf seeds (a refactor, bytes unchanged). The verifier's
  small VOLEs never read the hidden leaf's seed, so the response at a challenge depends only on
  the seeds off the hidden leaves it names (`voleResponse_congr`): a full list of leaf seeds
  commits to one response per challenge, and an opening that yields those seeds gives that
  response (`voleReconstruct_eq_some`). This is the deterministic half of the spec's extractable
  binding (Lemma 10.19); that an accepted opening yields the extracted seeds is the hash half.
* `LeafCommitBinding.lean`: FAEST's leaf commitment is `uhash · seed + x` in `F_{2^{3λ}}`
  (`leafCommit_eq`; the field is Assay's `field384`, `field576` or `field768`, proved
  irreducible). Two keys with different seeds and one commitment fix `uhash`, so for a fixed IV
  and tree at most `2^(2λ)` of the `2^(3λ)` values of `uhash` make a commitment ambiguous
  (`card_ambiguousUhash_le`, from Assay's `card_affineHash_collision_le`): the counting behind
  the spec's `Fail_uhash`. With `uhash = H0(iv)` a random oracle, that is a `2^-λ` chance per IV
  and tree.
* `BavcCorrectness.lean`: the honest opening reconstructs the commitment. The hidden paths'
  marks are closed upwards and downwards, and among the leaves they mark exactly the `τ` hidden
  leaves. Counting edges between marked nodes, the nodes the opening reveals (the unmarked
  children of marked nodes) plus twice the hidden leaves are the marked nodes plus one, so the
  opening's size check bounds them by `T_open` (`length_revealed_le`). The verifier's walk
  (`keysStep`, `bavcKeys` written as folds) marks the same nodes and reads the revealed nodes
  back block by block, the padding is zero, and the expansion recomputes every unmarked node
  (`bavcKeys_bavcOpen`); so the reconstruction gives `h` and the prover's seeds off the hidden
  leaves (`bavcReconstructWith_bavcOpen`).
* `Correctness.lean`: honest signatures verify. Grinding returns a `chall_3` that passes the
  check, opens the commitment and is the hash of the transcript with its counter
  (`grindWith_eq_some`); the signature's fields have the layout's sizes and the verifier reads
  them back (`sigFields_append`). The opening reconstructs `h` and the seeds off the hidden
  leaves, so the verifier's rows are correlated with the prover's
  (`verifierRows_rowsCorrelated`), and its `ṽ` and `ã_0` are the prover's (`honest_dHash`,
  `honest_a0`): `chall_2` and the hash of the chained transcript are the signer's
  (`verifyWith_signWith`, for any hash functions with the lengths signing uses; `verify_sign`
  and `verify_sign_keygen` with SHAKE). Like the security bounds, it assumes the tables' gate
  count `t.f.size = nMult` (Tested).
* `VoleExtraction.lean`: the extractor of the spec's Lemma 10.19 reads the seeds back through
  the known `H1` inputs (`extractedSeed`: the unique known preimage of `h`, its block `i`, the
  unique known preimage of that block, its commitment `j`, the unique seed of a `λ/8`-byte key
  with that commitment). If every input an accepted reconstruction hashes with `H1` was known
  (`bavcQueries`), `H1` has no collision among the known inputs and no commitment has two seeds,
  then the extracted seeds are the reconstructed seeds off the hidden leaves
  (`extractedSeed_eq`), so the verifier's response is the extracted response function at its
  challenge (`extractedResponse`, `extractedResponse_eq`), which depends only on what was known
  when the commitment was made. The known inputs cover an accepted reconstruction when no input
  queried later hashes into a value that was a node then: `h`, and the blocks of each known
  preimage of `h` (`bavcQueries_subset_of_late`); the random-oracle graph game bounds that. The PRG reads only the
  first `λ/8` key bytes (`prg_congr_key`), so searching keys of that size covers every key. That
  these conditions fail only with small probability is the random-oracle half (graph game for
  `H1`, `card_ambiguousUhash_le` for `H0`). In FAEST-EM the seed is the key itself, so no `H0`
  answer helps: there the extraction needs only that no commitment among the known inputs is
  ambiguous (`LeafAmbiguous`, `extractedSeed_normKey`, `extractedResponse_eq_of_not_leafAmbiguous`,
  for every set). An opened key shorter than `λ/8` bytes acts as its normalization, which the
  verifier's response cannot tell apart (`voleResponse_congr_normKey`), so the extracted seeds
  are the opened ones up to normalization.
* `VoleBinding.lean`: Lemma 10.19 with `H0` and `H1` as random oracles (VCVio's traced lazy
  oracle, `tracedOracleImpl`). The adversary commits to `(h, iv)` and then opens; the
  experiment queries `H0(iv)` and `H1(h)` at the commitment, so `uhash` and the node `h` are
  fixed then, and makes the verifier's queries at the opening. The extractor reads the `H1`
  inputs of the trace at the commitment. Each `H1` query's nodes are its input and the input's
  `τ` blocks, and its answer's node is its output (VCVio's graph game with several nodes per
  query), so no marking queries are needed for the blocks. Without a graph-game win and an
  ambiguous `H0` answer, `bavcQueries_subset_of_late` and `extractedResponse_eq` give the
  extracted response (`not_bindingBreak_of_mem_support`). The bound counts all hash queries
  `Q` for both events: `(τ + 1) Q² / 2^(2λ)` for the graph game and `Q τ / 2^λ` for `H0`,
  slightly looser than the spec's. The accepted opening must have a full-size `decom`, which
  the signature's fixed length ensures. For FAEST-EM the `H0` term is replaced, as in the spec,
  by the almost-injectivity game of the PRG (Definition 10.13, `InjectivityWin`): the named
  adversary `injectivityAdversary` runs the commitment stage and names the committed IV with
  the tweak and block of every leaf commitment that an `H1` input known then could hold. An
  ambiguity the extractor meets is among them (`injectivityWin_leafTuples`), so the bound is
  `(τ + 1) Q² / 2^(2λ)` plus that adversary's success (`prEvent_bindingBreak_le_em`). The spec
  calls the game's hardness a non-standard strengthening of collision resistance; it is not
  assumed here, only named.
* `VoleHashChallenge.lean`: the challenge bytes are in bijection with `(sd, s_0)` in the field and
  the last bytes (`challengeKeyEquiv`, from Assay's `byteStringEquivFin` and `elem_bijective`),
  the key the hash reads is that decomposition (`voleHashKey_eq`), and so the bound holds over
  uniform challenge bytes (`catchesNonzero_voleHashChallenge`). The points are independent
  (`restPoints_injective`: each of `s_1, s_2, s_3` and the 64-bit `s_4` fits in `λ` bits, where
  reading in the field is injective), so Assay's `catchesNonzero_polyHash_of_injective` gives the
  spec's Lemma 4.6 share, about `(ℓ' - 1)^5 · 2^-(4λ+64) + 2^-4λ`
  (`catchesNonzero_voleHashChallenge_points`).
* `ZkHashModel.lean`: the ZK hash's `update` is a Horner step at `s` and at the 64-bit `t` on
  each of the seven coefficients, so after the vectors `v_0, …, v_{n-1}` from `zkHashInit`,
  `finalize x1` has coefficient `d` equal to `Σ_j (r₀ s^(n-1-j) + r₁ t^(n-1-j)) · v_j[d] + x1[d]`:
  Assay's `twoPointBatch` under the key `(r₀, r₁, s, t)` (`elem_finalize_updateAll`). A
  degree-two constraint is the vector with its coefficients at degrees five and six
  (`raiseAndUpdate_eq`). The key is read from `chall_2` as the VOLE hash's last points, so it
  determines the challenge (`zkKey_injective`, from `restPoints_injective`), and Assay's
  `batchesNonzero_twoPointBatch` gives the share of challenges that cancel a nonzero vector,
  about `n · 2^-λ` (`batchesNonzero_zkBatch`).
* `ConstraintList.lean`: the constraint system is written once, generic in its sink, and its
  control flow never reads the sink's state. A map of states that commutes with taking a
  constraint commutes with the whole system (`owfConstraints_map`, by relating the two runs'
  loops in `Id`, Assay's `forIn_range_rel`), so every sink takes the list the recording sink
  keeps (`owfConstraints_eq_feed`).
* `QuickSilverCheck.lean`: the prover and the verifier hash the same constraint list on their
  own wires (`proveOwf_eq`, `verifyOwf_eq`). In the field, coefficient `d` of the prover's `ã`
  is the coefficient vectors batched by `zkBatch` plus coefficient `d` of Assay's `maskPoly` on
  the six masks with the identity rows (`elem_proveOwf`, `elem_maskCoefficients`), and the
  recomputed `ã_0` is the prover's exactly when `Σ_{i≤6} ã_i Δ^i` is the batched constraint
  values plus `Σ_{i<6} q̄_i Δ^i` (`elem_verifyOwf_eq_iff`), which on keys `q̄_i = v̄_i + ū_i Δ`
  is the mask polynomial at `Δ` (`sum_masks_eq_eval_maskPoly`). That is
  `Assay.Vole.ResponseAccepts`'s check, once each constraint value is the constraint as a
  polynomial in the keys, which the one-way function's circuit (milestone F5.2) provides
  (`SymbolicCircuit.lean`, below).
* `FiatShamirBound.lean`: Assay's `responseGames` with FAEST's VOLE hash family, ZK-hash
  batching and masks; `prEvent_nmaExperiment_faest_le` is Assay's EUF-NMA bound for them, for
  any constraints of degree at most seven and any injective key map, and `responseError_faest`
  gives the round errors: `|X|³ n₀ / 2^(8λ+64)` (about `|X|³ · 2^-4λ`, the spec's
  Lemma 10.26 with `ε_v`), `2^-λ + n (n - 1) / 2^(λ+64)` (both of the ZK hash's points
  counted, `batchesNonzero_zkBatch_exceptions`; the spec's ZK-hash term), `7 / |X|`. The constraints are FAEST's through `constraintPolys` (below), and the
  byte-level verifier's transcripts are the protocol's (`VerifierTranscript.lean`, below). Still
  to do: the random-oracle reduction from a byte-level forger, with `prEvent_bindingBreak_le`.
* `VerifierTranscript.lean`: `verifyWith` is the verifier with its hashes `H0, H1, H4, H8–H11`
  as functions (`verify` is it with SHAKE, by `rfl`), and `verifyWith_eq_true_iff` lists what it
  checks: sizes, grinding, a VOLE reconstruction at `chall_3`, and `chall_3` as the hash of the
  chained transcript. Each value the verifier feeds the ZK hash is QuickSilver's value at degree
  seven of its constraint (degree-two values times `Δ^5`, `Assay.Vole.checkValue_raise`) on the
  keys `Q_row + d Δ` (`elem_constraintValues`); the constraints, `signatureConstraints`, are the
  bit constraints `w_i (w_i + 1)` followed by the circuit's `constraintPolys`, renamed onto the
  `ℓ + 10` keys (rows, six QuickSilver masks, four hash masks). The recomputed `ṽ` is `q̃ + ũ Δ`
  read back from its bytes (`elemAt_elemsBytes`, the VOLE hash's outputs being below `2^λ`), so
  `responseAccepts_of_voleReconstructWith` reads any reconstruction as an accepting transcript of
  `Assay.Vole.ResponseAccepts`, and `verifyWith_accepts` does so for every accepted signature,
  at the raw challenge `chall_3` with the key map `rawKey` (`CrtLift.lean`).
* `CrtLift.lean`: the verifier's key `Δ = W_CRT · Δ'` (`challengeDelta`) is injective on the
  grinding-valid challenges, so FAEST's key map `deltaKey` is an injective `ι` for
  `prEvent_nmaExperiment_faest_le`, on `2^(λ - w_grind)` keys (`card_grindChallenge`). Reducing
  modulo the tree moduli (`Crt.residues`) is a left inverse of the lift: it is XOR-linear,
  since `pmod` is the remainder in `F₂[x]` (`toPoly_pmod`), and `Tables.crtLiftHolds` checks
  that it sends each column of `W_CRT` back to `e_j`. The check is proved for the derived tables
  of every parameter set (`ParamSet.crtLiftHolds_tables`), not evaluated: deciding it in the
  kernel runs out of memory even on a literal table. The proof is generic: the table code's
  long division, extended-Euclid inverse, gcd and repeated squaring are Mathlib's polynomial
  operations (`CrtEuclid.lean`), so its Rabin test accepts only irreducibles
  (`irreducible_of_isIrreducible`), and for pairwise distinct irreducible moduli each lift column
  is the CRT basis vector (`pmod_liftCol`, `Tables.crtLiftHolds_of` in `CrtLiftColumns.lean`).
  The only computation is on the tree moduli themselves (`CrtModuli.lean`): that they are
  pairwise distinct with degrees summing to `λ - w_grind`, which the kernel checks in about a
  minute on structural mirrors of the table code's loops, over the first 192 candidates of each
  degree.
* The basis identity (`CrtBasis.lean`): on the derived tables of every table set,
  `Tables.mul u Δ'` is `u · (W_CRT · Δ')` modulo the field polynomial (`Crt.deriveTables_mul`,
  in `F_{2^λ}` `elem_tables_mul`). Deciding `basisIdentityHolds` in the kernel would take hours
  per set, so the derivation is proved correct instead. The bilinear algorithms are read as
  XOR-bilinear maps fixed by their values on basis pairs (`CrtBilinear.lean`); the small
  algorithms (`CrtSmallAlgs.lean`) and the 39 tower cores of degree 6 and 8 (`CrtTowers.lean`
  and `CrtTowers/`, one per theorem) are kernel computations on basis pairs; every place
  algorithm then computes the residue of the product at its place (`eval_placeAlg`). The
  knapsack picks good places with distinct keys covering the degree (`crtSearch_spec`), so the
  residues at the tree moduli and the places determine a product of degree below their total
  (`eq_zero_of_residues`, CRT injectivity) and the assembled evaluation rows are injective
  (`rowsInjective_assembled`). Gauss–Jordan elimination then returns a left inverse
  (`testBit_combine_leftInverse` in `CrtGauss.lean`), which `buildTables` splits into tree rows
  and gate rows (`buildTables_testBit`), and pruning duplicate, zero and unused gates keeps each
  gate row's value (`parity_prune`). The tree moduli's count and degrees are a kernel computation
  (`tables_moduli_shape`). Only the gate count `t.f.size = nMult` is not proved: it is fixed by
  which gates the left inverse uses, so it needs the whole elimination evaluated, and stays a
  hypothesis of the theorems that use the masks, tested by `lake exe crt_tables`.
  For the Fiat–Shamir bound the key map is taken on all `2^λ` raw challenges: `rawKey` is a
  bijection onto `F_{2^λ}` that equals `deltaKey` on every grinding-valid challenge
  (`rawKey_eq_deltaKey`, by extending the injective partial map; both sides have `2^λ`
  elements), so the last round's error is `7 / 2^λ` and grinding costs the forger nothing it
  could use.
* The one-way function's circuit (F5.2). `ProverAlgebra.lean` reads the prover's coefficient
  arrays as polynomials in `Δ` (`Poly.toPolynomial`; `Poly.Top F e p v`: degree at most `e`, top
  coefficient the embedded `v`). `SboxAlgebra.lean` evaluates the S-box polynomials on embedded
  bytes through structural mirrors of VCVio's byte arithmetic that the kernel reduces
  (`elem_sboxValue`: the S-box polynomial is the embedded `S(x)`, checked on a basis of the
  affine map's linear part; `elem_invSboxValue_eq_iff`). `OwfCircuit.lean` reads the encryption
  constraints on bytes (`round_holds_iff`, `encConstraints_holds`, `encConstraints_sound`) and
  `KeySchedule.lean` the key schedule's (`expkeyConstraints_holds_iff`, `keySchedule_iff`: the
  witness's S-box words are those of the AES schedule of its key). `SymbolicCircuit.lean` runs the
  circuit on multivariate polynomials in the witness bits: each executable constraint is
  `Assay.Vole.checkPoly` of `constraintPolys x y j`, of degree `constraintDegree` (2 or 7)
  (`toPolynomial_owfConstraintList`). `OwfConstraints.lean` closes the link: the constraints hold
  on wires of bits exactly when every constraint polynomial vanishes there
  (`owfConstraints_holds_iff_eval`); a binary witness where they vanish holds a key `witnessKey w`
  with `owf (witnessKey w) x = y` (`owf_witnessKey`, FAEST-λ with one or two blocks and FAEST-EM);
  the bits of the extended witness of an accepted key satisfy them for `y = owf k x`
  (`satisfies_extendedBits`). Keygen's rejection of keys whose first byte has both low bits set
  is what makes the first degree-two constraint (`k_0 k_1 = 0`) hold.
* EUF-NMA of the byte-level signatures. `ByteOracle.lean` models the verifier's
  hash functions as random oracles on byte strings (`byteSpec`, outputs of the verifier's
  lengths; `H5` stays SHAKE, inside the VOLE) and runs the verifier with oracle queries
  (`verifyQ`). `ByteReduction.lean` turns a byte-level forger into a forger against the chained
  random oracle of the padded response games (`chainForger`): a router answers `H9`, `H10`,
  `H11` from the chained oracle at the protocol's messages, read back from the hash inputs, and
  every other hash itself; before an `H9` query it asks `iv`, `H0(iv)` and `H1(h)`, so that the
  commitment is fixed when `chall_1` is drawn, and the extracted response is read from the `H1`
  queries made by then (`RouterInvariant.lean` keeps the router's mirror, snapshots and chained
  cache consistent). `ByteLink.lean` shows that a forgery that verifies at the end of a routed
  run is an accepted chained proof unless the commitment's binding breaks, and `ByteNma.lean`
  bounds the rest: the routed run has the byte-level run's distribution, a binding break costs
  `VoleBinding.lean`'s bound on the router's queries, and the chained experiment is bounded by
  Assay's round-by-round theorem (`prEvent_byteNmaExperiment_le`). With the relation of the
  one-way function the solver recovers a key mapping the public key's input to its output
  (`prEvent_byteNmaExperiment_le_owf`). The binding term is first left as the probability of
  `ForgeryBindingBad` (a graph-game win on the `H1` queries, or `LeafBad`: two seeds behind one
  leaf commitment among the known `H1` inputs at the forgery's IV), which holds for all sets
  (`prEvent_byteNmaExperiment_le_of_forgery`). For FAEST-EM, whose leaf commitments are PRG
  outputs of the opened key, `LeafBad` is a win of the named adversary
  `nmaInjectivityAdversary` in the specification's almost-injectivity game (Definition 10.13):
  it runs the forger and the verifier's queries and outputs the forgery's IV with the tweak and
  block of every `H1` input (`prEvent_byteNmaExperiment_le_em`). FAEST-EM key recovery is its own
  relation, `emRelation`: from `(x, y)`, a key `k` with `E_x(k) ⊕ k = y`
  (`owfRelation_eq_emRelation`, `prEvent_byteNmaExperiment_le_em_owf`).
* EUF-CMA of the byte-level signatures, under an assumption. `ByteSign.lean` signs with the
  hashes as random oracles (`byteSigAlg`, with `H3` a random oracle and fresh randomness `ρ`).
  `ByteSalt.lean` makes `H3` private to each signature (Assay's fresh-salt hop), and
  `ByteProgram.lean` with `ByteProgramGame.lean` samples the challenge answers and writes them
  over the cache (Assay's signer hop: each `chall_1`, `chall_2`, `chall_3` point is fresh except
  with a cost per cached challenge entry). `ByteSimulator.lean` is the simulator from the public
  key: it commits to a GGM tree from a fresh root key, grinds with uniform `chall_3` values,
  draws the corrections, `d` and `ã_1 … ã_6` uniformly, asks `chall_1` and `chall_2` at the
  verifier's points and programs each `chall_3`. The step from the programming signer to the
  simulator is assumed (`SimulatesSigner`, for the given forger): it is the zero-knowledge step
  of the specification's Theorem 10.42 (hiding of the VOLE commitment through the PRG, the
  masked responses uniform) and is not proved here. Toward that step, `ByteGrind.lean` shows
  that the programming signer may draw its grinding challenges first: whether a `chall_3` is
  accepted depends on `chall_3` alone (the grinding check and the opening's node count), so
  programmed grinding is fresh draws until one is accepted, independent of the commitment, and
  swaps to the front in distribution (`signerOn_progSignImpl_evalDistEq`). Then the GGM tree:
  `GgmView.lean` writes it as Assay's keyed tree, extended by one level below the leaves (a leaf's
  seed keys a child that expands it into the bytes of the small VOLEs), with the hidden paths and
  the hidden seeds marked; `GgmSigner.lean` shows that the signer reads the tree only through the
  view (the opening reads no node on a hidden path, `GgmOpening.lean`), so the programming signer
  samples the real view (`grindFirstSigner_evalDistEq`), and Assay's keyed-tree hybrid replaces it
  depth by depth by uniform strings at the PRG's multi-key challenge advantages
  (`signerGame_grindFirstSigner_le`). Past the tree's depth, the root's high bits and the hidden
  seeds' expansions are uniform, and the hidden leaves' commitments are hashes of uniform strings.
  `ByteOverlay.lean` reduces the simulator's game to byte-level EUF-NMA with Assay's overlay forger: a verification that asks a programmed
  `chall_3` point has a chain `pk ‖ msg → μ → chall_1 → chall_2` to it from the forged message,
  and the simulator's point has one from a signed message, so two distinct inputs among the
  `μ`, `chall_1`, `chall_2` queries have equal answers (`(qH + 3N + 3)² · collisionCost`).
  `ByteUnforgeable.lean` chains the hops (`unforgeableAdvantage_le_byteNma`) and then the
  EUF-NMA bound, for a relation generator with the scheme's public keys
  (`unforgeableAdvantage_le_owf`).
* EUF-CMA with `H5` a random oracle, without the simulator assumption. The specification's
  proof models the gate hash `H5` as a random oracle, and so does `RomUnforgeable.lean`.
  `H5Oracle.lean` makes `H5` an oracle on its inputs `iv ‖ e ‖ point` and answers it by a world;
  the prover hashes the two points `L_e` and `L_e ⊕ u'` of each gate, the verifier its key `K_e`.
  The signer reads `L_e` through the secret key's encoding, so, averaged over a uniform table, the
  game is VCVio's real derivation game, which Assay's overlap lemma takes to the ideal one
  (`prEvent_treeSigner_table_le_ideal`, `H5Judge.lean`), and the ideal game to fresh derivations
  up to a repeat, which needs an IV collision (`IvCollision.lean`). In the fresh game the swap of
  one signature is a distributional identity up to `2 · 2^-λ`: the dummy-witness signer signs
  with the zero witness `w0` and the verifier's `ã_0` (`VerifierA0.lean`), and the shift that
  turns its view into the real one is built at given challenges (`SwapConstruction.lean`) from
  moving a hidden leaf's expansion (`LeafShift.lean`), the small VOLEs' `u` (`MaskShift.lean`),
  a mask preimage modulo `M_TREE` (`MaskPreimage.lean`), the linearity of the VOLE hash
  (`MaskEntry.lean`) and an override of the gate hash at `L_e ⊕ u'` (`GateShift.lean`). Each of
  these keeps the hybrid view's law (`ViewShift.lean`, Assay's keyed-tree shift), so one
  signature moves within the probability that `u_λ` is `0` or `L` (`SignatureSwap.lean`); the
  honest transcript (`HonestTranscript.lean`, on the masks' correlation in `MaskCorrelation.lean`
  and the CRT product in `CrtProduct.lean`) makes the real side well-defined. Summed over the
  signatures (`DummyWorld.lean`), the game becomes that of the key-free signer, which reads no
  secret: its judge is a chosen-message game over a uniform table (`KeyFreeTable.lean`), an
  overlap of a derived input with a key-encoding query is a key recovery (`KeyRecovery.lean`),
  and with honest `chall_1`, `chall_2` queries it is the programming signer of a simulator
  (`KeyFreeHonest.lean`, `KeyFreeSim.lean`), which the overlay reduction takes to EUF-NMA.
  `prEvent_h5CmaExperiment_le` chains these with the grinding-first and GGM-tree hybrids: two
  named key-recovery solvers, the PRG's multi-key challenge advantages of named reductions, and
  statistical terms (given the tables' gate count, which `lake exe crt_tables` tests; the lift
  check, the basis identity and the tree moduli's degrees are proved). For FAEST-EM a leaf's key is its seed
  (no `H0` split), so the tree's view shows a hidden leaf's commitment and VOLE expansion
  together; the chain above runs unchanged on all sets, and `prEvent_h5CmaExperiment_le_em` closes it with the EM no-message
  bound: the solvers recover a key with `E_x(k) ⊕ k = y`, and the binding term adds the success
  of the named adversary `h5InjectivityAdversary` in the PRG's almost-injectivity game.

## Verification

`FAEST.verify` follows the reference's `faest_verify`. `bavcReconstruct` marks the hidden
leaves, takes the unmarked siblings from the opening bottom-up (rejecting an opening that runs
out of nodes or has nonzero padding), expands every other unmarked node (`bavcKeys`) and
recomputes `h` from the leaves (`treeComs`, `treeSeeds`). The leaf stage reads the hidden leaf
of tree `i` as `j = hidden[i]` instead of the reference's marks; the two agree on every
challenge, since the marks at leaf positions are exactly the hidden leaves (`posInTree` is
injective and the ancestors are inner nodes). The hashes are arguments of
`bavcReconstructWith`, so the random-oracle model can use them as oracles. It expands each
leaf once (`treeLeaves`) and reads the commitments and seeds from it; the proofs use the two
readings `treeComs` and `treeSeeds` (`bavcReconstructWith_eq`).
`voleReconstruct` rebuilds `Q` from the known leaves (the hidden leaf's expansion taken as
zero, the leaves reindexed by `j ⊕ Δ_i`), applies the corrections where `Δ`'s bits are set and
recomputes the masks `q̄` with the gates' `γ_e` read off `Δ'`.

The reference's verifier evaluates on the keys the same constraint expressions whose
coefficients the prover hashes (degree-2 constraints times `Δ^5`). The model writes the
constraint system once, generic in where each constraint goes (`FAEST.ConstraintSink`): the
prover hashes the coefficients, the verifier hashes the value at `Δ` of the same polynomial,
built from the wires whose tags are `Q`'s rows and whose values are the bits of `d` (a key is
`q + d·Δ`). Verification costs about as much as signing.

## Known-answer tests

The KATs come from NIST's round-3 package, pinned by hash in `scripts/fetch_kat.sh`, not
from the reference repository (which does not carry them). `scripts/KnownAnswerTests.lean`
runs Assay's runner. CI runs key generation on all 1,200 tests (about 3 s), and signing and
verification on the first test of each parameter set; this also checks every file's layout,
the key and signature lengths and the harness seeds and messages. The seventeen rejection cases
(the runner's six generic ones and eleven FAEST ones in `scripts/KnownAnswerTests.lean`: a
flipped bit of the OWF output and of every signature field, a changed last byte of the
opening, the next counter) run in CI on `faest_128f` and `faest_em_128f`, the fastest sets,
and were run locally on the first test of every set. It runs `lake exe crt_tables` first. All 1,200 signed
messages and all 1,200 verifications were checked locally (in parallel chunks with `KAT_FILES`, `KAT_FIRST` and
`KAT_SIGN_TESTS`, about 2 h on four cores).

## Differential tests

`lake exe diff` (`scripts/Differential.lean`) compares the model with the reference
implementation itself on fresh inputs, through Assay's differential runner
(`Assay.Kat.Differential`). Each case draws a new seed and a message of 0 bytes, of up to 64
bytes or of up to `DIFF_MAX_MLEN` bytes. Keys and signed messages must be byte-equal, and
verification must give the reference's verdict on the honest signature, on the rejection
cases and on random modifications of the signature, the message and the public key.
`scripts/build_reference.sh` unpacks the reference from the same NIST package as the KATs
and builds Assay's driver of the NIST API with each parameter set's sources and NIST
generator, under AddressSanitizer and UBSan. UBSan's alignment check is off, because the
Keccak code (XKCP's `opt64`) deliberately loads 64-bit lanes from unaligned addresses, which
x86-64 allows. CI runs two cases of `faest_128f` and `faest_em_128f`. Locally, one case of each
of the twelve sets, with four random modifications, agreed: keys, signatures and 256 verdicts,
with no sanitizer report (about 40 minutes on one core).

## Specification quirks

| Where | Document says | Reference does | The model follows |
|-------|---------------|----------------|-------------------|
