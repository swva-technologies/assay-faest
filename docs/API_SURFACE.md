# API surface

Headline declarations of `FAEST` and their status: **Proved** (no hypotheses beyond the
explicit arguments), **Proved under assumption** (a named hypothesis), **Statement only**
(never cited as a result), **Tested** (executable, checked by the known-answer tests, not a
theorem). A pull request that changes a headline statement updates this table and
`scripts/HeadlineStatements.lean` in the same diff.

| Declaration | Module | Status |
|-------------|--------|--------|
| `FAEST.ParamSet`, `allParamSets` | `FAEST/Parameters.lean` | Data |
| `FAEST.ell_eq_table` | `FAEST/Parameters.lean` | Proved |
| `FAEST.sizes_eq_table` | `FAEST/Parameters.lean` | Proved |
| `FAEST.owf_eq_reference` | `FAEST/Parameters.lean` | Proved |
| `FAEST.constraints_eq_table` | `FAEST/Parameters.lean` | Proved |
| KAT layout (file names, key and signature lengths, harness seeds and messages) | `scripts/KnownAnswerTests.lean` | Tested |
| `FAEST.owf` | `FAEST/Owf.lean` | Tested (all 1,200 KAT public keys) |
| `FAEST.size_owfEm`, `FAEST.size_owf` | `FAEST/Owf.lean` | Proved |
| `FAEST.keygen` | `FAEST/KeyGen.lean` | Tested (all 1,200 KAT key pairs) |
| `FAEST.KatScheme.scheme`, `schemes`, `rejectionCases` (each parameter set as an `Assay.Kat.SignatureScheme`) | `FAEST/KatScheme.lean` | Interface; run by the known-answer and differential tests |
| Agreement with the reference implementation on fresh inputs: keys, signed messages, and verdicts on honest and modified signatures, the reference built under AddressSanitizer and UBSan (`lake exe diff`, Assay's `Assay.Kat.Differential`) | `scripts/Differential.lean` | Tested |
| `FAEST.keyAccepted_drawKey`, `FAEST.size_keysOf` | `FAEST/KeyGen.lean` | Proved |
| `FAEST.Crt.deriveTables` | `FAEST/Crt/Tables.lean` | Tested (all eight table sets equal the reference's headers, `lake exe crt_tables`) |
| `FAEST.Crt.Tables.basisIdentityHolds`, `Tables.crtLiftHolds` | `FAEST/Crt/Tables.lean` | Tested (true for all eight derived table sets; false on altered tables) |
| `FAEST.Crt.buildAlgs` | `FAEST/Crt/Algorithms.lean` | Tested (through the tables) |
| `FAEST.Crt.tableSpecOf_isSome`, `FAEST.Crt.treeSpec_covers` | `FAEST/Crt/Tables.lean` | Proved |
| `FAEST.ParamSet.field`, `wideField`, `byteCombine`, `sqBits` | `FAEST/Field.lean` | Tested (through the signatures) |
| `FAEST.irreducible_field`, `FAEST.nonempty_algEquiv_galoisField` (the field of every parameter set is `GaloisField 2 λ`) | `FAEST/FieldAlgebra.lean` | Proved |
| `FAEST.aeval_betaRoot` (`β` is a root of the AES modulus), `FAEST.byteEmbedding`, `FAEST.elem_byteCombineBits` (`byteCombineBits` is the embedding of `F_{2^8}` sending `x` to `β`), `FAEST.byteCombineBits_injective`, `FAEST.elem_byteCombineBits_mul`, `FAEST.elem_byteCombineSq` | `FAEST/FieldAlgebra.lean` | Proved |
| `FAEST.ParamSet.hash`, `FAEST.ParamSet.prg` | `FAEST/Hash.lean` | Tested (through the signatures) |
| `FAEST.ParamSet.bavcCommit`, `bavcOpen`, `bavcReconstruct` (`bavcKeys`, then `bavcReconstructWith` with the SHAKE hashes, each leaf expanded once by `treeLeaves`) | `FAEST/Bavc.lean` | Tested (through the signatures) |
| `FAEST.ParamSet.convertToVole`, `smallVoles`, `verifierRows`, `liftColumns`, `voleCommit`, `voleResponse`, `voleReconstruct` | `FAEST/Vole.lean` | Tested (through the signatures) |
| `FAEST.convertToVole_prover`, `FAEST.convertToVole_verifier` (each small VOLE is `Assay.Vole`'s VOLE of its leaf strings, leaf `x` labelled by the bits of `x`), `FAEST.convertToVole_correlation`, `FAEST.verifierRows_correlation`, `FAEST.verifierRows_decodeChallenge` (with the prover's seeds off the hidden leaves, the verifier's row is the prover's plus `u_i + c_i` where `chall_3`'s bit is set), `FAEST.columnsOf_verifierRows`, `FAEST.liftColumns_verifierRows` (with consistent corrections, `Q = V + u ⊗ Δ'` on the columns and `Q = V + u · W_CRT Δ'` after the lift) | `FAEST/VoleModel.lean` | Proved |
| `FAEST.parity_xor`, `FAEST.testBit_matMulTbl`, `FAEST.matMulTbl_xor`, `FAEST.mem_bits`, `FAEST.columnsOf_spec` (the word-level helpers compute parity, the table product, the set bits and the column transpose) | `FAEST/WordBits.lean` | Proved |
| `FAEST.ParamSet.voleHash`, `FAEST.ZkHash` | `FAEST/UniversalHash.lean` | Tested (through the signatures) |
| `FAEST.voleHash_eq` (the VOLE hash is `Assay.BinaryField.hornerFold` in five lanes, then the row combination), `FAEST.elem_voleHash` (each output element of the VOLE hash on `ℓ' + 4 ≥ 5` inputs is row `r` of `Assay.Vole.polyHash` under `voleHashKey`) | `FAEST/VoleHashModel.lean` | Proved |
| `FAEST.ParamSet.challengeKeyEquiv` (the `8 · (λ/8) + 8` challenge bytes are `(sd_0..sd_3, s_0)` in `F_{2^λ}` and the last `3 · (λ/8) + 8` bytes), `FAEST.voleHashKey_eq` (the hash's key is that decomposition), `FAEST.catchesNonzero_voleHashChallenge` (over all challenges, a nonzero input on `N + 4` elements goes to zero for at most `(N - 1) · 2^(4λ) · R + 2^λ · R` of the `2^(5λ) · R` challenges, `R` the strings of the last bytes: a `(N - 1)/2^λ + 2^-4λ` share), `FAEST.restPoints_injective` (different last bytes give different points `s_1..s_4`), `FAEST.catchesNonzero_voleHashChallenge_points` (with the points' randomness, at most `(N - 1) · 2^(4λ) · (N - 1)^4 + 2^λ · R`: about a `(N - 1)^5 · 2^-(4λ+64) + 2^-4λ` share, spec Lemma 4.6) | `FAEST/VoleHashChallenge.lean` | Proved |
| `FAEST.ZkHash.raiseAndUpdate_eq` (a degree-two constraint is hashed as its coefficients at degrees five and six), `FAEST.elem_finalize_updateAll` (from `zkHashInit`, coefficient `d` of the ZK hash after the vectors `v_j` is `Σ_j γ_j · v_j[d] + x1[d]`, `γ = zkBatch` = `Assay.Vole.twoPointBatch` under the key `(r₀, r₁, s, t)` read from `chall_2`), `FAEST.zkKey_injective`, `FAEST.batchesNonzero_zkBatch` (a nonzero vector of `n` coefficients is cancelled by at most `(n - 1) · 2^(2λ+64) + 2^(2λ+64)` of the `2^(3λ+64)` challenges `chall_2`, about an `n · 2^-λ` share) | `FAEST/ZkHashModel.lean` | Proved |
| `FAEST.convertToVole_bot_congr`, `treeRows_congr`, `verifierRows_congr`, `voleResponse_congr` (the verifier's rows and masks at a challenge depend only on the seeds off the hidden leaves it names), `voleReconstructWith_eq_some`, `voleReconstruct_eq_some` (the reconstruction, with any hashes, is the opening's commitment, `Δ = W_CRT · Δ'`, and the response of any seeds that agree with the opening's off the hidden leaves: the deterministic half of the spec's Lemma 10.19) | `FAEST/VoleResponse.lean` | Proved |
| `FAEST.size_prg` (the PRG returns the requested length), `wideField_cases`, `irreducible_wideField` (`F_{2^{3λ}}` is Assay's `field384`, `field576` or `field768`, a field), `leafCommit_eq` (the leaf commitment is `uhash · seed + x` on the key's expansion), `card_ambiguousUhash_le` (for a fixed IV and tree, at most `2^(2λ)` of the `2^(3λ)` values of `uhash` let two keys with different seeds share a commitment: the spec's `Fail_uhash`, Lemma 10.19) | `FAEST/LeafCommitBinding.lean` | Proved |
| `FAEST.ParamSet.prg_congr_key` (the PRG reads only the first `λ/8` key bytes), `getElem!_treeSeeds` (the reconstruction's seed of each leaf), `bavcReconstructWith_eq` (expanding each leaf once gives the trees' commitments and seeds), `extractedSeed_eq` (if every `H1` input of an accepted reconstruction was known, `H1` has no known collision and no leaf commitment has two seeds, the extractor's seeds are the reconstructed seeds off the hidden leaves), `extractedResponse_eq` (then the accepted reconstruction is the extracted response at its challenge), `bavcQueries_subset_of_late` (if no input queried after the commitment hashes into a node of that time, every input of an accepted reconstruction was known): the deterministic part of the spec's Lemma 10.19, FAEST sets | `FAEST/VoleExtraction.lean` | Proved |
| `FAEST.BindingAdversary.experiment` (commit to `(h, iv)`, then open; `H0`, `H1` lazily sampled random oracles with a trace of the queries; `H0(iv)` and `H1(h)` queried at the commitment), `FAEST.ParamSet.BindingBreak` (an accepted opening, reconstructing `h` with a full-size `decom`, whose response is not the extracted response from the `H1` inputs of the commitment's time), `not_bindingBreak_of_mem_support` (no break without a graph-game win on the `H1` queries, with each input's blocks as nodes, or an `H0` answer that makes a leaf commitment ambiguous), `prEvent_bindingBreak_le` (with `qc` hash queries to commit and `qo` to open, `Q = qc + qo + τ + 4`, a break has probability at most `(τ + 1) Q² / 2^(2λ) + Q τ / 2^λ`): the spec's Lemma 10.19 in the random-oracle model, FAEST sets (bound slightly looser than the spec's `(Q1 + QC)²/2^(2λ) + τ(Q0 + QC)/2^λ`) | `FAEST/VoleBinding.lean` | Proved |
| `FAEST.ParamSet.extendWitness` | `FAEST/Witness.lean` | Tested (through the signatures) |
| `FAEST.ParamSet.proveOwf` | `FAEST/Prover.lean` | Tested (through the signatures) |
| `FAEST.sign` | `FAEST/Sign.lean` | Tested (all 1,200 KAT signed messages) |
| `FAEST.verify`, `FAEST.ParamSet.verifyOwf` | `FAEST/Verify.lean` | Tested (all 1,200 KAT signatures accepted; rejection cases refused) |
