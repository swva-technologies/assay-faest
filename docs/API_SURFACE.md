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
| `FAEST.size_xorBytes`, `FAEST.size_owf` | `FAEST/Owf.lean` | Proved |
| `FAEST.keygen` | `FAEST/KeyGen.lean` | Tested (all 1,200 KAT key pairs) |
| `FAEST.keyAccepted_drawKey`, `FAEST.size_keysOf` | `FAEST/KeyGen.lean` | Proved |
