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

## Known-answer tests

The KATs come from NIST's round-3 package, pinned by hash in `scripts/fetch_kat.sh`, not
from the reference repository (which does not carry them). `scripts/KnownAnswerTests.lean`
runs Assay's runner; until key generation lands, CI runs it with every test count at zero,
which checks the files' layout, the key and signature lengths and the harness seeds and
messages of all 1,200 tests.

## Specification quirks

| Where | Document says | Reference does | The model follows |
|-------|---------------|----------------|-------------------|
