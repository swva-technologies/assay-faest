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
the headers token for token):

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

## Known-answer tests

The KATs come from NIST's round-3 package, pinned by hash in `scripts/fetch_kat.sh`, not
from the reference repository (which does not carry them). `scripts/KnownAnswerTests.lean`
runs Assay's runner. Until signing lands, CI runs key generation on all 1,200 tests (about
3 s) with the signing, verification and rejection counts at zero, which also checks every
file's layout, the key and signature lengths and the harness seeds and messages. It runs
`lake exe crt_tables` first.

## Specification quirks

| Where | Document says | Reference does | The model follows |
|-------|---------------|----------------|-------------------|
