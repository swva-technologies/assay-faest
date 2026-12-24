/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Crt.Field4

/-!
# Bilinear multiplication algorithms over `F₂`

The constructions of Appendix B.3 of the specification, as the reference's table generator
`vole_mult_tables.py` builds them. A bilinear algorithm (`Alg`) has gates, each a pair of
linear forms on the two inputs whose values are multiplied, and output rows, each a mask over
the gates. The gate counts are found by a dynamic programme over

* the base case and block splits (Karatsuba–Toom) for full products,
* Montgomery's 13-multiplication formula for five terms,
* the Chinese remainder theorem over small places (`x^e`, `(x + 1)^e`, the place at
  infinity, powers of `x² + x + 1`, distinct irreducibles), as an exact multiple-choice
  knapsack (`crtSearch`),
* the `F₄` towers for irreducibles of degree 6 and 8 (15 and 24 gates),
* short products modulo `x^n`.

Ties are broken exactly as in the generator: the first candidate found wins, and the
knapsack keeps its states in insertion order (a Python dictionary).

## Main definitions

* `FAEST.Crt.Alg` — a bilinear algorithm.
* `FAEST.Crt.CostTables`, `costTables` — gate counts and plans for full and short products.
* `FAEST.Crt.crtSearch` — the knapsack over places.
* `FAEST.Crt.Algs`, `buildAlgs`, `placeAlg` — the algorithms themselves.
-/

@[expose] public section

namespace FAEST.Crt

/-- A bilinear algorithm from an `na`- and an `nb`-coefficient input: gate `l` multiplies the
linear forms `gates[l]` (masks over the two inputs), and output `q` is the exclusive or of the
gates in `outputs[q]`. -/
structure Alg where
  /-- Width of the left input. -/
  na : Nat
  /-- Width of the right input. -/
  nb : Nat
  /-- The gates: a linear form on each input. -/
  gates : Array (Nat × Nat)
  /-- The output rows, as masks over the gates. -/
  outputs : Array Nat
  deriving Inhabited

/-- Compose an algorithm's gates with linear maps into its inputs (rows `ar`, `br`). -/
def precompose (alg : Alg) (ar br : Array Nat) (na nb : Nat) : Alg :=
  ⟨na, nb, alg.gates.map fun (fa, fb) => (combine fa ar, combine fb br), alg.outputs⟩

/-- Evaluate an algorithm on two inputs. -/
def Alg.eval (alg : Alg) (a b : Nat) : Nat :=
  let gm := (List.range alg.gates.size).foldl (fun gm i =>
    let (fa, fb) := alg.gates[i]!
    if parity (fa &&& a) && parity (fb &&& b) then gm ||| (1 <<< i) else gm) 0
  (List.range alg.outputs.size).foldl (fun out q =>
    if parity (alg.outputs[q]! &&& gm) then out ||| (1 <<< q) else out) 0

/-- Montgomery's five-term formula: 13 products of sums of input coefficients. -/
def mont5Alg : Alg :=
  let gates : Array Nat := #[0b11111, 0b11101, 0b10111, 0b11011, 0b01101, 0b10110, 0b11000,
    0b00011, 0b10001, 0b10000, 0b01000, 0b00010, 0b00001]
  let w : Array (List Nat) := #[[12], [7, 11, 12], [2, 5, 7, 8, 9, 12], [0, 1, 3, 6, 8, 9],
    [0, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 3, 7, 8, 12], [1, 4, 6, 8, 9, 12], [6, 9, 10], [9]]
  ⟨5, 5, gates.map fun m => (m, m), w.map fun row => row.foldl (fun acc g => acc ||| 1 <<< g) 0⟩

/-! ## Places and the cost search -/

/-- The kind of a place: the place at infinity, a linear place (`x` or `x + 1`), or an
irreducible of degree at least 2. -/
inductive PlaceKind
  | inf
  | lin
  | irr
  deriving DecidableEq, Inhabited, Repr

/-- A place with its multiplicity: `poly ^ e` (for `inf`, `poly` is unused). -/
structure Pick where
  /-- The kind of place. -/
  kind : PlaceKind
  /-- The polynomial (`0b10` for `x`, `0b11` for `x + 1`). -/
  poly : Nat
  /-- The multiplicity. -/
  e : Nat
  deriving DecidableEq, Inhabited, Repr

/-- The plan of a full product. -/
inductive FullPlan
  | base
  | mont5
  | split (s m : Nat)
  | crt (picks : List Pick)
  deriving DecidableEq, Inhabited

/-- The plan of a short product (modulo `x^n`). -/
inductive ShortPlan
  | base
  | full
  | shortSplit (m : Nat)
  deriving DecidableEq, Inhabited

/-- Gate counts of the `F₄` tower constructions, by field degree. -/
def towerCost (d : Nat) : Option Nat :=
  if d = 6 then some 15 else if d = 8 then some 24 else none

/-- The gate cost of a place, given the costs of full and short products. -/
def placeGateCost (full short : Nat → Nat) (pk : Pick) : Nat :=
  match pk.kind with
  | .inf | .lin => short pk.e
  | .irr =>
    let d := pdeg pk.poly
    match towerCost d with
    | some t => if pk.e = 1 then min t (full d) else full (d * pk.e)
    | none => full (d * pk.e)

/-- One option of the knapsack: a degree, a cost and the places it picks. -/
abbrev KnapOption := Nat × Nat × List Pick

/-- The exact multiple-choice knapsack over places: at most one option per group, total degree
at least `target` (capped at `target`), least total cost; ties keep the first state found,
with the states in insertion order. -/
def crtSearch (full short : Nat → Nat) (target maxeLin capIrr : Nat)
    (pools : List (Nat × Array Nat)) : Option (Nat × List Pick) := Id.run do
  let mut groups : Array (List KnapOption) := #[]
  for (kind, poly) in [(PlaceKind.inf, 0), (PlaceKind.lin, 0b10), (PlaceKind.lin, 0b11)] do
    let opts := (List.range maxeLin).map fun i =>
      ((i + 1 : Nat), short (i + 1), [Pick.mk kind poly (i + 1)])
    if !opts.isEmpty then groups := groups.push opts
  for (d, pool) in pools do
    if pool.size != 0 then
      if d = 2 then
        let p := pool[0]!
        let opts := ((List.range (capIrr + 1)).filter fun e => 1 ≤ e ∧ d * e ≤ capIrr).map
          fun e => (d * e, placeGateCost full short ⟨.irr, p, e⟩, [Pick.mk .irr p e])
        if !opts.isEmpty then groups := groups.push opts
      else
        let per := placeGateCost full short ⟨.irr, pool[0]!, 1⟩
        let maxt := min pool.size (target / d + 1)
        let opts := (List.range maxt).map fun i =>
          ((i + 1) * d, (i + 1) * per,
            (List.range (i + 1)).map fun j => Pick.mk .irr pool[j]! 1)
        if !opts.isEmpty then groups := groups.push opts
  let mut dp : Array (Nat × Nat × List Pick) := #[(0, 0, [])]
  for opts in groups do
    let mut ndp := dp
    for (deg0, c0, pk0) in dp do
      for (dd, cc, pks) in opts do
        let nd := min (deg0 + dd) target
        let nc := c0 + cc
        match ndp.findIdx? (·.1 == nd) with
        | none => ndp := ndp.push (nd, nc, pk0 ++ pks)
        | some idx => if nc < ndp[idx]!.2.1 then ndp := ndp.set! idx (nd, nc, pk0 ++ pks)
    dp := ndp
  return (dp.find? (·.1 == target)).map fun s => (s.2.1, s.2.2)

/-- Gate counts and plans of full and short products of `n`-coefficient polynomials, for
`n ≤ bound` (index `n`; index 0 is unused). -/
structure CostTables where
  /-- Cost and plan of the full product. -/
  full : Array (Nat × FullPlan)
  /-- Cost and plan of the short product. -/
  short : Array (Nat × ShortPlan)
  deriving DecidableEq, Inhabited

/-- The cost of a full product, read from the tables. -/
def CostTables.fullCost (t : CostTables) (n : Nat) : Nat := t.full[n]!.1

/-- The cost of a short product, read from the tables. -/
def CostTables.shortCost (t : CostTables) (n : Nat) : Nat := t.short[n]!.1

/-- One step of the cost tables: appends the full and the short product of size `n` to `t`,
which holds the sizes below `n`. The CRT places of degree `d` are drawn from `irr d`, the
irreducibles of degree `d`. -/
def costStep (irr : Nat → Array Nat) (t : CostTables) (n : Nat) : CostTables := Id.run do
  let mut t := t
  let full := t.fullCost
  let short := t.shortCost
  let mut best : Option (Nat × FullPlan) := if n = 1 then some (1, .base)
    else if n = 5 then some (13, .mont5) else none
  if n ≠ 1 then
    for s in [2:n] do
      let m := (n + s - 1) / s
      let c := full s * full m
      if best.all (c < ·.1) then best := some (c, .split s m)
    let pools := (List.range n).filterMap fun d =>
      if 2 ≤ d then some (d, irr d) else none
    match crtSearch full short (2 * n - 1) (n - 1) (n - 1) pools with
    | some (c, picks) => if best.all (c < ·.1) then best := some (c, .crt picks)
    | none => pure ()
  t := { t with full := t.full.push (best.getD (0, .base)) }
  let full := t.fullCost
  let mut sbest : Nat × ShortPlan := if n = 1 then (1, .base) else (full n, .full)
  if n ≠ 1 then
    for m in [(n + 1) / 2:n] do
      let c := full m + 2 * short (n - m)
      if c < sbest.1 then sbest := (c, .shortSplit m)
  return { t with short := t.short.push sbest }

/-- The cost tables up to `bound`, computed bottom-up (`costStep` for `n = 1, …, bound`): the
full product of size `n` uses products of smaller sizes, the short product of size `n` the full
one of size `n`. The CRT places of degree `d` are drawn from `irr d` (see `costTables`). -/
def costTablesWith (irr : Nat → Array Nat) (bound : Nat) : CostTables :=
  (List.range' 1 bound).foldl (costStep irr) ⟨#[(0, .base)], #[(0, .base)]⟩

/-- The cost tables up to `bound`, with the CRT places drawn from `irreduciblesOfDegree`. -/
def costTables (bound : Nat) : CostTables := costTablesWith irreduciblesOfDegree bound

end FAEST.Crt
