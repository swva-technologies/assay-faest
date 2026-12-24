/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Crt.Bilinear

/-!
# The bilinear algorithms of the table generator

The algorithms behind the plans of `FAEST.Crt.costTables`, built bottom-up as the reference's
table generator `vole_mult_tables.py` builds them (Appendix B.3 of the specification):

* full products: the base case, Montgomery's five-term formula, block splits (the outer
  algorithm's gates applied to blocks, each block product by the inner algorithm), and the
  Chinese remainder theorem over places, interpolated by a left inverse of the evaluation map;
* short products modulo `x^n`: the full product truncated, or the split `A₀B₀ + x^m (A₀B₁ +
  A₁B₀)` with `2 m ≥ n`;
* the residue of a product at a place (`placeAlg`): the top coefficients at infinity, the
  substitution `y = x + 1` for `(x + 1)^e`, the reduced full product for an irreducible power,
  and the `F₄` towers for irreducibles of degree 6 and 8 (`towerPlaceAlg`).

## Main definitions

* `FAEST.Crt.f4FullProductAlg` — the full product over `F₄` by evaluation at the places of
  `P¹(F₄)` (and one quadratic place for four terms).
* `FAEST.Crt.towerPlaceAlg` — the product in `F₂[y]/(q)` through `F₄[x]/(Q)`.
* `FAEST.Crt.Algs`, `FAEST.Crt.placeAlg`, `FAEST.Crt.buildAlgs`.
-/

@[expose] public section

namespace FAEST.Crt

/-! ## Towers over `F₄` -/

/-- The full product of two `m`-term polynomials over `F₄` (`m ∈ {2, 3, 4}`): the linear forms
of the `F₄` multiplications (the same on both inputs), and the `(2m - 1) × gates` matrix over
`F₄` that recombines their values into the product's coefficients. -/
def f4FullProductAlg (m : Nat) : Array (Array Nat) × Array (Array Nat) := Id.run do
  let mut gates4 : Array (Array Nat) := #[]
  let mut ev : Array (Array Nat) := #[]
  let mut r4 : Array (List (Nat × Nat)) := #[]
  let npts := if m = 2 then 2 else 4
  for t in [0:npts] do
    r4 := r4.push [(gates4.size, 1)]
    gates4 := gates4.push ((Array.range m).map fun j => f4pow t j)
    ev := ev.push ((Array.range (2 * m - 1)).map fun j => f4pow t j)
  r4 := r4.push [(gates4.size, 1)]
  gates4 := gates4.push (Array.replicate (m - 1) 0 |>.push 1)
  ev := ev.push ((Array.range (2 * m - 1)).map fun j => if j = 2 * m - 2 then 1 else 0)
  if m = 4 then
    let q2 := (f4Irreducibles 2).head!
    let beta := q2[0]!
    let alpha := q2[1]!
    let colsIn := f4XPowCols q2 m
    let r0 := colsIn.map (·[0]!)
    let r1 := colsIn.map (·[1]!)
    let ga := gates4.size
    gates4 := gates4 ++ #[r0, r1, (r0.zip r1).map fun (a, b) => a ^^^ b]
    let colsOut := f4XPowCols q2 (2 * m - 1)
    ev := ev.push (colsOut.map (·[0]!)) |>.push (colsOut.map (·[1]!))
    -- Karatsuba in `F₄[x]/(Q₂)`, then `x² = α x + β`.
    r4 := r4.push [(ga, 1), (ga + 1, beta)]
    r4 := r4.push [(ga, 1), (ga + 1, 1 ^^^ alpha), (ga + 2, 1)]
  let inv := f4MatInv ev
  let ng := gates4.size
  let mut w4 : Array (Array Nat) := Array.replicate (2 * m - 1) (Array.replicate ng 0)
  for k in [0:2 * m - 1] do
    for j in [0:r4.size] do
      let c := inv[k]![j]!
      if c != 0 then
        for (g, coeff) in r4[j]! do
          w4 := w4.set! k (w4[k]!.set! g (w4[k]![g]! ^^^ f4mul c coeff))
  return (gates4, w4)

/-- An element of `F₄[x]/(Q)` as a bit vector: coefficient `j` occupies bits `2j` (the `1`
part) and `2j + 1` (the `w` part). -/
def tToBits (t : Array Nat) : Nat :=
  (List.range t.size).foldl (fun acc j => acc ||| (t[j]! <<< (2 * j))) 0

/-- One `F₄`-linear form applied to inputs in tower coordinates `trow`, as the two bit masks of
its `1` and `w` parts. -/
def formBits (l : Array Nat) (trow : Array Nat) : Nat × Nat := Id.run do
  let mut p := 0
  let mut r := 0
  for j in [0:l.size] do
    let c := l[j]!
    if c != 0 then
      let pj := trow[2 * j]!
      let rj := trow[2 * j + 1]!
      if c &&& 1 != 0 then
        p := p ^^^ pj
        r := r ^^^ rj
      if c &&& 2 != 0 then
        p := p ^^^ rj
        r := r ^^^ (pj ^^^ rj)
  return (p, r)

/-- The part of the tower algorithm that depends only on `m = d / 2`: the first irreducible `Q`
of degree `m` over `F₄`, the gates of the `F₄` product of `m`-coefficient inputs, and its
output rows reduced modulo `Q`. -/
structure TowerBase where
  /-- The modulus `Q` over `F₄`. -/
  bigQ : Array Nat
  /-- The gates of the `F₄` product. -/
  gates4 : Array (Array Nat)
  /-- The output rows of the product modulo `Q`, over the gates. -/
  w4m : Array (Array Nat)
  deriving DecidableEq

/-- The part of the tower algorithm that depends only on `m` (see `TowerBase`). -/
def towerBase (m : Nat) : TowerBase := Id.run do
  let bigQ := (f4Irreducibles m).head!
  let (gates4, w4) := f4FullProductAlg m
  let rq := f4XPowCols bigQ (2 * m - 1)
  let ng4 := gates4.size
  let mut w4m : Array (Array Nat) := Array.replicate m (Array.replicate ng4 0)
  for k in [0:m] do
    for j in [0:2 * m - 1] do
      let c := rq[j]![k]!
      if c != 0 then
        for g in [0:ng4] do
          w4m := w4m.set! k (w4m[k]!.set! g (w4m[k]![g]! ^^^ f4mul c w4[j]![g]!))
  return ⟨bigQ, gates4, w4m⟩

/-- The tower algorithm for `q` from the part `b` that depends only on `pdeg q / 2`. -/
def towerCoreAlgOf (b : TowerBase) (q : Nat) : Alg := Id.run do
  let d := pdeg q
  let m := d / 2
  let bigQ := b.bigQ
  let gates4 := b.gates4
  let ng4 := gates4.size
  let w4m := b.w4m
  let one : Array Nat := #[1] ++ Array.replicate (m - 1) 0
  let tmul (a b : Array Nat) : Array Nat := f4pmod (f4pmul a b) bigQ
  let isRoot (cand : Array Nat) : Bool := Id.run do
    let mut acc : Array Nat := Array.replicate m 0
    for k in [0:d + 1] do
      let i := d - k
      acc := tmul acc cand
      if q.testBit i then acc := acc.set! 0 (acc[0]! ^^^ 1)
    return acc.all (· == 0)
  let rho := ((f4Tuples m).find? isRoot).getD one
  let mut cols : Array Nat := #[]
  let mut p := one
  for _ in [0:d] do
    cols := cols.push (tToBits p)
    p := tmul p rho
  let mrows := (Array.range d).map fun r =>
    (List.range d).foldl (fun acc i => if cols[i]!.testBit r then acc ||| (1 <<< i) else acc) 0
  let minv := leftInverse mrows d
  let mut gates : Array (Nat × Nat) := #[]
  let mut comp : Array (Nat × Nat) := #[]
  for l in gates4 do
    let (pa, ra) := formBits l mrows
    let (pb, rb) := formBits l mrows
    let b := gates.size
    gates := gates ++ #[(pa, pb), (ra, rb), (pa ^^^ ra, pb ^^^ rb)]
    comp := comp.push ((1 <<< b) ||| (1 <<< (b + 1)), (1 <<< b) ||| (1 <<< (b + 2)))
  let mut towout : Array Nat := Array.replicate d 0
  for k in [0:m] do
    let mut o0 := 0
    let mut o1 := 0
    for g in [0:ng4] do
      let c := w4m[k]![g]!
      if c != 0 then
        let (g0, g1) := comp[g]!
        if c &&& 1 != 0 then
          o0 := o0 ^^^ g0
          o1 := o1 ^^^ g1
        if c &&& 2 != 0 then
          o0 := o0 ^^^ g1
          o1 := o1 ^^^ (g0 ^^^ g1)
    towout := (towout.set! (2 * k) o0).set! (2 * k + 1) o1
  let outputs := (Array.range d).map fun r => combine minv[r]! towout
  return ⟨d, d, gates, outputs⟩

/-- The product modulo an irreducible `q` of degree `d = 6` or `8`, on `d`-coefficient inputs,
through the isomorphism `F₂[y]/(q) ≅ F₄[x]/(Q)` given by the first root of `q`: each `F₄`
multiplication costs three gates (Karatsuba). -/
def towerCoreAlg (q : Nat) : Alg := towerCoreAlgOf (towerBase (pdeg q / 2)) q

/-- The product modulo an irreducible `q` of degree 6 or 8, from an `na`- and an
`nb`-coefficient input: the tower algorithm `towerCoreAlg q` on the inputs' residues modulo `q`.
Also returns the rows of the residue map on the `(na + nb - 1)`-coefficient product. -/
def towerPlaceAlg (q na nb : Nat) : Alg × Array Nat :=
  (precompose (towerCoreAlg q) (reductionRows q na) (reductionRows q nb) na nb,
    reductionRows q (na + nb - 1))

/-! ## Full, short and place algorithms -/

/-- The algorithms for full and short products of `n`-coefficient polynomials, `n ≤ bound`
(index `n`), with the cost tables that chose them. -/
structure Algs where
  /-- The cost tables (gate counts and plans). -/
  costs : CostTables
  /-- Full products, by size. -/
  full : Array Alg
  /-- Short products, by size. -/
  short : Array Alg
  deriving Inhabited

/-- The trivial algorithm: one gate, the product of the two coefficients. -/
def baseAlg : Alg := ⟨1, 1, #[(1, 1)], #[1]⟩

/-- The residue of the product of an `na`- and an `nb`-coefficient input at a place, and the
rows of the residue map on the `(na + nb - 1)`-coefficient product. Uses the algorithms of
`algs` for the sizes the place needs. -/
def placeAlg (algs : Algs) (pk : Pick) (na nb : Nat) : Alg × Array Nat :=
  let n2 := na + nb - 1
  match pk.kind with
  | .inf =>
    let e := pk.e
    let rowsA := (Array.range e).map fun i => 1 <<< (na - 1 - i)
    let rowsB := (Array.range e).map fun i => 1 <<< (nb - 1 - i)
    (precompose algs.short[e]! rowsA rowsB na nb,
      (Array.range e).map fun i => 1 <<< (n2 - 1 - i))
  | .lin =>
    let e := pk.e
    let q := ppow pk.poly e
    let ra := reductionRows q na
    let rb := reductionRows q nb
    let rev := reductionRows q n2
    if pk.poly = 0b10 then (precompose algs.short[e]! ra rb na nb, rev)
    else
      let pr := pascalRows e
      let sub (rows : Array Nat) := (Array.range e).map fun i => combine pr[i]! rows
      (precompose algs.short[e]! (sub ra) (sub rb) na nb, sub rev)
  | .irr =>
    let d0 := pdeg pk.poly
    let useTower := match towerCost d0 with
      | some t => pk.e = 1 && decide (t < algs.costs.fullCost d0)
      | none => false
    if useTower then towerPlaceAlg pk.poly na nb
    else
      let q := ppow pk.poly pk.e
      let d := pdeg q
      let alg := precompose algs.full[d]! (reductionRows q na) (reductionRows q nb) na nb
      let rout := reductionRows q (2 * d - 1)
      (⟨na, nb, alg.gates, (Array.range d).map fun i => combine rout[i]! alg.outputs⟩,
        reductionRows q n2)

/-- The full product of size `s · m ≥ n` by blocks of `m`: the outer algorithm (size `s`) on
the blocks, each block product by the inner algorithm (size `m`). -/
def splitAlg (n s m : Nat) (outer inner : Alg) : Alg := Id.run do
  let ngi := inner.gates.size
  let mut gates : Array (Nat × Nat) := #[]
  for (fo, go) in outer.gates do
    let block (f : Nat) : Array Nat := (Array.range m).map fun i =>
      (bits f).foldl (fun acc t => if t * m + i < n then acc ||| (1 <<< (t * m + i)) else acc) 0
    let ar := block fo
    let br := block go
    for (fi, gi) in inner.gates do
      gates := gates.push (combine fi ar, combine gi br)
  let outputs := (Array.range (2 * n - 1)).map fun q =>
    (List.range (2 * s - 1)).foldl (fun row r =>
      if r * m ≤ q && q - r * m ≤ 2 * m - 2 then
        (bits outer.outputs[r]!).foldl
          (fun row o => row ^^^ (inner.outputs[q - r * m]! <<< (o * ngi))) row
      else row) 0
  return ⟨n, n, gates, outputs⟩

/-- The full product by the Chinese remainder theorem: the residues at the places, and the
interpolation by a left inverse of the stacked residue maps. -/
def crtAlg (algs : Algs) (n : Nat) (picks : List Pick) : Alg := Id.run do
  let mut gates : Array (Nat × Nat) := #[]
  let mut resmasks : Array Nat := #[]
  let mut evrows : Array Nat := #[]
  for pk in picks do
    let (palg, ev) := placeAlg algs pk n n
    let off := gates.size
    gates := gates ++ palg.gates
    resmasks := resmasks ++ palg.outputs.map (· <<< off)
    evrows := evrows ++ ev
  let x := leftInverse evrows (2 * n - 1)
  return ⟨n, n, gates, (Array.range (2 * n - 1)).map fun q => combine x[q]! resmasks⟩

/-- The short product of size `n` split at `m` (`2 m ≥ n`): `A₀B₀` in full, plus `x^m` times
the short products `A₀B₁` and `A₁B₀` of size `n - m`. -/
def shortSplitAlg (n m : Nat) (fullM shortRest : Alg) : Alg :=
  let lo := (Array.range m).map (1 <<< ·)
  let g1 := precompose fullM lo lo n n
  let lo2 := (Array.range (n - m)).map (1 <<< ·)
  let hi2 := (Array.range (n - m)).map fun i => 1 <<< (m + i)
  let g2 := precompose shortRest lo2 hi2 n n
  let g3 := precompose shortRest hi2 lo2 n n
  let o2 := g1.gates.size
  let o3 := o2 + g2.gates.size
  let outputs := (Array.range n).map fun j =>
    let row := if j ≤ 2 * m - 2 then g1.outputs[j]! else 0
    if j ≥ m then
      row ^^^ (g2.outputs[j - m]! <<< o2) ^^^ (g3.outputs[j - m]! <<< o3)
    else row
  ⟨n, n, g1.gates ++ g2.gates ++ g3.gates, outputs⟩

/-- The algorithms up to `bound`, built bottom-up along the plans of the cost tables `costs`. -/
def buildAlgsOf (costs : CostTables) (bound : Nat) : Algs := Id.run do
  let mut algs : Algs := ⟨costs, #[default], #[default]⟩
  for n in [1:bound + 1] do
    let full := match costs.full[n]!.2 with
      | .base => baseAlg
      | .mont5 => mont5Alg
      | .split s m => splitAlg n s m algs.full[s]! algs.full[m]!
      | .crt picks => crtAlg algs n picks
    algs := { algs with full := algs.full.push full }
    let short := match costs.short[n]!.2 with
      | .base => baseAlg
      | .full => ⟨n, n, full.gates, full.outputs.extract 0 n⟩
      | .shortSplit m => shortSplitAlg n m algs.full[m]! algs.short[n - m]!
    algs := { algs with short := algs.short.push short }
  return algs

/-- The algorithms up to `bound`, built bottom-up along the plans of `costTables bound`. -/
def buildAlgs (bound : Nat) : Algs := buildAlgsOf (costTables bound) bound

end FAEST.Crt
