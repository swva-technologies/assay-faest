/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Crt.Algorithms
public import FAEST.Parameters

/-!
# The CRT multiplication tables

The tables `F`, `G`, `W_TREE`, `W_GATE`, `W_CRT`, `TREE_MODULI` and `M_TREE` of `VOLECommit`
(Appendix B of the specification), derived as the reference's table generator
`vole_mult_tables.py` derives them (a port of its algorithms; the generator belongs to the FAEST
reference implementation, github.com/faest-sign/faest-ref, MIT licence):

1. the tree moduli: for each of the `τ` small-VOLE trees, an irreducible of its depth, taken in
   increasing order (`treeModuli`);
2. the remaining places: a least-cost set of places outside the tree moduli whose degrees sum to
   at least `λ - 1` (`crtSearch` with multiplicities up to 10 and degrees up to 10);
3. the bilinear algorithm for `u · Δ` from the place algorithms and the interpolation by a left
   inverse, reduced modulo the field polynomial, with `Δ` lifted from its tree residues
   (`buildTables`);
4. pruning of zero, duplicate and unused gates (`prune`).

`Tables.words` lays the tables out as the reference's headers do: rows packed little-endian into
64-bit words, in the order `F`, `G`, `W_TREE`, `W_GATE`, `W_CRT`, `TREE_MODULI`, `M_TREE`.

## Main definitions

* `FAEST.Crt.TableSpec`, `FAEST.Crt.tableSpecs` — the eight table sets of the reference;
  `tableSpecOf_isSome` (every parameter set has one), `treeSpec_covers` (the trees cover the
  residue bits of `Δ`).
* `FAEST.Crt.Tables`, `FAEST.Crt.deriveTables` — the derived tables.
* `FAEST.Crt.Tables.mul` — the product they compute; `Tables.basisIdentityHolds` and
  `Tables.crtLiftHolds` check it against `u · Δ mod p` and the CRT lift.
-/

@[expose] public section

namespace FAEST.Crt

/-- A table set: its name in the reference (`tables_<name>.h`), the security parameter, the
number of trees and the grinding parameter. -/
structure TableSpec where
  /-- The reference's name of the table set. -/
  name : String
  /-- The security parameter `λ`. -/
  lam : Nat
  /-- The number of small-VOLE trees `τ`. -/
  tau : Nat
  /-- The grinding parameter `w_grind`. -/
  wgrind : Nat
  deriving Inhabited, Repr

/-- The eight table sets of the reference. The EM variants at `λ = 128, 256` share the tables
of the AES variants. -/
def tableSpecs : List TableSpec :=
  [⟨"128s", 128, 11, 7⟩, ⟨"128f", 128, 17, 8⟩, ⟨"192s", 192, 16, 12⟩, ⟨"192f", 192, 24, 8⟩,
   ⟨"256s", 256, 22, 6⟩, ⟨"256f", 256, 33, 8⟩, ⟨"em_192s", 192, 16, 8⟩,
   ⟨"em_192f", 192, 25, 8⟩]

/-- The table set of a parameter set: the one with its `λ`, `τ` and `w_grind`. -/
def tableSpecOf (p : ParamSet) : Option TableSpec :=
  tableSpecs.find? fun s => s.lam == p.lambda && s.tau == p.tau && s.wgrind == p.wGrind

/-- Every parameter set has a table set. -/
theorem tableSpecOf_isSome : ∀ p ∈ allParamSets, (tableSpecOf p).isSome := by
  -- Twelve parameter sets against eight table sets: a finite computation.
  decide

/-- The tree depths: `τ₁ = (λ - w) mod τ` trees of depth `⌊(λ - w)/τ⌋ + 1`, the rest one
less, as (depth, count) pairs, deeper first. -/
def treeSpec (lam tau wgrind : Nat) : List (Nat × Nat) :=
  let n := lam - wgrind
  let d1 := n / tau + 1
  let tau1 := n % tau
  (if tau1 ≠ 0 then [(d1, tau1)] else []) ++ [(d1 - 1, tau - tau1)]

/-- The tree depths of every table set cover the `λ - w_grind` residue bits of `Δ` with `τ`
trees. -/
theorem treeSpec_covers : ∀ s ∈ tableSpecs,
    ((treeSpec s.lam s.tau s.wgrind).map fun (d, c) => d * c).sum = s.lam - s.wgrind ∧
      ((treeSpec s.lam s.tau s.wgrind).map (·.2)).sum = s.tau := by
  -- Eight table sets: a finite computation.
  decide

/-- The tree moduli: for each depth, the first irreducibles of that degree. -/
def treeModuli (spec : List (Nat × Nat)) : Array Nat :=
  spec.foldl (fun acc (d, c) => acc ++ (irreduciblesOfDegree d).extract 0 c) #[]

/-- The field polynomial of `F_{2^λ}`. -/
def fieldModulus (lam : Nat) : Nat :=
  if lam = 256 then 2 ^ 256 + 2 ^ 10 + 2 ^ 5 + 2 ^ 2 + 1
  else 2 ^ lam + 2 ^ 7 + 2 ^ 2 + 2 + 1

/-- The product of the tree moduli. -/
def mTree (moduli : Array Nat) : Nat := moduli.foldl pmul 1

/-- The CRT lifts of the tree residue basis: for each tree modulus `M` and `b < deg M`, the
polynomial of degree below `deg M_tree` that is `x^b` modulo `M` and `0` modulo the others. -/
def crtLiftCols (moduli : Array Nat) : Array Nat := Id.run do
  let mt := mTree moduli
  let mut cols := #[]
  for m in moduli do
    let q := (pdivmod mt m).1
    let e := pmulmod q (pinvmod q m) mt
    for b in [0:pdeg m] do
      cols := cols.push (pmulmod e (1 <<< b) mt)
  return cols

/-- The rows of `W_CRT`: the lift from tree residue bits to the `λ` coefficients. -/
def wcrtRows (moduli : Array Nat) (lam : Nat) : Array Nat :=
  let cols := crtLiftCols moduli
  (Array.range lam).map fun r =>
    (List.range cols.size).foldl (fun acc j => if cols[j]!.testBit r then acc ||| (1 <<< j)
      else acc) 0

/-- The unpruned tables `F`, `G`, `W_TREE`, `W_GATE` for `u ∈ F₂^λ` and `Δ'` the
`λ - w_grind` tree residue bits of `Δ`. -/
def buildTables (algs : Algs) (lam wgrind p : Nat) (moduli : Array Nat) (picks : List Pick) :
    Array Nat × Array Nat × Array Nat × Array Nat := Id.run do
  let na := lam
  let nb := lam - wgrind
  let ntree := moduli.foldl (fun acc m => acc + pdeg m) 0
  let n2 := na + nb - 1
  let mut evrows : Array Nat := moduli.foldl (fun acc m => acc ++ reductionRows m n2) #[]
  let mut gates : Array (Nat × Nat) := #[]
  let mut resmasks : Array Nat := #[]
  for pk in picks do
    let (palg, ev) := placeAlg algs pk na nb
    let off := gates.size
    gates := gates ++ palg.gates
    resmasks := resmasks ++ palg.outputs.map (· <<< off)
    evrows := evrows ++ ev
  let x := leftInverse evrows n2
  let red := reductionRows p n2
  let mut wt : Array Nat := Array.replicate lam 0
  let mut wg : Array Nat := Array.replicate lam 0
  for r in [0:lam] do
    let sel := combine red[r]! x
    for idx in bits sel do
      if idx < ntree then wt := wt.set! r (wt[r]! ||| (1 <<< idx))
      else wg := wg.set! r (wg[r]! ^^^ resmasks[idx - ntree]!)
  let cols := crtLiftCols moduli
  let g := gates.map fun (_, fb) =>
    (List.range nb).foldl (fun acc j => if parity (fb &&& cols[j]!) then acc ||| (1 <<< j)
      else acc) 0
  return (gates.map (·.1), g, wt, wg)

/-- Drop the gates with a zero form, map duplicates to their first occurrence, and drop the
gates no output uses (renumbering the rest in order). -/
def prune (f g wg : Array Nat) : Array Nat × Array Nat × Array Nat := Id.run do
  let ng := f.size
  let canon := (Array.range ng).map fun i =>
    ((List.range (i + 1)).find? fun j => f[j]! == f[i]! && g[j]! == g[i]!).getD i
  let wg1 := wg.map fun row =>
    (bits row).foldl (fun nr i =>
      if f[i]! == 0 || g[i]! == 0 then nr else nr ^^^ (1 <<< canon[i]!)) 0
  let used := wg1.foldl (· ||| ·) 0
  let mut newIdx : Array Nat := Array.replicate ng 0
  let mut f2 : Array Nat := #[]
  let mut g2 : Array Nat := #[]
  for i in [0:ng] do
    if used.testBit i then
      newIdx := newIdx.set! i f2.size
      f2 := f2.push f[i]!
      g2 := g2.push g[i]!
  let wg2 := wg1.map fun row => (bits row).foldl (fun nr i => nr ||| (1 <<< newIdx[i]!)) 0
  return (f2, g2, wg2)

/-- The derived tables of one table set. -/
structure Tables where
  /-- The security parameter. -/
  lam : Nat
  /-- The number of residue bits of `Δ`, `λ - w_grind`. -/
  nDelta : Nat
  /-- The gates' forms on `u`. -/
  f : Array Nat
  /-- The gates' forms on the tree residues of `Δ`. -/
  g : Array Nat
  /-- The output rows on the tree residue products. -/
  wTree : Array Nat
  /-- The output rows on the gates. -/
  wGate : Array Nat
  /-- The CRT lift. -/
  wCrt : Array Nat
  /-- The tree moduli. -/
  moduli : Array Nat
  /-- Their product. -/
  mTree : Nat
  deriving Inhabited

/-- The largest product size the table algorithms use. -/
def placeBound : Nat := 10

/-- Derive the tables of a table set, given the algorithms up to `placeBound`. -/
def deriveTablesWith (algs : Algs) (s : TableSpec) : Option Tables :=
  let moduli := treeModuli (treeSpec s.lam s.tau s.wgrind)
  let pools := (List.range (placeBound + 1)).filterMap fun d =>
    if 2 ≤ d then some (d, (irreduciblesOfDegree d).filter (!moduli.contains ·)) else none
  match crtSearch algs.costs.fullCost algs.costs.shortCost (s.lam - 1) placeBound placeBound
      pools with
  | none => none
  | some (_, picks) =>
    let (f, g, wt, wg) := buildTables algs s.lam s.wgrind (fieldModulus s.lam) moduli picks
    let (f, g, wg) := prune f g wg
    some ⟨s.lam, s.lam - s.wgrind, f, g, wt, wg, wcrtRows moduli s.lam, moduli, mTree moduli⟩

/-- Derive the tables of a table set. -/
def deriveTables (s : TableSpec) : Option Tables :=
  deriveTablesWith (buildAlgs placeBound) s

/-- A row as `words` 64-bit words, low word first. -/
def rowWords (words r : Nat) : List Nat :=
  (List.range words).map fun w => (r >>> (64 * w)) % 2 ^ 64

/-- The tables as the reference's headers lay them out: every row in 64-bit words, low word
first, in the order `F`, `G`, `W_TREE`, `W_GATE`, `W_CRT`, `TREE_MODULI`, `M_TREE`. -/
def Tables.words (t : Tables) : List Nat :=
  let wordsOf (width : Nat) := (width + 63) / 64
  let ng := t.f.size
  let rows (w : Nat) (rs : Array Nat) := rs.toList.flatMap (rowWords (wordsOf w))
  rows t.lam t.f ++ rows t.nDelta t.g ++ rows t.nDelta t.wTree ++ rows ng t.wGate ++
    rows t.nDelta t.wCrt ++ t.moduli.toList ++ rowWords (wordsOf (t.mTree.log2 + 1)) t.mTree

/-! ## The identity the tables implement -/

/-- The residues of `a · b̂` modulo the tree moduli, concatenated tree by tree. -/
def treeVec (moduli : Array Nat) (a bhat : Nat) : Nat :=
  (moduli.foldl (fun (vec, off) m =>
    (vec ||| (pmulmod (pmod a m) (pmod bhat m) m <<< off), off + pdeg m)) (0, 0)).1

/-- The `λ` output bits from the tree residue products `vec` and the gate values `gm`. -/
def Tables.recombine (t : Tables) (vec gm : Nat) : Nat :=
  (List.range t.lam).foldl (fun out r =>
    if parity (t.wTree[r]! &&& vec) != parity (t.wGate[r]! &&& gm) then out ||| (1 <<< r)
    else out) 0

/-- The columns of `W_CRT`, read from its rows: column `j` lifts residue bit `j`. -/
def Tables.crtCols (t : Tables) : Array Nat :=
  (Array.range t.nDelta).map fun j =>
    (List.range t.lam).foldl (fun acc r => if t.wCrt[r]!.testBit j then acc ||| (1 <<< r)
      else acc) 0

/-- The tables' product of `u` (`λ` bits) and `Δ'` (the residue bits of `Δ`): the gates
multiply `F u` by `G Δ'`, and the output combines the gates (`W_GATE`) with the residues of
`u · Δ` modulo the tree moduli (`W_TREE`), where `Δ = W_CRT Δ'`. -/
def Tables.mul (t : Tables) (u delta' : Nat) : Nat :=
  let bhat := combine delta' t.crtCols
  let gm := (List.range t.f.size).foldl (fun gm i =>
    if parity (t.f[i]! &&& u) && parity (t.g[i]! &&& delta') then gm ||| (1 <<< i) else gm) 0
  t.recombine (treeVec t.moduli u bhat) gm

/-- The residues of `c` modulo the moduli `ms`, block by block from bit `off`: block `k` is
`c mod ms[k]`, `deg ms[k]` bits wide. -/
def residuesFrom : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | m :: ms, off, c => (pmod c m <<< off) ^^^ residuesFrom ms (off + pdeg m) c

/-- The residues of `c` modulo the tree moduli, concatenated tree by tree. -/
def residues (moduli : Array Nat) (c : Nat) : Nat := residuesFrom moduli.toList 0 c

/-- The CRT lift checked from the stored `W_CRT` alone: column `j`
has degree below `λ - w_grind`, and its residues modulo the tree moduli are `e_j`, that is,
for residue bit `b` of tree modulus `M` it is `x^b` modulo `M` and `0` modulo every other tree
modulus. -/
def Tables.crtLiftHolds (t : Tables) : Bool :=
  t.wCrt.size == t.lam && (t.moduli.foldl (fun off m => off + pdeg m) 0) == t.nDelta &&
    (List.range t.nDelta).all fun j =>
      let c := t.crtCols[j]!
      c < 2 ^ t.nDelta && residues t.moduli c == 1 <<< j

/-- The transpose of the bit matrix `rows`, `width` columns wide: entry `k` is the mask of the
rows that have bit `k` set. -/
def transposeRows (rows : Array Nat) (width : Nat) : Array Nat := Id.run do
  let mut acc := Array.replicate width 0
  for r in [0:rows.size] do
    for k in bits rows[r]! do
      if k < width then acc := acc.set! k (acc[k]! ||| (1 <<< r))
  return acc

/-- The identity `Tables.mul u Δ' = u · (W_CRT Δ') mod p` on every basis pair `(x^i, e_j)`,
hence (both sides being bilinear) on all inputs. Each output is the exclusive or of the
`W_GATE` columns of the gates that fire and the `W_TREE` columns of the tree residue bits that
are set; the right-hand side is updated from `x^i` to `x^(i+1)` by one shift and reduction. -/
def Tables.basisIdentityHolds (t : Tables) (p : Nat) : Bool :=
  let cols := t.crtCols
  let fOf := transposeRows t.f t.lam
  let gOf := transposeRows t.g t.nDelta
  let wGateCols := transposeRows t.wGate t.f.size
  let wTreeCols := transposeRows t.wTree t.nDelta
  let resU := (Array.range t.lam).map fun i => t.moduli.map (pmod (1 <<< i) ·)
  (List.range t.nDelta).all fun j =>
    let resB := t.moduli.map (pmod cols[j]! ·)
    let (ok, _) := (List.range t.lam).foldl (fun (ok, c) i =>
      let (vec, _) := (List.range t.moduli.size).foldl (fun (vec, off) k =>
        let m := t.moduli[k]!
        (vec ||| (pmulmod resU[i]![k]! resB[k]! m <<< off), off + pdeg m)) (0, 0)
      let out := (bits (fOf[i]! &&& gOf[j]!)).foldl (fun acc g => acc ^^^ wGateCols[g]!) 0
      let out := (bits vec).foldl (fun acc b => acc ^^^ wTreeCols[b]!) out
      let c' := c <<< 1
      (ok && out == c, if c'.testBit t.lam then c' ^^^ p else c')) (true, cols[j]!)
    ok

end FAEST.Crt
