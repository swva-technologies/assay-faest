/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Bavc
public import FAEST.Crt.Tables

/-!
# The VOLE commitment

The prover's VOLE commitment with CRT masks (specification Section 5, Appendix B), as the
reference computes it (`vole.c`, `vole_commit` at tag `v3.0.0`):

* each small tree `i` turns its leaf seeds into a small VOLE (`convert_to_vole`): every leaf
  seed expands by `PRG(seed, iv, i XOR 2^31)` to `ℓ̂` bits, the rows `v_j` sum the right halves
  level by level, and `u_i` is the sum of all;
* `V` stacks the trees' rows (`λ - w_grind` rows of `ℓ̂` bits), `u = u_0` and the corrections
  are `c_i = u ⊕ u_i` (on `ℓ` bits);
* for each of the `N_mask = 10` masks `m`, at bit `ℓ_m = ℓ + m·d_0` (`d_0` the first tree's
  depth): `u_bar_m` combines the
  trees' bits `[ℓ_m, ℓ_m + depth)` through `W_CRT` with random high bits times `M_TREE`; the
  products of the masks' residues are committed by the gates (`F`, `G`, `H5`) and `c_mult`,
  and `v_bar_m` combines the residues of `V`'s columns (`W_TREE`) with the gates (`W_GATE`);
* finally every column `x < ℓ` of `V` is lifted by `W_CRT`, giving the rows `V_row[x]`.

Bit vectors are natural numbers, least significant bit first.

## Main definitions

* `FAEST.ParamSet.convertToVole` — one small VOLE.
* `FAEST.VoleCommitment`, `FAEST.ParamSet.voleCommit` — the prover's VOLE commitment.
* `FAEST.ParamSet.decodeChallenge` — the hidden leaf of each small tree.
* `FAEST.VoleReconstruction`, `FAEST.ParamSet.voleReconstruct` — the verifier's view.
-/

@[expose] public section

namespace FAEST

open Crt

/-- The number of masks `N_mask`. -/
def nMaskCount : Nat := 10

/-- `ℓ̂ = ℓ + N_mask · d_0`, with `d_0` the depth of the first small tree (`k`, or `k - 1` when
`τ₁ = 0`): the length of the VOLE. -/
def ParamSet.ellHat (p : ParamSet) : Nat := p.ell + nMaskCount * p.depth 0

/-- `dst` bit `c` (for `c < cols`) is the parity of `table[c] ∧ src`
(`bf2_matrix_mul_tbl`). -/
def matMulTbl (table : Array Nat) (src cols : Nat) : Nat :=
  (List.range cols).foldl (fun acc c => if parity (table[c]! &&& src) then acc ||| (1 <<< c)
    else acc) 0

/-- The length in bytes of a leaf seed's expansion for the small VOLEs. -/
def ParamSet.voleBytes (p : ParamSet) : Nat := (p.ellHat + 7) / 8

/-- The small VOLE of tree `i` from its leaves' expansions `r`: `(u_i, [v_0, …, v_{depth-1}])`,
halving the leaves `depth` times. -/
def ParamSet.convertToVoleExp (p : ParamSet) (r : Array Nat) (i : Nat) : Nat × Array Nat :=
  Id.run do
  let mut r := r
  let mut v : Array Nat := #[]
  for _ in [0:p.depth i] do
    let half := r.size / 2
    let mut vj := 0
    let mut next : Array Nat := Array.mkEmpty half
    for idx in [0:half] do
      vj := vj ^^^ r[2 * idx + 1]!
      next := next.push (r[2 * idx]! ^^^ r[2 * idx + 1]!)
    v := v.push vj
    r := next
  return (r[0]!, v)

/-- The small VOLE of tree `i` from its leaf seeds: `(u_i, [v_0, …, v_{depth-1}])`. With
`bot`, the first seed is unknown and its expansion is taken as zero (the verifier's case, where
`u_i` is meaningless). -/
def ParamSet.convertToVole (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (i : Nat)
    (bot : Bool := false) : Nat × Array Nat := Id.run do
  let outBytes := (p.ellHat + 7) / 8
  let tweak := i ^^^ 2 ^ 31
  let mut r : Array Nat := (Array.range seeds.size).map fun j =>
    if bot && j = 0 then 0 else bitsOf (p.prg seeds[j]! iv tweak outBytes)
  let mut v : Array Nat := #[]
  for _ in [0:p.depth i] do
    let half := r.size / 2
    let mut vj := 0
    let mut next : Array Nat := Array.mkEmpty half
    for idx in [0:half] do
      vj := vj ^^^ r[2 * idx + 1]!
      next := next.push (r[2 * idx]! ^^^ r[2 * idx + 1]!)
    v := v.push vj
    r := next
  return (r[0]!, v)

/-- A small VOLE from seeds is the small VOLE from their expansions. -/
theorem ParamSet.convertToVole_eq_exp (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray)
    (i : Nat) (bot : Bool) :
    p.convertToVole iv seeds i bot =
      p.convertToVoleExp ((Array.range seeds.size).map fun j =>
        if bot && j = 0 then 0 else bitsOf (p.prg seeds[j]! iv (i ^^^ 2 ^ 31) p.voleBytes)) i :=
  rfl

/-- The small VOLEs of all trees from the leaf seeds of all trees: each tree's `u_i`, and the
rows `v` of the trees one after the other. -/
def ParamSet.smallVoles (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) :
    Array Nat × Array Nat := Id.run do
  let mut us : Array Nat := #[]
  let mut vRowsRaw : Array Nat := #[]
  for i in [0:p.tau] do
    let off := p.leafOffset i
    let (ui, vi) := p.convertToVole iv (seeds.extract off (off + p.width i)) i
    us := us.push ui
    vRowsRaw := vRowsRaw ++ vi
  return (us, vRowsRaw)

/-- The small VOLEs of all trees from each tree's leaf expansions `r i`. -/
def ParamSet.smallVolesOf (p : ParamSet) (r : Nat → Array Nat) : Array Nat × Array Nat :=
  Id.run do
  let mut us : Array Nat := #[]
  let mut vRowsRaw : Array Nat := #[]
  for i in [0:p.tau] do
    let (ui, vi) := p.convertToVoleExp (r i) i
    us := us.push ui
    vRowsRaw := vRowsRaw ++ vi
  return (us, vRowsRaw)

/-- The small VOLEs from seeds are the small VOLEs from the seeds' expansions. -/
theorem ParamSet.smallVoles_eq_smallVolesOf (p : ParamSet) (iv : ByteArray)
    (seeds : Array ByteArray) :
    p.smallVoles iv seeds = p.smallVolesOf fun i =>
      let sd := seeds.extract (p.leafOffset i) (p.leafOffset i + p.width i)
      (Array.range sd.size).map fun j => bitsOf (p.prg sd[j]! iv (i ^^^ 2 ^ 31) p.voleBytes) :=
  rfl

/-- The verifier's rows `q` of the trees one after the other, from the leaf seeds (the hidden
leaf of tree `i` is `hidden[i]`, its seed unused) and the corrections `c`: tree `i`'s small VOLE
on the leaves relabelled by `x ↦ x ⊕ hidden[i]`, with the correction `c_i` added to row `d`
where bit `d` of `hidden[i]` is set. -/
def ParamSet.verifierRows (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray)
    (hidden : Array Nat) (c : ByteArray) : Array Nat := Id.run do
  let ellBytes := p.ell / 8
  let mut qRowsRaw : Array Nat := #[]
  for i in [0:p.tau] do
    let off := p.leafOffset i
    let sd := (Array.range (p.width i)).map fun x => seeds[off + (x ^^^ hidden[i]!)]!
    let (_, qi) := p.convertToVole iv sd i true
    let ci := if i = 0 then 0 else bitsOf (c.extract ((i - 1) * ellBytes) (i * ellBytes))
    qRowsRaw := qRowsRaw ++ (Array.range qi.size).map fun d =>
      if i ≠ 0 && bit hidden[i]! d then qi[d]! ^^^ ci else qi[d]!
  return qRowsRaw

/-- The prover's VOLE commitment. -/
structure VoleCommitment where
  /-- The batch vector commitment. -/
  bavc : Bavc
  /-- The corrections `c_1, …, c_{τ-1}` (`ℓ/8` bytes each). -/
  c : ByteArray
  /-- The masked gate outputs `c_mult` (`⌈n_mult/8⌉` bytes per mask). -/
  cMult : ByteArray
  /-- The prover's `u` (`ℓ` bits). -/
  u : Nat
  /-- The rows `V_row[x]` for `x < ℓ` (`λ` bits each, after the CRT lift). -/
  vRows : Array Nat
  /-- The masks `u_bar_m`. -/
  uBar : Array Nat
  /-- The masks `v_bar_m`. -/
  vBar : Array Nat

/-- The columns `x < n` of the rows `rows` (bit `r` of column `x` is bit `x` of row `r`). -/
def columnsOf (rows : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut cols := Array.replicate n 0
  for r in [0:rows.size] do
    for x in bits rows[r]! do
      if x < n then cols := cols.modify x (· ||| (1 <<< r))
  return cols

/-- The CRT lift of the first `ℓ` columns: `W_CRT` times each column's `λ - w_grind` bits. -/
def ParamSet.liftColumns (p : ParamSet) (t : Tables) (cols : Array Nat) : Array Nat :=
  (cols.extract 0 p.ell).map fun col => matMulTbl t.wCrt col (p.lambda - p.wGrind)

/-- `H5(iv, e, L)` as a 16-bit vector, with `H5` given as a function. -/
def ParamSet.gateHashWith (p : ParamSet) (hash5 : ByteArray → ByteArray) (iv : ByteArray) (e l : Nat) : Nat :=
  bitsOf (hash5 (iv ++ u32le e ++ bytesOf l (p.lambda / 8)))

/-- `H5(iv, e, L)`: the two-byte gate hash, as a 16-bit vector. -/
def ParamSet.gateHash (p : ParamSet) (iv : ByteArray) (e l : Nat) : Nat :=
  p.gateHashWith (p.shakeHash 5) iv e l

/-- The prover's VOLE commitment from the batch vector commitment `bavc`, the small VOLEs `sv`
and the masks' high bits `hi` (the root key's PRG output at tweak `2^31 - 1`), with `H5` given
as a function. -/
def ParamSet.voleCommitSv (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Tables)
    (hi iv : ByteArray) (bavc : Bavc) (sv : Array Nat × Array Nat) : VoleCommitment := Id.run do
  let lam := p.lambda
  let ellBytes := p.ell / 8
  let nd := lam - p.wGrind
  let nMultBytes := (p.nMult + 7) / 8
  let (us, vRowsRaw) := sv
  let cols := columnsOf vRowsRaw p.ellHat
  let u := slice us[0]! 0 p.ell
  let mut c := ByteArray.empty
  for i in [1:p.tau] do
    c := c ++ bytesOf (u ^^^ slice us[i]! 0 p.ell) ellBytes
  let uHiAll := bitsOf hi
  let mut uBar : Array Nat := #[]
  let mut rTilde : Array Nat := #[]
  for m in [0:nMaskCount] do
    let ellM := p.ell + m * p.depth 0
    let mut uLow := 0
    let mut rt := 0
    let mut bitIdx := 0
    for ti in [0:p.tau] do
      let deg := p.depth ti
      uLow := uLow ||| (slice us[ti]! ellM deg <<< bitIdx)
      let acc := (List.range deg).foldl
        (fun acc d => acc ^^^ (slice cols[ellM + d]! bitIdx deg <<< d)) 0
      rt := rt ||| (pmod acc t.moduli[ti]! <<< bitIdx)
      bitIdx := bitIdx + deg
    let uHi := slice uHiAll (m * p.wGrind) p.wGrind
    uBar := uBar.push (matMulTbl t.wCrt uLow lam ^^^ pmul uHi t.mTree)
    rTilde := rTilde.push rt
  let mut cMultM : Array Nat := uBar.map fun ub => matMulTbl t.f ub p.nMult
  let mut gates : Array Nat := Array.replicate nMaskCount 0
  for e in [0:p.nMult] do
    let le0 := (bits t.g[e]!).foldl (fun acc r => if r < nd then acc ^^^ slice vRowsRaw[r]! 0 lam
      else acc) 0
    let vt := p.gateHashWith hash5 iv e le0
    let h1 := p.gateHashWith hash5 iv e (le0 ^^^ slice u 0 lam)
    for m in [0:nMaskCount] do
      if bit vt m then gates := gates.modify m (· ||| (1 <<< e))
      if bit (vt ^^^ h1) m then cMultM := cMultM.modify m (· ^^^ (1 <<< e))
  let vBar := (Array.range nMaskCount).map fun m =>
    matMulTbl t.wTree rTilde[m]! lam ^^^ matMulTbl t.wGate gates[m]! lam
  let cMult := cMultM.foldl (fun acc x => acc ++ bytesOf x nMultBytes) ByteArray.empty
  return ⟨bavc, c, cMult, u, p.liftColumns t cols, uBar, vBar⟩

/-- The prover's VOLE commitment from the batch vector commitment `bavc` and the masks' high bits
`hi`, with `H5` given as a function. -/
def ParamSet.voleCommitHi (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Tables)
    (hi iv : ByteArray) (bavc : Bavc) : VoleCommitment :=
  p.voleCommitSv hash5 t hi iv bavc (p.smallVoles iv bavc.seeds)

/-- The prover's VOLE commitment under the root key from the batch vector commitment `bavc`,
with `H5` given as a function. -/
def ParamSet.voleCommitOf (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Tables)
    (rootKey iv : ByteArray) (bavc : Bavc) : VoleCommitment :=
  p.voleCommitHi hash5 t (p.prg rootKey iv (2 ^ 31 - 1) ((nMaskCount * p.wGrind + 7) / 8)) iv bavc

/-- The VOLE commitment from the small VOLEs reads only the commitment `h` of the batch vector
commitment: other nodes give the same commitment, with those nodes. -/
theorem ParamSet.voleCommitSv_nodes (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Tables)
    (hi iv : ByteArray) (bavc : Bavc) (sv : Array Nat × Array Nat) (nodes : Array ByteArray) :
    p.voleCommitSv hash5 t hi iv { bavc with nodes := nodes } sv =
      { p.voleCommitSv hash5 t hi iv bavc sv with bavc := { bavc with nodes := nodes } } :=
  rfl

/-- The prover's VOLE commitment under the root key, with `H0`, `H1` and `H5` given as
functions. -/
def ParamSet.voleCommitWith (p : ParamSet) (hash0 hash1 hash5 : ByteArray → ByteArray)
    (t : Tables) (rootKey iv : ByteArray) : VoleCommitment :=
  p.voleCommitOf hash5 t rootKey iv (p.bavcCommitWith hash0 hash1 rootKey iv)

/-- The prover's VOLE commitment under the root key, with the CRT tables `t`. -/
def ParamSet.voleCommit (p : ParamSet) (t : Tables) (rootKey iv : ByteArray) : VoleCommitment :=
  p.voleCommitWith (p.shakeHash 0) (p.shakeHash 1) (p.shakeHash 5) t rootKey iv

/-- The residues of `V`'s (or `Q`'s) columns `[ℓ_m, ℓ_m + d)` modulo the tree moduli, for each
mask `m` (`r̃_m`). -/
def ParamSet.treeResidues (p : ParamSet) (t : Tables) (cols : Array Nat) : Array Nat :=
  (Array.range nMaskCount).map fun m => Id.run do
    let ellM := p.ell + m * p.depth 0
    let mut rt := 0
    let mut bitIdx := 0
    for ti in [0:p.tau] do
      let deg := p.depth ti
      let acc := (List.range deg).foldl
        (fun acc d => acc ^^^ (slice cols[ellM + d]! bitIdx deg <<< d)) 0
      rt := rt ||| (pmod acc t.moduli[ti]! <<< bitIdx)
      bitIdx := bitIdx + deg
    return rt

/-- The hidden leaf of each small tree from `chall_3`: `k` bits for each of the first `τ₁`
trees, then `k - 1` bits for each other tree. -/
def ParamSet.decodeChallenge (p : ParamSet) (chall3 : ByteArray) : Array Nat :=
  let x := bitsOf chall3
  (Array.range p.tau).map fun i =>
    let lo := if i < p.tau1 then i * p.k else p.tau1 * p.k + (i - p.tau1) * (p.k - 1)
    slice x lo (p.depth i)

/-- The verifier's view of the VOLE: `Δ`, the hidden leaves, the commitment `h`, the rows
`Q_row[x]` for `x < ℓ` and the masks `q_bar_m`. -/
structure VoleReconstruction where
  /-- `Δ = W_CRT · Δ'`, with `Δ'` the low `λ - w_grind` bits of `chall_3`. -/
  delta : Nat
  /-- The commitment `h` recomputed from the opening. -/
  h : ByteArray
  /-- The rows `Q_row[x]` (`λ` bits each, after the CRT lift). -/
  qRows : Array Nat
  /-- The masks `q_bar_m`. -/
  qBar : Array Nat

/-- The verifier's rows `Q_row[x]` (after the CRT lift) and masks `q_bar_m` for `chall_3`, from
the leaf seeds (the hidden leaves' seeds unused) and the corrections `c`, `c_mult`: the response
the seeds commit to at this challenge. -/
def ParamSet.voleResponse (p : ParamSet) (t : Tables) (iv chall3 : ByteArray)
    (seeds : Array ByteArray) (c cMult : ByteArray) : Array Nat × Array Nat := Id.run do
  let lam := p.lambda
  let nd := lam - p.wGrind
  let nMultBytes := (p.nMult + 7) / 8
  let hidden := p.decodeChallenge chall3
  let deltaP := slice (bitsOf chall3) 0 nd
  let qRowsRaw := p.verifierRows iv seeds hidden c
  let cols := columnsOf qRowsRaw p.ellHat
  let rTilde := p.treeResidues t cols
  let cMultM := (Array.range nMaskCount).map fun m =>
    bitsOf (cMult.extract (m * nMultBytes) ((m + 1) * nMultBytes))
  let mut gates : Array Nat := Array.replicate nMaskCount 0
  for e in [0:p.nMult] do
    let ge := t.g[e]!
    let gamma := parity (ge &&& deltaP)
    let le := (bits ge).foldl (fun acc r => if r < nd then acc ^^^ slice qRowsRaw[r]! 0 lam
      else acc) 0
    let he := p.gateHash iv e le
    for m in [0:nMaskCount] do
      if bit he m != (gamma && bit cMultM[m]! e) then
        gates := gates.modify m (· ||| (1 <<< e))
  let qBar := (Array.range nMaskCount).map fun m =>
    matMulTbl t.wTree rTilde[m]! lam ^^^ matMulTbl t.wGate gates[m]! lam
  return (p.liftColumns t cols, qBar)

/-- The verifier's VOLE reconstruction with the hashes `H0`, `H1` as functions: from
`chall_3`, the opening and the corrections; `none` if the opening is malformed. -/
def ParamSet.voleReconstructWith (p : ParamSet) (hash0 hash1 : ByteArray → ByteArray) (t : Tables)
    (iv chall3 decom c cMult : ByteArray) : Option VoleReconstruction :=
  let delta := matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda
  (p.bavcReconstructWith hash0 hash1 decom (p.decodeChallenge chall3) iv).map fun hs =>
    let response := p.voleResponse t iv chall3 hs.2 c cMult
    ⟨delta, hs.1, response.1, response.2⟩

/-- The verifier's VOLE reconstruction from `chall_3`, the opening and the corrections
(`vole_reconstruct`), with the SHAKE hashes; `none` if the opening is malformed. -/
def ParamSet.voleReconstruct (p : ParamSet) (t : Tables) (iv chall3 decom c cMult : ByteArray) :
    Option VoleReconstruction :=
  p.voleReconstructWith (fun x => p.hash x 0 (3 * p.lambda / 8))
    (fun x => p.hash x 1 (2 * (p.lambda / 8))) t iv chall3 decom c cMult

end FAEST
