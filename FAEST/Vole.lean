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

/-- The small VOLE of tree `i` from its leaf seeds: `(u_i, [v_0, …, v_{depth-1}])`. -/
def ParamSet.convertToVole (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (i : Nat) :
    Nat × Array Nat := Id.run do
  let outBytes := (p.ellHat + 7) / 8
  let tweak := i ^^^ 2 ^ 31
  let mut r : Array Nat := seeds.map fun sd => bitsOf (p.prg sd iv tweak outBytes)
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

/-- `H5(iv, e, L)`: the two-byte gate hash, as a 16-bit vector. -/
def ParamSet.gateHash (p : ParamSet) (iv : ByteArray) (e l : Nat) : Nat :=
  bitsOf (p.hash (iv ++ u32le e ++ bytesOf l (p.lambda / 8)) 5 2)

/-- The prover's VOLE commitment under the root key, with the CRT tables `t`. -/
def ParamSet.voleCommit (p : ParamSet) (t : Tables) (rootKey iv : ByteArray) :
    VoleCommitment := Id.run do
  let lam := p.lambda
  let ellBytes := p.ell / 8
  let nd := lam - p.wGrind
  let nMultBytes := (p.nMult + 7) / 8
  let bavc := p.bavcCommit rootKey iv
  -- the small VOLEs
  let mut us : Array Nat := #[]
  let mut vRowsRaw : Array Nat := #[]
  for i in [0:p.tau] do
    let off := p.leafOffset i
    let (ui, vi) := p.convertToVole iv (bavc.seeds.extract off (off + p.width i)) i
    us := us.push ui
    vRowsRaw := vRowsRaw ++ vi
  let cols := columnsOf vRowsRaw p.ellHat
  let u := slice us[0]! 0 p.ell
  let mut c := ByteArray.empty
  for i in [1:p.tau] do
    c := c ++ bytesOf (u ^^^ slice us[i]! 0 p.ell) ellBytes
  -- the masks
  let uHiAll := bitsOf (p.prg rootKey iv (2 ^ 31 - 1) ((nMaskCount * p.wGrind + 7) / 8))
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
  -- the gates
  let mut cMultM : Array Nat := uBar.map fun ub => matMulTbl t.f ub p.nMult
  let mut gates : Array Nat := Array.replicate nMaskCount 0
  for e in [0:p.nMult] do
    let le0 := (bits t.g[e]!).foldl (fun acc r => if r < nd then acc ^^^ slice vRowsRaw[r]! 0 lam
      else acc) 0
    let vt := p.gateHash iv e le0
    let h1 := p.gateHash iv e (le0 ^^^ slice u 0 lam)
    for m in [0:nMaskCount] do
      if bit vt m then gates := gates.modify m (· ||| (1 <<< e))
      if bit (vt ^^^ h1) m then cMultM := cMultM.modify m (· ^^^ (1 <<< e))
  let vBar := (Array.range nMaskCount).map fun m =>
    matMulTbl t.wTree rTilde[m]! lam ^^^ matMulTbl t.wGate gates[m]! lam
  let cMult := cMultM.foldl (fun acc x => acc ++ bytesOf x nMultBytes) ByteArray.empty
  -- the CRT lift of the columns of `V`
  let lifted := (cols.extract 0 p.ell).map fun col => matMulTbl t.wCrt col nd
  return ⟨bavc, c, cMult, u, lifted, uBar, vBar⟩

end FAEST
