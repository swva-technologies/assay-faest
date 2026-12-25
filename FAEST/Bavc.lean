/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Hash

/-!
# The batch vector commitment

The batch all-but-one vector commitment of the specification (Section 4), as the reference
computes it (`bavc.c` at tag `v3.0.0`):

* one GGM tree of `2L - 1` nodes in heap order: node `0` is the root key, and node `α < L - 1`
  expands by `PRG(node α, iv, α)` to its children `2α + 1` and `2α + 2`;
* leaf `j` of the small tree `i` is the tree's node `posInTree i j`, which interleaves the `τ`
  small trees;
* each leaf commits to a seed and a commitment: for FAEST, `PRG(key, iv, i + L - 1)` gives
  `x₀ ‖ x₁` (`λ` and `3λ` bits), the seed is `x₀` and the commitment is `u·x₀ + x₁` in
  `F_{2^{3λ}}`, with `u = H0(iv)`; for FAEST-EM the seed is the key and the commitment is
  `PRG(key, iv, i + L - 1)` (`2λ` bits);
* `h = H1(H1(com of tree 0) ‖ … ‖ H1(com of tree τ-1))`;
* the opening of all leaves but one per small tree: the hidden leaves' commitments, then the
  roots of the subtrees that cover the other leaves, deepest node first, padded with zeros to
  `T_open` nodes, or nothing if more than `T_open` nodes are needed.

## Main definitions

* `FAEST.Bavc` — the prover's commitment state.
* `FAEST.ParamSet.bavcCommit` — the commitment.
* `FAEST.ParamSet.bavcOpen` — the opening.
* `FAEST.ParamSet.bavcKeys` — the verifier's keys of the GGM tree from an opening (`keysStep`,
  `expandStep`).
* `FAEST.ParamSet.bavcReconstructWith` — the verifier's reconstruction, the hashes as arguments.
* `FAEST.ParamSet.bavcReconstruct` — the verifier's reconstruction from an opening.
-/

@[expose] public section

namespace FAEST

/-- The prover's commitment state: the GGM tree's nodes, the leaves' seeds and commitments (in
the order of the small trees) and the commitment `h`. -/
structure Bavc where
  /-- The `2L - 1` nodes of the GGM tree in heap order. -/
  nodes : Array ByteArray
  /-- The seeds of the `L` leaves, small tree by small tree. -/
  seeds : Array ByteArray
  /-- The commitments of the `L` leaves, in the same order. -/
  coms : Array ByteArray
  /-- The commitment `h`. -/
  h : ByteArray

/-- The size in bytes of a leaf commitment: `3λ/8` for FAEST, `2λ/8` for FAEST-EM. -/
def ParamSet.comBytes (p : ParamSet) : Nat := p.nLeafCom * (p.lambda / 8)

/-- The node of the GGM tree that is leaf `j` of the small tree `i`. -/
def ParamSet.posInTree (p : ParamSet) (i j : Nat) : Nat :=
  let half := 2 ^ (p.k - 1)
  if j < half then p.leaves - 1 + p.tau * j + i
  else p.leaves - 1 + p.tau * half + p.tau1 * (j % half) + i

/-- The GGM tree from the root key. -/
def ParamSet.ggmNodes (p : ParamSet) (rootKey iv : ByteArray) : Array ByteArray := Id.run do
  let lb := p.lambda / 8
  let mut nodes : Array ByteArray := Array.mkEmpty (2 * p.leaves - 1)
  nodes := nodes.push rootKey
  for alpha in [0:p.leaves - 1] do
    let out := p.prg nodes[alpha]! iv alpha (2 * lb)
    nodes := (nodes.push (out.extract 0 lb)).push (out.extract lb (2 * lb))
  return nodes

/-- The seed and the commitment of a leaf with key `key` in the small tree `i`; `uhash` is
`H0(iv)` (unused for FAEST-EM). -/
def ParamSet.leafCommit (p : ParamSet) (key iv uhash : ByteArray) (i : Nat) :
    ByteArray × ByteArray :=
  let lb := p.lambda / 8
  let tweak := i + p.leaves - 1
  if p.em then (key, p.prg key iv tweak (2 * lb))
  else
    let buf := p.prg key iv tweak (4 * lb)
    let wide := p.wideField
    let com := wide.mul (bitsOf uhash) (bitsOf (buf.extract 0 lb)) ^^^
      bitsOf (buf.extract lb (4 * lb))
    (buf.extract 0 lb, bytesOf com (3 * lb))

/-- The seeds and commitments of the leaves of the small tree `i`, from the GGM tree's nodes. -/
def ParamSet.commitLeaves (p : ParamSet) (nodes : Array ByteArray) (iv uhash : ByteArray)
    (i : Nat) : List (ByteArray × ByteArray) :=
  (List.range (p.width i)).map fun j => p.leafCommit nodes[p.posInTree i j]! iv uhash i

/-- The concatenated commitments of a small tree's leaves. -/
def concatComs (leaves : List (ByteArray × ByteArray)) : ByteArray :=
  (leaves.map Prod.snd).foldl (· ++ ·) ByteArray.empty

/-- The batch vector commitment under the root key, with `H0` and `H1` given as functions:
`uhash = H0(iv)` (unused for FAEST-EM), the leaves of each small tree, and
`h = H1(H1(com_0) ‖ … ‖ H1(com_{τ-1}))` for the trees' concatenated commitments `com_i`. -/
def ParamSet.bavcCommitWith (p : ParamSet) (hash0 hash1 : ByteArray → ByteArray)
    (rootKey iv : ByteArray) : Bavc :=
  let nodes := p.ggmNodes rootKey iv
  let uhash := if p.em then ByteArray.empty else hash0 iv
  let trees := (List.range p.tau).map (p.commitLeaves nodes iv uhash)
  ⟨nodes, (trees.flatMap fun l => l.map Prod.fst).toArray,
    (trees.flatMap fun l => l.map Prod.snd).toArray,
    hash1 ((trees.map fun l => hash1 (concatComs l)).foldl (· ++ ·) ByteArray.empty)⟩

/-- The commitment of the batch vector commitment under the root key. -/
def ParamSet.bavcCommit (p : ParamSet) (rootKey iv : ByteArray) : Bavc :=
  p.bavcCommitWith (p.shakeHash 0) (p.shakeHash 1) rootKey iv

/-- The nodes on the paths from the hidden leaves to the root, and their number. -/
def ParamSet.hiddenPaths (p : ParamSet) (hidden : Array Nat) : Array Bool × Nat := Id.run do
  let mut s := Array.replicate (2 * p.leaves - 1) false
  let mut nh := 0
  for i in [0:p.tau] do
    let mut alpha := p.posInTree i hidden[i]!
    s := s.set! alpha true
    nh := nh + 1
    -- climb while the parent is unmarked; at most the tree's depth steps
    for _ in [0:2 * p.k + 2] do
      if alpha > 0 && !s[(alpha - 1) / 2]! then
        alpha := (alpha - 1) / 2
        s := s.set! alpha true
        nh := nh + 1
  return (s, nh)

/-- The opening of all leaves but `hidden[i]` of each small tree `i`: `none` when the cover
needs more than `T_open` nodes. -/
def ParamSet.bavcOpen (p : ParamSet) (vc : Bavc) (hidden : Array Nat) : Option ByteArray :=
  Id.run do
    let lb := p.lambda / 8
    let (s0, nh) := p.hiddenPaths hidden
    -- the reference computes `nh - 2τ + 1` in unsigned arithmetic, so a wrap also fails
    if nh + 1 < 2 * p.tau || nh + 1 > p.tOpen + 2 * p.tau then return none
    let mut out := ByteArray.empty
    for i in [0:p.tau] do
      out := out ++ vc.coms[p.leafOffset i + hidden[i]!]!
    let mut s := s0
    for r in [0:p.leaves - 1] do
      let i := p.leaves - 2 - r
      let l := s[2 * i + 1]!
      let rt := s[2 * i + 2]!
      s := s.set! i (l || rt)
      if l != rt then
        out := out ++ vc.nodes[2 * i + 1 + (if l then 1 else 0)]!
    let total := p.tau * p.comBytes + p.tOpen * lb
    return some (out ++ ByteArray.mk (Array.replicate (total - out.size) 0))

/-- One step of the verifier's walk over the internal nodes, from the last: node
`i = L - 2 - r`. If exactly one child is marked, the unmarked child's key is the next `λ/8` bytes
of the opening from `pos`, or the walk fails if the opening's nodes end at `stop`; then `i` is
marked if either child is. -/
def ParamSet.keysStep (p : ParamSet) (decom : ByteArray) (stop : Nat)
    (st : Option (Array Bool × Array ByteArray × Nat)) (r : Nat) :
    Option (Array Bool × Array ByteArray × Nat) :=
  st.bind fun st =>
    let i := p.leaves - 2 - r
    let l := st.1[2 * i + 1]!
    let rt := st.1[2 * i + 2]!
    let s := st.1.set! i (l || rt)
    if l != rt then
      if st.2.2 = stop then none
      else some (s, st.2.1.set! (2 * i + 1 + (if l then 1 else 0))
        (decom.extract st.2.2 (st.2.2 + p.lambda / 8)), st.2.2 + p.lambda / 8)
    else some (s, st.2.1, st.2.2)

/-- One step of the expansion: an unmarked internal node `i` gives its children's keys, the two
halves of `PRG(key_i, iv, i)`. -/
def ParamSet.expandStep (p : ParamSet) (iv : ByteArray) (s : Array Bool)
    (keys : Array ByteArray) (i : Nat) : Array ByteArray :=
  if !s[i]! then
    let out := p.prg keys[i]! iv i (2 * (p.lambda / 8))
    (keys.set! (2 * i + 1) (out.extract 0 (p.lambda / 8))).set! (2 * i + 2)
      (out.extract (p.lambda / 8) (2 * (p.lambda / 8)))
  else keys

/-- The verifier's keys of the GGM tree from an opening: the hidden leaves marked, then the walk
`keysStep`, which marks their ancestors and takes the unmarked siblings from the opening; `none`
if the opening has too few nodes or nonzero padding. Then every unmarked internal node is
expanded (`expandStep`), first to last. The keys of the hidden paths stay empty. -/
def ParamSet.bavcKeys (p : ParamSet) (decom : ByteArray) (hidden : Array Nat)
    (iv : ByteArray) : Option (Array ByteArray) :=
  let n := 2 * p.leaves - 1
  let s := (List.range p.tau).foldl (fun s i => s.set! (p.posInTree i hidden[i]!) true)
    (Array.replicate n false)
  let start := p.tau * p.comBytes
  let stop := start + p.tOpen * (p.lambda / 8)
  ((List.range (p.leaves - 1)).foldl (p.keysStep decom stop)
      (some (s, Array.replicate n ByteArray.empty, start))).bind fun st =>
    if (decom.extract st.2.2 stop).data.any (· != 0) then none
    else some ((List.range (p.leaves - 1)).foldl (p.expandStep iv st.1) st.2.1)

/-- The verifier's leaves, small tree by small tree, each expanded once: the seed and the
commitment of leaf `j` of tree `i` from its key at `leafOffset i + j`, and two empty strings for
the hidden leaves. -/
def ParamSet.treeLeaves (p : ParamSet) (hidden : Array Nat) (keys : Array ByteArray)
    (iv uhash : ByteArray) : Array (ByteArray × ByteArray) :=
  ((List.range p.tau).flatMap fun i => (List.range (p.width i)).map fun j =>
    if j = hidden[i]! then (ByteArray.empty, ByteArray.empty)
    else p.leafCommit keys[p.posInTree i j]! iv uhash i).toArray

/-- The commitments of the small tree `i` read from the expanded leaves, the hidden leaf's from
the opening. -/
def ParamSet.treeComsOf (p : ParamSet) (decom : ByteArray) (hidden : Array Nat)
    (leaves : Array (ByteArray × ByteArray)) (i : Nat) : ByteArray :=
  ((List.range (p.width i)).map fun j =>
    if j = hidden[i]! then decom.extract (i * p.comBytes) ((i + 1) * p.comBytes)
    else leaves[p.leafOffset i + j]!.2).foldl (· ++ ·) ByteArray.empty

/-- The commitments of the small tree `i` as the verifier hashes them: leaf `j`'s commitment
from its key, the hidden leaf's from the opening. -/
def ParamSet.treeComs (p : ParamSet) (decom : ByteArray) (hidden : Array Nat)
    (keys : Array ByteArray) (iv uhash : ByteArray) (i : Nat) : ByteArray :=
  ((List.range (p.width i)).map fun j =>
    if j = hidden[i]! then decom.extract (i * p.comBytes) ((i + 1) * p.comBytes)
    else (p.leafCommit keys[p.posInTree i j]! iv uhash i).2).foldl (· ++ ·) ByteArray.empty

/-- The verifier's leaf seeds, small tree by small tree; the hidden leaves' seeds are empty. -/
def ParamSet.treeSeeds (p : ParamSet) (hidden : Array Nat) (keys : Array ByteArray)
    (iv uhash : ByteArray) : Array ByteArray :=
  ((List.range p.tau).flatMap fun i => (List.range (p.width i)).map fun j =>
    if j = hidden[i]! then ByteArray.empty
    else (p.leafCommit keys[p.posInTree i j]! iv uhash i).1).toArray

/-- The verifier's reconstruction from an opening with the hashes `H0` (the leaf hash's key
`H0(iv)`) and `H1` (the commitments' hash) as functions: the commitment `h` and the seeds of
the leaves (small tree by small tree; the hidden leaves' seeds are empty), or `none` if the
opening has too few nodes or nonzero padding. Each leaf is expanded once (`treeLeaves`); as
`treeComs` and `treeSeeds` it is `bavcReconstructWith_eq`. -/
def ParamSet.bavcReconstructWith (p : ParamSet) (hash0 hash1 : ByteArray → ByteArray)
    (decom : ByteArray) (hidden : Array Nat) (iv : ByteArray) :
    Option (ByteArray × Array ByteArray) :=
  (p.bavcKeys decom hidden iv).map fun keys =>
    let uhash := if p.em then ByteArray.empty else hash0 iv
    let leaves := p.treeLeaves hidden keys iv uhash
    (hash1 (((List.range p.tau).map fun i =>
        hash1 (p.treeComsOf decom hidden leaves i)).foldl (· ++ ·) ByteArray.empty),
      leaves.map Prod.fst)

/-- The verifier's reconstruction from an opening (`bavc_reconstruct`): `bavcReconstructWith`
with `H0 = SHAKE(· ‖ 0)` to `3λ` bits and `H1 = SHAKE(· ‖ 1)` to `2λ` bits. -/
def ParamSet.bavcReconstruct (p : ParamSet) (decom : ByteArray) (hidden : Array Nat)
    (iv : ByteArray) : Option (ByteArray × Array ByteArray) :=
  p.bavcReconstructWith (fun x => p.hash x 0 (3 * p.lambda / 8))
    (fun x => p.hash x 1 (2 * (p.lambda / 8))) decom hidden iv

end FAEST
