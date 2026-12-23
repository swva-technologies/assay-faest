/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.GgmView
public import FAEST.ByteGrind
public import FAEST.LeafCommitBinding

/-!
# Signing from the GGM tree's view

The signer reads the GGM tree only through the view of `FAEST.ParamSet.ggmTree` at the hidden
leaves: the nodes off the hidden paths, the masks' high bits, the hidden leaves' commitments and
the hidden seeds' expansions. The batch vector commitment computed from the view (`bavcViewBy`) is
the real one with the nodes on the hidden paths blanked, which the opening never reads, and the
small VOLEs computed from the view's expansions are the real ones. So the programming signer, its
grinding drawn first, samples the view (`grindFirstSigner_evalDistEq`), and by Assay's keyed-tree
hybrid the real view gives way to uniform strings depth by depth, at the PRG's multi-key
challenge advantages (`signerGame_grindFirstSigner_le`).

## Main definitions

* `FAEST.ParamSet.bavcViewBy` — the batch vector commitment from a view of the GGM tree.
* `FAEST.ParamSet.treeSignerStart`, `FAEST.ParamSet.treeSignerFinish`, `FAEST.ParamSet.treeView`
  — the signer around a sampled view.

## Main statements

* `FAEST.ParamSet.bavcCommitBy_eq_bavcViewBy` — on the real view, it is the batch vector
  commitment with other nodes.
* `FAEST.ParamSet.grindOutput_congr_nodes` — the grinding output ignores the nodes on the hidden
  paths.
* `FAEST.ParamSet.smallVoles_eq_viewExps` — the small VOLEs from the view's expansions.
* `FAEST.ParamSet.grindFirstSigner_evalDistEq` — the programming signer samples the view.
* `FAEST.ParamSet.signerGame_grindFirstSigner_le` — the PRG hybrid for the signer.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Assay.RandomOracle

variable (p : ParamSet) (hash5 : ByteArray → ByteArray)

/-! ## The batch vector commitment and the small VOLEs from a view -/

/-- The seeds and commitments of the small tree `i`'s leaves, from a view: a hidden leaf has no
seed and the commitment the view shows; another leaf's comes from its key. -/
def ParamSet.viewLeaves (iv : ByteArray) (hidden : Array ℕ) (V : TreeView p.TreeKey ByteArray)
    (uhash : ByteArray) (i : ℕ) : List (ByteArray × ByteArray) :=
  (List.range (p.width i)).map fun j =>
    if (p.hiddenPaths hidden).1[p.posInTree i j]! then
      (ByteArray.empty, (V (p.posInTree i j)).2.headD ByteArray.empty)
    else if p.em then p.leafCommit (p.viewKey iv hidden V (p.posInTree i j)) iv uhash i
    else p.leafCommitOfExp (p.leafExpansion (p.viewKey iv hidden V (p.posInTree i j)) iv i) uhash

/-- The node of the keyed tree that shows a hidden leaf `α`'s expansion for the small VOLEs: the
leaf's left child for FAEST, the leaf itself for FAEST-EM. -/
def ParamSet.expNode (α : ℕ) : ℕ := if p.em then α else 2 * α + 1

/-- The expansion among what that node shows: its only output for FAEST, the second (after the
commitment) for FAEST-EM. -/
def ParamSet.expOf (l : List ByteArray) : ByteArray :=
  if p.em then l.getD 1 ByteArray.empty else l.headD ByteArray.empty

/-- A leaf's seed from its key in the small tree `i`: the first `λ` bits of its expansion for
FAEST, the key itself for FAEST-EM. -/
def ParamSet.seedOfKey (key iv : ByteArray) (i : ℕ) : ByteArray :=
  if p.em then key else (p.leafExpansion key iv i).extract 0 (p.lambda / 8)

/-- The leaves' expansions for the small VOLE of tree `i`, from a view: a hidden seed's as the
view shows it; another leaf's from its key. -/
def ParamSet.viewExps (iv : ByteArray) (hidden : Array ℕ) (V : TreeView p.TreeKey ByteArray)
    (i : ℕ) : Array ℕ :=
  (Array.range (p.width i)).map fun j =>
    if (p.hiddenPaths hidden).1[p.posInTree i j]! then
      bitsOf (p.expOf (V (p.expNode (p.posInTree i j))).2)
    else bitsOf (p.prg (p.seedOfKey (p.viewKey iv hidden V (p.posInTree i j)) iv i) iv
      (i ^^^ 2 ^ 31) p.voleBytes)

/-- The GGM tree's nodes from a view: blank on the hidden paths. -/
def ParamSet.viewNodes (iv : ByteArray) (hidden : Array ℕ) (V : TreeView p.TreeKey ByteArray) :
    Array ByteArray :=
  ((List.range (2 * (p.leaves - 1) + 1)).map (p.viewKey iv hidden V)).toArray

/-- The masks' high bits, from a view: what it shows at the root. -/
def ParamSet.viewHi (V : TreeView p.TreeKey ByteArray) : ByteArray :=
  (V 0).2.headD ByteArray.empty

section generic

variable {m : Type → Type} [Monad m] (byteQ : (q : _) → m (p.byteSpec.Range q))

/-- The leaf hash's key as the signer gets it: `H0(iv)` asked through `byteQ` for FAEST, none
(the empty string) for FAEST-EM, whose leaf commitments are not hashed. -/
def ParamSet.uhashBy (iv : ByteArray) : m ByteArray :=
  if p.em then pure ByteArray.empty else (fun u => u.1) <$> byteQ (.inl (.inl iv))

/-- **The batch vector commitment from a view of the GGM tree**, with the leaf hash's key `uhash`
given and `H1` asked through `byteQ` as in `bavcCommitBy`: `H1` of each small tree's
commitments, `h = H1` of their concatenation; the nodes blank on the hidden paths, the hidden
leaves without seeds. -/
def ParamSet.bavcViewBy (iv : ByteArray) (hidden : Array ℕ) (uhash : ByteArray)
    (V : TreeView p.TreeKey ByteArray) : m Bavc := do
  let trees := (List.range p.tau).map (p.viewLeaves iv hidden V uhash)
  let ys ← trees.mapM fun l => byteQ (.inl (.inr (concatComs l)))
  let h ← byteQ (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
  return ⟨p.viewNodes iv hidden V, (trees.flatMap fun l => l.map Prod.fst).toArray,
    (trees.flatMap fun l => l.map Prod.snd).toArray, h.1⟩

end generic

/-! ## On the real view -/

section real

variable {p}

/-- A node of the GGM tree. -/
theorem ParamSet.getElem!_ggmNodes (hp : p ∈ allParamSets) (rootKey iv : ByteArray) {β : ℕ}
    (hβ : β < 2 * p.leaves - 1) : (p.ggmNodes rootKey iv)[β]! = p.nodeVal rootKey iv β := by
  have hL := tau_pos_two_le_leaves p hp
  rw [p.ggmNodes_eq_map, Assay.getElem!_toArray_map_range]
  simp only [show β < 2 * (p.leaves - 1) + 1 by omega, ↓reduceIte]

/-- **The real view's commitments are the tree's**, on FAEST's parameter sets. -/
theorem ParamSet.commitLeaves_snd_eq_viewLeaves (hp : p ∈ allParamSets)
    (iv : ByteArray) {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    (k : p.TreeKey) (uhash : ByteArray) {i : ℕ} (hi : i < p.tau) :
    (p.commitLeaves (p.ggmNodes k.1 iv) iv uhash i).map Prod.snd =
      (p.viewLeaves iv hidden ((p.ggmTree iv hidden uhash).realView 0 k) uhash i).map
        Prod.snd := by
  -- Strategy: leaf by leaf, the node is `nodeVal`; a marked leaf shows its commitment, an
  -- unmarked one has its key in the view.
  simp only [ParamSet.commitLeaves, ParamSet.viewLeaves, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < p.width i := List.mem_range.mp hj
  have hlt := p.posInTree_lt hi hj'
  simp only [Function.comp_apply, p.getElem!_ggmNodes hp _ _ hlt]
  split_ifs with hm hem
  · cases hem : p.em
    · rw [leafCommit_eq hem, p.realView_ggmTree_markedLeaf hp hem iv hpc k hi hj' hm]
      rfl
    · rw [p.realView_ggmTree_markedLeaf_em hp hem iv hpc k hi hj' hm, leafCommit_em hem]
      rfl
  · rw [p.viewKey_realView iv hidden k hpc _ hlt (by simpa using hm)]
  · rw [p.viewKey_realView iv hidden k hpc _ hlt (by simpa using hm),
      leafCommit_eq (by simpa using hem)]
    rfl

/-- The concatenated commitments read only the commitments. -/
theorem concatComs_congr {l l' : List (ByteArray × ByteArray)}
    (h : l.map Prod.snd = l'.map Prod.snd) : concatComs l = concatComs l' := by
  unfold concatComs; rw [h]

/-- The batch vector commitment asks the leaf hash's key first. -/
theorem ParamSet.bavcCommitBy_eq_uhashBy {m : Type → Type} [Monad m] [LawfulMonad m]
    (byteQ : (q : _) → m (p.byteSpec.Range q)) (rootKey iv : ByteArray) :
    p.bavcCommitBy byteQ rootKey iv = (p.uhashBy byteQ iv >>= fun uhash => do
      let trees := (List.range p.tau).map (p.commitLeaves (p.ggmNodes rootKey iv) iv uhash)
      let ys ← trees.mapM fun l => byteQ (.inl (.inr (concatComs l)))
      let h ← byteQ (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
      return ⟨p.ggmNodes rootKey iv, (trees.flatMap fun l => l.map Prod.fst).toArray,
        (trees.flatMap fun l => l.map Prod.snd).toArray, h.1⟩) := by
  unfold ParamSet.bavcCommitBy ParamSet.uhashBy
  cases p.em <;> simp

/-- **The batch vector commitment is the one from the real view**, after the leaf hash's key,
with the tree's nodes and seeds, on FAEST's parameter sets. -/
theorem ParamSet.bavcCommitBy_eq_bavcViewBy {m : Type → Type} [Monad m] [LawfulMonad m]
    (byteQ : (q : _) → m (p.byteSpec.Range q)) (hp : p ∈ allParamSets)
    (iv : ByteArray) {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    (k : p.TreeKey) :
    p.bavcCommitBy byteQ k.1 iv = (p.uhashBy byteQ iv >>= fun u =>
      (fun b => Bavc.mk (p.ggmNodes k.1 iv)
          (((List.range p.tau).map (p.commitLeaves (p.ggmNodes k.1 iv) iv u)).flatMap
            fun l => l.map Prod.fst).toArray b.coms b.h) <$>
        p.bavcViewBy byteQ iv hidden u ((p.ggmTree iv hidden u).realView 0 k)) := by
  -- Strategy: the `H1` queries read the commitments only, which agree tree by tree.
  rw [p.bavcCommitBy_eq_uhashBy]
  simp only [ParamSet.bavcViewBy, map_bind, map_pure]
  refine bind_congr fun u => ?_
  have htrees : ∀ i ∈ List.range p.tau,
      (p.commitLeaves (p.ggmNodes k.1 iv) iv u i).map Prod.snd =
        (p.viewLeaves iv hidden ((p.ggmTree iv hidden u).realView 0 k) u i).map Prod.snd :=
    fun i hi => p.commitLeaves_snd_eq_viewLeaves hp iv hpc k u (List.mem_range.mp hi)
  have hys : ((List.range p.tau).map (p.commitLeaves (p.ggmNodes k.1 iv) iv u)).mapM
      (fun l => byteQ (.inl (.inr (concatComs l)))) =
      ((List.range p.tau).map
        (p.viewLeaves iv hidden ((p.ggmTree iv hidden u).realView 0 k) u)).mapM
      (fun l => byteQ (.inl (.inr (concatComs l)))) := by
    have key : ∀ L : List (List (ByteArray × ByteArray)),
        L.mapM (fun l => byteQ (.inl (.inr (concatComs l)))) =
          (L.map concatComs).mapM (fun x => byteQ (.inl (.inr x))) := fun L => by
      rw [List.mapM_map]; rfl
    have hc : ((List.range p.tau).map (p.commitLeaves (p.ggmNodes k.1 iv) iv u)).map
        concatComs = ((List.range p.tau).map
          (p.viewLeaves iv hidden ((p.ggmTree iv hidden u).realView 0 k) u)).map concatComs := by
      simp only [List.map_map]
      exact List.map_congr_left fun i hi => concatComs_congr (htrees i hi)
    rw [key, key, hc]
  have hcoms : ((List.range p.tau).map (p.commitLeaves (p.ggmNodes k.1 iv) iv u)).flatMap
      (fun l => l.map Prod.snd) =
      ((List.range p.tau).map
        (p.viewLeaves iv hidden ((p.ggmTree iv hidden u).realView 0 k) u)).flatMap
      (fun l => l.map Prod.snd) := by
    simp only [List.flatMap_map]
    exact List.flatMap_congr htrees
  rw [hys, hcoms]

/-- **The real view's nodes are the tree's off the hidden paths.** -/
theorem ParamSet.viewNodes_realView (hp : p ∈ allParamSets) (iv : ByteArray) {hidden : Array ℕ}
    (hpc : ParentClosed (p.hiddenPaths hidden).1) (k : p.TreeKey) (uhash : ByteArray) (c : ℕ)
    (hc : (p.hiddenPaths hidden).1[c]! = false) :
    (p.viewNodes iv hidden ((p.ggmTree iv hidden uhash).realView 0 k))[c]! =
      (p.ggmNodes k.1 iv)[c]! := by
  have hL := tau_pos_two_le_leaves p hp
  rw [ParamSet.viewNodes, p.ggmNodes_eq_map, Assay.getElem!_toArray_map_range,
    Assay.getElem!_toArray_map_range]
  split_ifs with h
  · exact p.viewKey_realView iv hidden k hpc c (by omega) hc
  · rfl

/-- **The real view shows the masks' high bits.** -/
theorem ParamSet.viewHi_realView (hp : p ∈ allParamSets) (iv : ByteArray) {hidden : Array ℕ}
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1)
    (hpc : ParentClosed (p.hiddenPaths hidden).1) (k : p.TreeKey) (uhash : ByteArray) :
    p.viewHi ((p.ggmTree iv hidden uhash).realView 0 k) = p.prg k.1 iv (2 ^ 31 - 1) p.hiBytes := by
  simp [ParamSet.viewHi, p.realView_ggmTree_root hp iv hvalid hpc k]

/-- The small VOLEs read the leaf expansions only of the `τ` trees. -/
theorem ParamSet.smallVolesOf_congr {r r' : ℕ → Array ℕ} (h : ∀ i < p.tau, r i = r' i) :
    p.smallVolesOf r = p.smallVolesOf r' := by
  unfold ParamSet.smallVolesOf
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, map_pure,
    List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact List.foldl_ext _ _ _ fun acc i hi => by rw [h i (List.mem_range.mp hi)]

/-- **The small VOLEs of the tree's seeds are the ones from the real view**: a hidden seed's
expansion is the one the view shows, another's comes from its key, on FAEST's parameter sets. -/
theorem ParamSet.smallVoles_eq_viewExps (hp : p ∈ allParamSets)
    (iv : ByteArray) {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    (k : p.TreeKey) (uhash : ByteArray) :
    p.smallVoles iv (((List.range p.tau).map (p.commitLeaves (p.ggmNodes k.1 iv) iv uhash)).flatMap
        fun l => l.map Prod.fst).toArray =
      p.smallVolesOf (p.viewExps iv hidden ((p.ggmTree iv hidden uhash).realView 0 k)) := by
  -- Strategy: tree by tree, the seeds' block is the tree's seeds; leaf by leaf, as in
  -- `commitLeaves_snd_eq_viewLeaves`, with the hidden seed's expansion shown below the leaf.
  rw [p.smallVoles_eq_smallVolesOf]
  refine p.smallVolesOf_congr fun i hi => ?_
  let g : ℕ → List ByteArray := fun t => (p.commitLeaves (p.ggmNodes k.1 iv) iv uhash t).map
    Prod.fst
  have hlen : ∀ t, (g t).length = p.width t := by simp [g, ParamSet.commitLeaves]
  have hoff : p.leafOffset i = ((List.range i).map fun t => (g t).length).sum := by
    simp only [hlen]; exact p.leafOffset_eq_sum i
  have hblock : (((List.range p.tau).map (p.commitLeaves (p.ggmNodes k.1 iv) iv uhash)).flatMap
      fun l => l.map Prod.fst).toArray.extract (p.leafOffset i) (p.leafOffset i + p.width i) =
        (g i).toArray := by
    rw [List.flatMap_map, hoff, ← hlen i]
    exact Assay.Kat.Bytes.extract_toArray_flatMap_range g hi
  simp only [hblock]
  apply Array.ext
  · simp [ParamSet.viewExps, hlen]
  · intro j h1 h2
    have hj : j < p.width i := by simpa [hlen] using h1
    have hlt := p.posInTree_lt hi hj
    simp only [Array.getElem_map, Array.getElem_range, ParamSet.viewExps]
    have hseed : (g i).toArray[j]! =
        (p.leafCommit (p.nodeVal k.1 iv (p.posInTree i j)) iv uhash i).1 := by
      simp [g, ParamSet.commitLeaves, getElem!_def, hj]
      rw [← getElem!_def, p.getElem!_ggmNodes hp _ _ hlt]
    rw [hseed]
    cases hem : p.em
    · rw [leafCommit_eq hem]
      simp only [ParamSet.expNode, ParamSet.expOf, ParamSet.seedOfKey, hem, Bool.false_eq_true,
        ↓reduceIte]
      split_ifs with hm
      · rw [p.realView_ggmTree_seed hp hem iv hpc k hi hj hm]
        rfl
      · rw [p.viewKey_realView iv hidden k hpc _ hlt (by simpa using hm)]
    · rw [leafCommit_em hem]
      simp only [ParamSet.expNode, ParamSet.expOf, ParamSet.seedOfKey, hem, ↓reduceIte]
      split_ifs with hm
      · rw [p.realView_ggmTree_markedLeaf_em hp hem iv hpc k hi hj hm]
        rfl
      · rw [p.viewKey_realView iv hidden k hpc _ hlt (by simpa using hm)]

end real

/-! ## The opening and the challenge phase ignore the nodes on the hidden paths -/

/-- The hidden leaves of a grinding outcome: those of the accepted challenge, or of the empty
challenge if there is none. -/
def ParamSet.grindHidden (g : Option (ByteArray × ℕ)) : Array ℕ :=
  p.decodeChallenge ((g.map Prod.fst).getD ByteArray.empty)

/-- The hidden leaves of a grinding outcome are in the tree. -/
theorem ParamSet.grindHidden_valid (g : Option (ByteArray × ℕ)) :
    ∀ i < p.tau, p.posInTree i (p.grindHidden g)[i]! < 2 * p.leaves - 1 :=
  fun i hi => p.posInTree_lt hi (decodeChallenge_lt p _ i hi)

/-- **The grinding output ignores the nodes on the hidden paths.** -/
theorem ParamSet.grindOutput_congr_nodes {b b' : Bavc} (g : Option (ByteArray × ℕ))
    (hcoms : b.coms = b'.coms)
    (hn : ∀ c : ℕ, (p.hiddenPaths (p.grindHidden g)).1[c]! = false → b.nodes[c]! = b'.nodes[c]!) :
    p.grindOutput b g = p.grindOutput b' g := by
  cases g with
  | none => rfl
  | some a =>
    have hv := p.grindHidden_valid (some a)
    simp only [ParamSet.grindHidden, Option.map_some, Option.getD_some] at hv hn
    simp only [ParamSet.grindOutput, Option.bind_some, ParamSet.grindOpen]
    rw [p.bavcOpen_congr_nodes hv hcoms hn]

section respond

variable (t : Crt.Tables) {m : Type → Type} [Monad m] (byteQ : (q : _) → m (p.byteSpec.Range q))

/-- **The challenge phase of signing from the small VOLEs and the gate hashes**: `respondGrindBy`
with `μ`, `iv_pre`, the masks' high bits `hi`, the batch vector commitment, the small VOLEs `sv`
and the gate hashes `gv` (`gateValues`) given. -/
def ParamSet.respondGvBy (sk mu ivPre hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) (g : Option (ByteArray × ℕ)) :
    m (ByteArray × ByteArray) :=
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let witness := p.extendWitness owfKey owfIn
  let vc := p.voleCommitG t hi bavc sv gv
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (uBits ++ vc.uBar))
  let vTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let a := fun c2 : p.ChallengeRest =>
    p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut c2.1
  let a1toi := fun c2 : p.ChallengeRest => p.elemsBytes ((a c2).extract 1 7)
  p.grindPhase byteQ
    (mu ++ bavc.h ++ vc.c ++ vc.cMult ++ ivPre)
    (fun c1 => c1.1 ++ uTilde c1 ++ vTilde c1 ++ d) bavc
    (fun _ c2 => c2.1 ++ bytesOf (a c2)[0]! lb ++ a1toi c2)
    (fun c1 c2 out => match out with
      | some (decom, chall3, ctr) =>
        vc.c ++ vc.cMult ++ uTilde c1 ++ d ++ a1toi c2 ++ decom ++ chall3 ++ ivPre ++ u32le ctr
      | none => ByteArray.empty) g

/-- **The challenge phase of signing from the small VOLEs**: `respondGrindBy` with `μ`, `iv_pre`,
the masks' high bits `hi`, the IV, the batch vector commitment and the small VOLEs `sv` given. -/
def ParamSet.respondSvBy (sk mu ivPre hi iv : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (g : Option (ByteArray × ℕ)) : m (ByteArray × ByteArray) :=
  p.respondGvBy t byteQ sk mu ivPre hi bavc sv (p.gateValues hash5 t iv sv) g

/-- **The challenge phase of signing from the masks' high bits**: `respondGrindBy` with `μ`,
`iv_pre`, the high bits `hi`, the IV and the batch vector commitment given. -/
def ParamSet.respondHiBy (sk mu ivPre hi iv : ByteArray) (bavc : Bavc)
    (g : Option (ByteArray × ℕ)) : m (ByteArray × ByteArray) :=
  p.respondSvBy hash5 t byteQ sk mu ivPre hi iv bavc (p.smallVoles iv bavc.seeds) g

/-- The challenge phase of signing reads the root key only through the masks' high bits. -/
theorem ParamSet.respondGrindBy_eq_respondHiBy (sk : ByteArray)
    (cm : ByteArray × ByteArray × ByteArray × Bavc) (g : Option (ByteArray × ℕ)) :
    p.respondGrindBy hash5 t byteQ sk cm g =
      p.respondHiBy hash5 t byteQ sk cm.1 (cm.2.1.extract (p.lambda / 8) (p.lambda / 8 + ivBytes))
        (p.prg (cm.2.1.extract 0 (p.lambda / 8)) cm.2.2.1 (2 ^ 31 - 1) p.hiBytes) cm.2.2.1
        cm.2.2.2 g :=
  rfl

/-- **The challenge phase reads the batch vector commitment only through `h` and the grinding
output.** -/
theorem ParamSet.respondSvBy_congr (sk mu ivPre hi iv : ByteArray) {b b' : Bavc}
    (sv : Array ℕ × Array ℕ) (g : Option (ByteArray × ℕ)) (hh : b.h = b'.h)
    (hg : p.grindOutput b g = p.grindOutput b' g) :
    p.respondSvBy hash5 t byteQ sk mu ivPre hi iv b sv g = p.respondSvBy hash5 t byteQ sk mu ivPre
        hi iv b' sv g := by
  obtain ⟨n, sd, cs, h⟩ := b
  obtain ⟨n', sd', cs', h'⟩ := b'
  simp only at hh
  subst hh
  simp only [ParamSet.respondSvBy, ParamSet.respondGvBy, ParamSet.grindPhase, hg]
  rfl

end respond

/-! ## The programming signer samples the tree's view -/

section signer

variable (t : Crt.Tables)

/-- `H3` is uniform under the programming signer's oracles. -/
@[simp] theorem ParamSet.simulateQ_progSignImpl_randQuery (x : ByteArray) :
    simulateQ p.progSignImpl (p.randQuery x) =
      StateT.mk fun c => (fun u => (u, c)) <$> ($ᵗ p.RandValue) := by
  simp [ParamSet.randQuery, ParamSet.progSignImpl]

/-- `H3` as the programming signer answers it: uniform, the cache untouched. -/
noncomputable def ParamSet.uniformRand (_x : ByteArray) :
    StateT p.byteSpec.QueryCache ProbComp p.RandValue :=
  StateT.mk fun c => (fun u => (u, c)) <$> ($ᵗ p.RandValue)

/-- Signing with the grinding outcome given commutes with the programming signer's oracles. -/
theorem ParamSet.simulateQ_progSignImpl_signGrindBy (sk msg : ByteArray)
    (g : Option (ByteArray × ℕ)) :
    simulateQ p.progSignImpl (p.signGrindBy hash5 t p.cmaQuery p.randQuery sk msg g) =
      p.signGrindBy hash5 t p.progQuery p.uniformRand sk msg g := by
  simp only [ParamSet.signGrindBy, simulateQ_bind, p.simulateQ_commitBy,
    p.simulateQ_progSignImpl_cmaQuery, p.simulateQ_progSignImpl_randQuery]
  refine bind_congr fun cm => ?_
  simp only [ParamSet.respondGrindBy, ParamSet.grindPhase, simulateQ_bind, simulateQ_pure,
    p.simulateQ_progSignImpl_cmaQuery]

/-- What the tree-sampling signer keeps between its start and its finish: the grinding draws,
`μ`, `iv_pre`, the IV, the leaf hash's key `uhash` (`uhashBy`: `H0(iv)` for FAEST, empty for
FAEST-EM), the signer's cache and the hash cache after it. -/
abbrev ParamSet.TreeSignerState : Type :=
  (Option (ByteArray × ℕ) × List p.RawChallenge) × ByteArray × ByteArray × ByteArray ×
    ByteArray × p.cmaSpec.QueryCache × p.byteSpec.QueryCache

/-- **The start of the tree-sampling signer**: the grinding draws, then `μ`, a fresh `iv_pre`, the
IV and the leaf hash's key `uhash` (`uhashBy`) from the hash cache; the public input is the IV, the hidden leaves and
`uhash`. -/
noncomputable def ParamSet.treeSignerStart (sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState) := do
  let g ← p.grindDraw grindFuel 0
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let mu ← (p.progQuery (.inr (.mu, owfIn ++ owfOut ++ msg))).run c.fst
  let ivPre ← $ᵗ {b : ByteArray // b.size = ivBytes}
  let iv ← (p.progQuery (.inr (.iv, ivPre.1 ++ mu.1.1))).run mu.2
  let u ← (p.uhashBy p.progQuery iv.1.1).run iv.2
  pure ((iv.1.1, p.grindHidden g.1, u.1), (g, mu.1.1, ivPre.1, iv.1.1, u.1, c, u.2))

/-- **The GGM tree's real view** at an IV, hidden leaves and `uhash`, from a uniform root key. -/
noncomputable def ParamSet.treeView (z : ByteArray × Array ℕ × ByteArray) :
    ProbComp (TreeView p.TreeKey ByteArray) := do
  let k ← $ᵗ p.TreeKey
  pure ((p.ggmTree z.1 z.2.1 z.2.2).realView 0 k)

/-- **The finish of the tree-sampling signer, from the gate hashes**: `treeSignerFinish` with the
gate hashes `gv` given. -/
noncomputable def ParamSet.treeSignerFinishGv (sk : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (gv : Array (ℕ × ℕ)) :
    ProbComp (ByteArray × p.cmaSpec.QueryCache) :=
  (fun z => (z.1, p.withByte s.2.2.2.2.2.1 z.2)) <$> (do
    let r ← (do
      let bavc ← p.bavcViewBy p.progQuery s.2.2.2.1 (p.grindHidden s.1.1) s.2.2.2.2.1 V
      p.respondGvBy t p.progQuery sk s.2.1 s.2.2.1 (p.viewHi V) bavc
        (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) gv s.1.1).run
        s.2.2.2.2.2.2
    pure (r.1.1, p.writeGrind r.1.2 0 s.1.2 r.2))

/-- **The finish of the tree-sampling signer**, from a view of the GGM tree: the batch vector
commitment from the view, the challenge phase from the masks' high bits and the small VOLEs it
shows, the grinding draws written into the cache. -/
noncomputable def ParamSet.treeSignerFinish (sk : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) : ProbComp (ByteArray × p.cmaSpec.QueryCache) :=
  p.treeSignerFinishGv t sk s V
    (p.gateValues hash5 t s.2.2.2.1 (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)))

/-- **The pointwise step**: on the real view at a root key, after `H0(iv)`, the batch vector
commitment and the challenge phase from the view are the real ones. -/
theorem ParamSet.bavcCommitBy_bind_respondHiBy (hp : p ∈ allParamSets)
    (sk mu ivPre iv : ByteArray) (g : Option (ByteArray × ℕ)) (k : p.TreeKey) :
    (p.bavcCommitBy p.progQuery k.1 iv >>= fun bavc =>
        p.respondHiBy hash5 t p.progQuery sk mu ivPre (p.prg k.1 iv (2 ^ 31 - 1) p.hiBytes) iv bavc
            g) =
      (p.uhashBy p.progQuery iv >>= fun u =>
        p.bavcViewBy p.progQuery iv (p.grindHidden g) u
            ((p.ggmTree iv (p.grindHidden g) u).realView 0 k) >>= fun bavc =>
          p.respondSvBy hash5 t p.progQuery sk mu ivPre
            (p.viewHi ((p.ggmTree iv (p.grindHidden g) u).realView 0 k)) iv bavc
            (p.smallVolesOf (p.viewExps iv (p.grindHidden g)
              ((p.ggmTree iv (p.grindHidden g) u).realView 0 k))) g) := by
  -- Strategy: the commitment is `H0`, then the one from the view with the tree's nodes and
  -- seeds; the challenge phase reads the nodes off the hidden paths only, and the seeds through
  -- the small VOLEs, which the view shows.
  have hv := p.grindHidden_valid g
  have hpc := p.parentClosed_hiddenPaths hv (leaves_lt_climbFuel p hp)
  rw [p.bavcCommitBy_eq_bavcViewBy p.progQuery hp iv hpc k, bind_assoc]
  refine bind_congr fun u => ?_
  rw [bind_map_left, p.viewHi_realView hp iv hv hpc k u]
  have hX : ∀ V, p.bavcViewBy p.progQuery iv (p.grindHidden g) u V =
      (fun b => { b with nodes := p.viewNodes iv (p.grindHidden g) V }) <$>
        p.bavcViewBy p.progQuery iv (p.grindHidden g) u V := by
    intro V
    simp only [ParamSet.bavcViewBy, map_bind, map_pure]
  conv_rhs => rw [hX, bind_map_left]
  refine bind_congr fun b => ?_
  simp only [ParamSet.respondHiBy]
  rw [p.smallVoles_eq_viewExps hp iv hpc k u]
  refine p.respondSvBy_congr hash5 t p.progQuery sk mu ivPre _ iv _ g rfl ?_
  refine p.grindOutput_congr_nodes g rfl fun c hc => ?_
  exact (p.viewNodes_realView hp iv hpc k u c hc).symm

/-- **Signing samples the GGM tree's view**: with the grinding outcome given, signing under the
programming signer's oracles is, in distribution, `μ`, a fresh `iv_pre`, the IV, `uhash` (`uhashBy`),
the tree's real view from a fresh root key, then the batch vector commitment and the challenge
phase from the view. -/
theorem ParamSet.run_signGrindBy_evalDistEq (hp : p ∈ allParamSets)
    (sk msg : ByteArray) (g : Option (ByteArray × ℕ)) (c0 : p.byteSpec.QueryCache) :
    (p.signGrindBy hash5 t p.progQuery p.uniformRand sk msg g).run c0 =ᵈ (do
      let mu ← (p.progQuery (.inr (.mu, sk.extract 0 p.owfInputBytes ++
        owf p (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
          (sk.extract 0 p.owfInputBytes) ++ msg))).run c0
      let ivPre ← $ᵗ {b : ByteArray // b.size = ivBytes}
      let iv ← (p.progQuery (.inr (.iv, ivPre.1 ++ mu.1.1))).run mu.2
      let u ← (p.uhashBy p.progQuery iv.1.1).run iv.2
      let V ← p.treeView (iv.1.1, p.grindHidden g, u.1)
      (do
        let bavc ← p.bavcViewBy p.progQuery iv.1.1 (p.grindHidden g) u.1 V
        p.respondSvBy hash5 t p.progQuery sk mu.1.1 ivPre.1 (p.viewHi V) iv.1.1 bavc
          (p.smallVolesOf (p.viewExps iv.1.1 (p.grindHidden g) V)) g).run u.2) := by
  -- Strategy: `H3`'s output is a fresh root key and a fresh `iv_pre` (its two slices); draw
  -- `iv_pre` first and the root key after the IV and `H0`; then the pointwise step.
  set lb := p.lambda / 8 with hlb
  let G : ByteArray → ByteArray → ByteArray →
      StateT p.byteSpec.QueryCache ProbComp (ByteArray × ByteArray) := fun k ivPre mu => do
    let iv ← p.progQuery (.inr (.iv, ivPre ++ mu))
    let bavc ← p.bavcCommitBy p.progQuery k iv.1
    p.respondHiBy hash5 t p.progQuery sk mu ivPre (p.prg k iv.1 (2 ^ 31 - 1) p.hiBytes) iv.1 bavc g
  have h1 : p.signGrindBy hash5 t p.progQuery p.uniformRand sk msg g = (do
      let mu ← p.progQuery (.inr (.mu, sk.extract 0 p.owfInputBytes ++
        owf p (sk.extract p.owfInputBytes (p.owfInputBytes + lb))
          (sk.extract 0 p.owfInputBytes) ++ msg))
      let h3v ← p.uniformRand (sk.extract p.owfInputBytes (p.owfInputBytes + lb) ++ mu.1)
      G (h3v.1.extract 0 lb) (h3v.1.extract lb (lb + ivBytes)) mu.1) := by
    simp only [ParamSet.signGrindBy, ParamSet.commitBy, bind_assoc, pure_bind,
      p.respondGrindBy_eq_respondHiBy, G]
    rfl
  rw [h1, StateT.run_bind]
  refine EvalDistEq.bind_right _ fun mu => ?_
  rw [StateT.run_bind, ParamSet.uniformRand, StateT.run_mk, bind_map_left]
  have hsplit := (@uniformBytes_split_evalDistEq lb ivBytes _ _ p.sampleableRand).bind_left
    (fun xy : ByteArray × ByteArray => (G xy.1 xy.2 mu.1.1).run mu.2)
  rw [bind_map_left] at hsplit
  refine hsplit.trans ?_
  simp only [bind_assoc, pure_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun ivPre => ?_
  simp only [G, StateT.run_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun iv => ?_
  have hk : ∀ k : p.TreeKey, ((p.bavcCommitBy p.progQuery k.1 iv.1.1 >>= fun bavc =>
      p.respondHiBy hash5 t p.progQuery sk mu.1.1 ivPre.1 (p.prg k.1 iv.1.1 (2 ^ 31 - 1) p.hiBytes)
        iv.1.1 bavc g).run iv.2) = _ := fun k =>
    congrArg (fun z => StateT.run z iv.2)
      (p.bavcCommitBy_bind_respondHiBy hash5 t hp sk mu.1.1 ivPre.1 iv.1.1 g k)
  simp only [StateT.run_bind] at hk
  simp only [hk, ParamSet.treeView, bind_assoc, pure_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.refl _

/-- **The programming signer samples the GGM tree's view**: with its grinding drawn first, it is
in distribution the signer that starts with `treeSignerStart`, samples the real view at the IV,
the hidden leaves and `uhash` (`treeView`), and finishes with `treeSignerFinish`. -/
theorem ParamSet.grindFirstSigner_evalDistEq (hp : p ∈ allParamSets)
    (pk sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    p.grindFirstSigner hash5 t pk sk msg c =ᵈ
      samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
        (fun _ sk _ s V => p.treeSignerFinish hash5 t sk s V) p.treeView pk sk msg c := by
  -- Strategy: after the grinding draws, `run_signGrindBy_evalDistEq`; the rest is
  -- reassociation.
  unfold ParamSet.grindFirstSigner samplingSigner ParamSet.treeSignerStart
    ParamSet.treeSignerFinish ParamSet.treeSignerFinishGv
  simp only [p.simulateQ_progSignImpl_signGrindBy, map_bind, map_pure, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun g => ?_
  refine ((p.run_signGrindBy_evalDistEq hash5 t hp sk msg g.1 c.fst).bind_left _).trans ?_
  simp only [bind_assoc]
  exact EvalDistEq.refl _

/-- **The GGM tree's hybrid view** at depth `D`: the marked nodes above depth `D` expanded by
uniform strings in place of the PRG, from a uniform root key. -/
noncomputable def ParamSet.treeViewHybrid (D : ℕ) (z : ByteArray × Array ℕ × ByteArray) :
    ProbComp (TreeView p.TreeKey ByteArray) := do
  let k ← $ᵗ p.TreeKey
  (p.ggmTree z.1 z.2.1 z.2.2).hybridView idealBytes D k

/-- **The GGM paths to the hidden leaves and the hidden seeds are pseudorandom, for the
signer**: the signer-swap game with the programming signer (grinding drawn first) is won at most
the sum, over the depths `d < D`, of the PRG's multi-key challenge advantages of named reductions
more often than the game with the tree-sampling signer on the hybrid view at depth `D`. -/
theorem ParamSet.signerGame_grindFirstSigner_le (hp : p ∈ allParamSets)
    {α : Type} (keygen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray)) α)
    (judge : ByteArray → α → QueryLog (ByteArray →ₒ ByteArray) →
      OracleComp (unifSpec + p.cmaSpec) Bool) (D : ℕ) :
    Pr{let b ← signerGame keygen (p.grindFirstSigner hash5 t) main judge}[b = true] ≤
      Pr{let b ← signerGame keygen
          (samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
            (fun _ sk _ s V => p.treeSignerFinish hash5 t sk s V) (p.treeViewHybrid D))
          main judge}[b = true] +
        ∑ d ∈ Finset.range D, chalAdvantage (keyedReal p.prgAt) (keyedIdeal idealBytes)
          (simulateQ (chalRelay (KeyedTree.treeRelay
            (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) idealBytes d))
            (signerReduction keygen (fun _ sk msg c => p.treeSignerStart sk msg c)
              (fun _ sk _ s V => p.treeSignerFinish hash5 t sk s V) main judge)) := by
  -- Strategy: the programming signer samples the real view (`grindFirstSigner_evalDistEq`); the
  -- signer-swap game is the challenge game of `signerReduction`, where the real views give way to
  -- the hybrid at depth `D`, depth by depth (`prEvent_chalGame_hybridView_le`).
  have h1 := (signerGame_evalDistEq keygen
    (fun pk sk msg c => p.grindFirstSigner_evalDistEq hash5 t hp pk sk msg c) main
        judge).prEvent_eq
      (· = true)
  refine (le_of_eq h1).trans ?_
  rw [← chalGame_signerReduction, ← chalGame_signerReduction]
  exact KeyedTree.prEvent_chalGame_hybridView_le
    (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) p.prgAt
    (fun _ => rfl) idealBytes (fun z α _ hα => p.ggmTree_split hp z.1 z.2.1 α hα) _ D

end signer

end FAEST
