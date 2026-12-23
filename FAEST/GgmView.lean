/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.GgmTree
public import FAEST.VoleExtraction
public import Assay.RandomOracle.KeyedTree
public import Assay.RandomOracle.Sampling

/-!
# The GGM tree as a keyed tree with hidden paths

FAEST's GGM tree as Assay's keyed tree (`Assay.RandomOracle.KeyedTree`): keys of `λ/8` bytes,
the PRG at an IV, a tweak and a length as the keyed generator; the root evaluates it at tweak `0`
(its children) and at tweak `2^31 - 1` (the masks' high bits), an inner node `α` at tweak `α`, a
leaf of the small tree `i` at tweak `i + L - 1` (its seed and commitment) and at a spare tweak.
Below the leaves the tree is extended by one level: the left child of a leaf is keyed by its seed
and expands it, at tweak `i ⊕ 2^31`, into the bytes of the small VOLEs. The marked nodes are the
hidden paths and the hidden leaves' seeds. Its view shows the keys of the nodes the opening
reveals, the masks' high bits, the hidden leaves' commitments and the hidden seeds' expansions.

## Main definitions

* `FAEST.ParamSet.ggmTree` — the keyed tree for an IV, hidden leaves and the leaf hash's key.

## Main statements

* `FAEST.ParamSet.keyFrom_ggmTree` — the keys the view reaches are the GGM tree's nodes.
* `FAEST.ParamSet.realView_ggmTree_markedLeaf`, `FAEST.ParamSet.realView_ggmTree_seed` — on the
  real view, a hidden leaf shows its commitment and a hidden seed its expansion.
* `FAEST.ParamSet.ggmTree_split` — a marked node's ideal outputs give its children fresh keys.
* `FAEST.ParamSet.leafTree_posInTree` — the leaf tweak names the leaf's small tree.
-/

@[expose] public section

namespace FAEST

open OracleComp Assay.RandomOracle

variable (p : ParamSet) {uhash : ByteArray}

/-- A key of the GGM tree: `λ/8` bytes. -/
abbrev ParamSet.TreeKey := {b : ByteArray // b.size = p.lambda / 8}

/-- A point of the PRG: an IV, a tweak and a length in bytes. -/
abbrev PrgPoint := ByteArray × ℕ × ℕ

/-- The PRG under a tree key at a point. -/
def ParamSet.prgAt (k : p.TreeKey) (x : PrgPoint) : ByteArray := p.prg k.1 x.1 x.2.1 x.2.2

/-- The tree key a byte string acts as: its normalization (`normKey`). -/
def ParamSet.treeKeyOf (b : ByteArray) : p.TreeKey := ⟨p.normKey b, p.size_normKey b⟩

/-- The small tree of a leaf node of the GGM tree, inverting `posInTree`. -/
def ParamSet.leafTree (α : ℕ) : ℕ :=
  if α - (p.leaves - 1) < p.tau * 2 ^ (p.k - 1) then (α - (p.leaves - 1)) % p.tau
  else (α - (p.leaves - 1) - p.tau * 2 ^ (p.k - 1)) % p.tau1

/-- The length of a leaf's expansion: `4λ` bits for FAEST, `2λ` for FAEST-EM. -/
def ParamSet.leafBytes : ℕ := if p.em then 2 * (p.lambda / 8) else 4 * (p.lambda / 8)

/-- The length of the masks' high bits, in bytes. -/
def ParamSet.hiBytes : ℕ := (nMaskCount * p.wGrind + 7) / 8

/-- The tweak of a leaf key's spare output, the key of a hidden leaf's unused right child: no
leaf key is used at it. -/
def spareTweak : ℕ := 2 ^ 31 - 2

/-- A leaf's seed and commitment from its expansion `e`: the seed is the first `λ` bits, the
commitment `uhash · seed + x` with `x` the other `3λ` bits. -/
def ParamSet.leafCommitOfExp (e uhash : ByteArray) : ByteArray × ByteArray :=
  (e.extract 0 (p.lambda / 8),
    bytesOf (p.wideField.mul (bitsOf uhash) (bitsOf (e.extract 0 (p.lambda / 8))) ^^^
      bitsOf (e.extract (p.lambda / 8) (4 * (p.lambda / 8)))) (3 * (p.lambda / 8)))

/-- The PRG's points at each node of the GGM tree, extended below the leaves: the root's children
and the masks' high bits at the root, the children at an inner node, the expansion and a spare
key at a leaf, and the expansion for the small VOLEs below a leaf (its left child, keyed by the
leaf's seed). -/
def ParamSet.treePoints (iv : ByteArray) (α : ℕ) : List PrgPoint :=
  if α = 0 then [(iv, 0, 2 * (p.lambda / 8)), (iv, 2 ^ 31 - 1, p.hiBytes)]
  else if α < p.leaves - 1 then [(iv, α, 2 * (p.lambda / 8))]
  else if α < 2 * p.leaves - 1 then
    if p.em then
      [(iv, p.leafTree α + p.leaves - 1, p.leafBytes), (iv, p.leafTree α ^^^ 2 ^ 31, p.voleBytes)]
    else [(iv, p.leafTree α + p.leaves - 1, p.leafBytes), (iv, spareTweak, p.lambda / 8)]
  else [(iv, p.leafTree ((α - 1) / 2) ^^^ 2 ^ 31, p.voleBytes)]

/-- The internal nodes of the keyed tree: for FAEST the GGM tree's nodes, the leaves included,
since each leaf's seed is expanded below it; for FAEST-EM the inner nodes only, since a leaf's key
is its seed and the leaf itself expands it. -/
def ParamSet.treeInner : ℕ := if p.em then p.leaves - 1 else 2 * p.leaves - 1

/-- The GGM tree's inner nodes are internal nodes of the keyed tree. -/
theorem ParamSet.le_treeInner : p.leaves - 1 ≤ p.treeInner := by
  unfold ParamSet.treeInner; split_ifs <;> omega

/-- For FAEST the leaves are internal nodes of the keyed tree. -/
theorem ParamSet.treeInner_of_em_false (hem : p.em = false) : p.treeInner = 2 * p.leaves - 1 := by
  simp [ParamSet.treeInner, hem]

/-- The marks of the extended tree: the hidden paths, and the left child of each hidden leaf. -/
def ParamSet.treeMarks (hidden : Array ℕ) (β : ℕ) : Bool :=
  if β < 2 * p.leaves - 1 then (p.hiddenPaths hidden).1[β]!
  else β % 2 == 1 && (p.hiddenPaths hidden).1[(β - 1) / 2]!

/-- **FAEST's GGM tree as a keyed tree** for the IV `iv`, the hidden leaves `hidden` and the leaf
hash's key `uhash`, extended below the leaves by the seeds' expansions for the small VOLEs: the
hidden paths and the hidden seeds are marked; the view shows the root's high bits, a hidden leaf's
commitment, a hidden seed's expansion, and nothing else of a marked node. -/
def ParamSet.ggmTree (iv : ByteArray) (hidden : Array ℕ) (uhash : ByteArray) :
    KeyedTree p.TreeKey PrgPoint ByteArray where
  inner := p.treeInner
  gen := p.prgAt
  points := p.treePoints iv
  childKeys α outs :=
    if α < p.leaves - 1 then
      (p.treeKeyOf ((outs.headD ByteArray.empty).extract 0 (p.lambda / 8)),
        p.treeKeyOf ((outs.headD ByteArray.empty).extract (p.lambda / 8) (2 * (p.lambda / 8))))
    else
      (p.treeKeyOf ((outs.headD ByteArray.empty).extract 0 (p.lambda / 8)),
        p.treeKeyOf (outs.getD 1 ByteArray.empty))
  reveal α outs :=
    if α = 0 then outs.drop 1
    else if α < p.leaves - 1 then []
    else if α < 2 * p.leaves - 1 then
      if p.em then outs else [(p.leafCommitOfExp (outs.headD ByteArray.empty) uhash).2]
    else outs
  marked := p.treeMarks hidden

/-- On the GGM tree's nodes the marks are the hidden paths. -/
theorem ParamSet.treeMarks_of_lt (hidden : Array ℕ) {β : ℕ} (hβ : β < 2 * p.leaves - 1) :
    p.treeMarks hidden β = (p.hiddenPaths hidden).1[β]! := by
  simp [ParamSet.treeMarks, hβ]

/-- A normalized key of `λ/8` bytes is itself. -/
theorem ParamSet.normKey_of_size {b : ByteArray} (hb : b.size = p.lambda / 8) :
    p.normKey b = b := by
  obtain ⟨d⟩ := b
  simp only [ByteArray.size] at hb
  simp only [ParamSet.normKey]
  congr 1
  apply Array.ext
  · simp [hb]
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_range, ByteArray.get!]
    exact getElem!_pos d i h2

/-- **The keys the view reaches are the GGM tree's nodes**: below the root key `k`, a key the
path of marked inner nodes reaches at `β` is the node `β` of the tree. -/
theorem ParamSet.keyFrom_ggmTree (iv : ByteArray) (hidden : Array ℕ) (k : p.TreeKey) :
    ∀ β < 2 * p.leaves - 1, ∀ kb, (p.ggmTree iv hidden uhash).keyFrom 0 k β = some kb →
      kb.1 = p.nodeVal k.1 iv β := by
  intro β
  induction β using Nat.strong_induction_on with
  | _ β ih =>
  intro hβ kb h
  rcases Nat.eq_zero_or_pos β with h0 | hpos
  · subst h0
    rw [KeyedTree.keyFrom_self] at h
    cases h
    simp [ParamSet.nodeVal]
  · rw [KeyedTree.keyFrom_of_lt _ _ hpos] at h
    unfold KeyedTree.stepKey at h
    split at h
    · rename_i kp hkp
      have hkp' := ih _ (by omega) (by omega) kp hkp
      have hpl : (β - 1) / 2 < p.leaves - 1 := by omega
      by_cases hc : (p.ggmTree iv hidden uhash).marked ((β - 1) / 2) = true ∧
          (β - 1) / 2 < (p.ggmTree iv hidden uhash).inner
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hpts : ((p.ggmTree iv hidden uhash).points ((β - 1) / 2)).headD (iv, 0, 0) =
            (iv, (β - 1) / 2, 2 * (p.lambda / 8)) := by
          simp only [ParamSet.ggmTree, ParamSet.treePoints]
          split_ifs with h0
          · simp [h0]
          · simp
        have hout : (((p.ggmTree iv hidden uhash).points ((β - 1) / 2)).map
            ((p.ggmTree iv hidden uhash).gen kp)).headD ByteArray.empty =
            p.prg (p.nodeVal k.1 iv ((β - 1) / 2)) iv ((β - 1) / 2) (2 * (p.lambda / 8)) := by
          have hne : (p.ggmTree iv hidden uhash).points ((β - 1) / 2) ≠ [] := by
            simp only [ParamSet.ggmTree, ParamSet.treePoints]; split_ifs <;> simp
          obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
          rw [hx] at hpts ⊢
          simp only [List.headD_cons] at hpts
          simp only [List.map_cons, List.headD_cons, ParamSet.ggmTree, ParamSet.prgAt, hpts, hkp']
        obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hout ⊢
        rw [ParamSet.nodeVal]
        simp only [ParamSet.ggmTree] at hout ⊢
        rw [hout]
        simp only [show b / 2 < p.leaves - 1 by omega, ↓reduceIte]
        have hsz : (p.prg (p.nodeVal k.1 iv (b / 2)) iv (b / 2) (2 * (p.lambda / 8))).size =
            2 * (p.lambda / 8) := size_prg _ _ _ _ _
        split_ifs with h1 h2 h2
        · simp only [ParamSet.treeKeyOf]
          exact p.normKey_of_size (by simp [hsz]; omega)
        · omega
        · omega
        · simp only [ParamSet.treeKeyOf]
          exact p.normKey_of_size (by simp [hsz]; omega)
      · simp only [hc, ↓reduceIte, reduceCtorEq] at h
    · simp at h

/-- **The leaf tweak names the leaf's small tree.** -/
theorem ParamSet.leafTree_posInTree {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) :
    p.leafTree (p.posInTree i j) = i := by
  have hk : 1 ≤ p.k := by unfold ParamSet.k; exact Nat.le_add_left _ _
  unfold ParamSet.leafTree ParamSet.posInTree
  simp only
  split
  · rename_i hjh
    have hlt : p.tau * j + i < p.tau * 2 ^ (p.k - 1) := by
      calc p.tau * j + i < p.tau * j + p.tau := by omega
        _ = p.tau * (j + 1) := by ring
        _ ≤ p.tau * 2 ^ (p.k - 1) := Nat.mul_le_mul_left _ hjh
    rw [show p.leaves - 1 + p.tau * j + i - (p.leaves - 1) = p.tau * j + i by omega]
    simp only [hlt, ↓reduceIte]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · rename_i hjh
    have hdeep : i < p.tau1 := by
      by_contra hc
      unfold ParamSet.width ParamSet.depth at hj
      simp only [hc, ↓reduceIte] at hj
      omega
    rw [show p.leaves - 1 + p.tau * 2 ^ (p.k - 1) + p.tau1 * (j % 2 ^ (p.k - 1)) + i -
        (p.leaves - 1) = p.tau * 2 ^ (p.k - 1) + (p.tau1 * (j % 2 ^ (p.k - 1)) + i) by omega]
    simp only [show ¬(p.tau * 2 ^ (p.k - 1) + (p.tau1 * (j % 2 ^ (p.k - 1)) + i) <
      p.tau * 2 ^ (p.k - 1)) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdeep]

/-- **The view reaches every node on or just off the hidden paths**: for marks closed upwards, a
node in the tree that is the root or has a marked parent has a key below the root. -/
theorem ParamSet.keyFrom_ggmTree_isSome (iv : ByteArray) (hidden : Array ℕ) (k : p.TreeKey)
    (hpc : ParentClosed (p.hiddenPaths hidden).1) :
    ∀ β < 2 * p.leaves - 1, (β = 0 ∨ (p.hiddenPaths hidden).1[(β - 1) / 2]! = true) →
      ((p.ggmTree iv hidden uhash).keyFrom 0 k β).isSome := by
  intro β
  induction β using Nat.strong_induction_on with
  | _ β ih =>
  intro hβ hpar
  rcases Nat.eq_zero_or_pos β with h0 | hpos
  · subst h0; simp [KeyedTree.keyFrom_self]
  · have hm : (p.hiddenPaths hidden).1[(β - 1) / 2]! = true := by
      rcases hpar with h | h
      · omega
      · exact h
    have hπ : ((β - 1) / 2 = 0 ∨ (p.hiddenPaths hidden).1[((β - 1) / 2 - 1) / 2]! = true) := by
      rcases Nat.eq_zero_or_pos ((β - 1) / 2) with h | h
      · exact Or.inl h
      · exact Or.inr (hpc _ hm h)
    obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp (ih _ (by omega) (by omega) hπ)
    rw [KeyedTree.keyFrom_of_lt _ _ hpos, hkp]
    have hc : (p.ggmTree iv hidden uhash).marked ((β - 1) / 2) = true ∧
        (β - 1) / 2 < (p.ggmTree iv hidden uhash).inner :=
      ⟨by simp only [ParamSet.ggmTree]; rw [p.treeMarks_of_lt hidden (by omega)]; exact hm,
        by simp only [ParamSet.ggmTree]; have := p.le_treeInner; omega⟩
    simp [KeyedTree.stepKey, hc]

/-- **The nodes off the hidden paths, from a view**: blank on the hidden paths; a node's key if
the view shows it; otherwise the half of the parent's PRG output on its side. -/
def ParamSet.viewKey (iv : ByteArray) (hidden : Array ℕ) (V : TreeView p.TreeKey ByteArray) :
    ℕ → ByteArray
  | 0 => if (p.hiddenPaths hidden).1[0]! then ByteArray.empty
    else match (V 0).1 with
      | some k => k.1
      | none => ByteArray.empty
  | α + 1 => if (p.hiddenPaths hidden).1[α + 1]! then ByteArray.empty
    else match (V (α + 1)).1 with
      | some k => k.1
      | none =>
        let out := p.prg (ParamSet.viewKey iv hidden V (α / 2)) iv (α / 2) (2 * (p.lambda / 8))
        if α % 2 = 0 then out.extract 0 (p.lambda / 8)
        else out.extract (p.lambda / 8) (2 * (p.lambda / 8))
termination_by α => α
decreasing_by omega

/-- **The real view gives back the GGM tree off the hidden paths**, for marks closed upwards. -/
theorem ParamSet.viewKey_realView (iv : ByteArray) (hidden : Array ℕ) (k : p.TreeKey)
    (hpc : ParentClosed (p.hiddenPaths hidden).1) :
    ∀ β < 2 * p.leaves - 1, (p.hiddenPaths hidden).1[β]! = false →
      p.viewKey iv hidden ((p.ggmTree iv hidden uhash).realView 0 k) β = p.nodeVal k.1 iv β := by
  intro β
  induction β using Nat.strong_induction_on with
  | _ β ih =>
  intro hβ hm
  have hv := (p.ggmTree iv hidden uhash).realView_apply 0 k β
  have hmk : (p.ggmTree iv hidden uhash).marked β = false := by
    simp only [ParamSet.ggmTree]; rw [p.treeMarks_of_lt hidden hβ]; exact hm
  cases hkf : (p.ggmTree iv hidden uhash).keyFrom 0 k β with
  | some kb =>
    rw [hkf] at hv
    simp only [hmk, Bool.false_eq_true, ↓reduceIte] at hv
    have := p.keyFrom_ggmTree iv hidden k β hβ kb hkf
    rcases β with _ | b
    · simp [ParamSet.viewKey, hm, hv, this]
    · simp [ParamSet.viewKey, hm, hv, this]
  | none =>
    rw [hkf] at hv
    rcases β with _ | b
    · simp [KeyedTree.keyFrom_self] at hkf
    · have hπ : (p.hiddenPaths hidden).1[b / 2]! = false := by
        by_contra hc
        have := p.keyFrom_ggmTree_isSome (uhash := uhash) iv hidden k hpc (b + 1) hβ
          (Or.inr (by simpa using hc))
        rw [hkf] at this
        simp at this
      have ih' := ih (b / 2) (by omega) (by omega) hπ
      rw [ParamSet.viewKey]
      simp only [hm, Bool.false_eq_true, ↓reduceIte, hv, ih']
      rw [ParamSet.nodeVal]

/-! ## The hidden leaves and the root are marked -/

/-- A step of the climb keeps every mark. -/
theorem climbStep_mono (b : Array Bool × ℕ × ℕ) (x : ℕ) {c : ℕ} (h : b.1[c]! = true) :
    (climbStep b x).1[c]! = true := by
  unfold climbStep
  split
  · exact Assay.getElem!_set!_of_eq _ h
  · exact h

/-- A step of the climb keeps the marks' size. -/
theorem size_climbStep (b : Array Bool × ℕ × ℕ) (x : ℕ) : (climbStep b x).1.size = b.1.size := by
  unfold climbStep
  split
  · exact Array.size_set! ..
  · rfl

/-- The climb keeps every mark and the marks' size. -/
theorem foldl_climbStep_mono : ∀ (l : List ℕ) (b : Array Bool × ℕ × ℕ),
    (∀ c : ℕ, b.1[c]! = true → (l.foldl climbStep b).1[c]! = true) ∧
      (l.foldl climbStep b).1.size = b.1.size
  | [], _ => ⟨fun _ h => h, rfl⟩
  | x :: l, b => by
    obtain ⟨hm, hs⟩ := foldl_climbStep_mono l (climbStep b x)
    exact ⟨fun c h => hm c (climbStep_mono b x h), hs.trans (size_climbStep b x)⟩

/-- The marks from one hidden leaf keep every mark and the marks' size, and mark the leaf. -/
theorem ParamSet.markStep_mono (hidden : Array ℕ) (b : Array Bool × ℕ) (i : ℕ) :
    (∀ c : ℕ, b.1[c]! = true → (p.markStep hidden b i).1[c]! = true) ∧
      (p.markStep hidden b i).1.size = b.1.size ∧
      (p.posInTree i hidden[i]! < b.1.size →
        (p.markStep hidden b i).1[p.posInTree i hidden[i]!]! = true) := by
  obtain ⟨hm, hs⟩ := foldl_climbStep_mono (List.range' 0 (2 * p.k + 2))
    (b.1.set! (p.posInTree i hidden[i]!) true, b.2 + 1, p.posInTree i hidden[i]!)
  refine ⟨fun c h => hm c (Assay.getElem!_set!_of_eq _ h), hs.trans (Array.size_set! ..),
    fun hlt => hm _ (Array.getElem!_set!_self _ _ _ hlt)⟩

/-- The marks over a list of small trees keep the marks' size, and mark the hidden leaf of every
tree in the list. -/
theorem ParamSet.foldl_markStep_leaf (hidden : Array ℕ) :
    ∀ (l : List ℕ) (b : Array Bool × ℕ),
      (l.foldl (p.markStep hidden) b).1.size = b.1.size ∧
      (∀ c : ℕ, b.1[c]! = true → (l.foldl (p.markStep hidden) b).1[c]! = true) ∧
      (∀ i ∈ l, p.posInTree i hidden[i]! < b.1.size →
        (l.foldl (p.markStep hidden) b).1[p.posInTree i hidden[i]!]! = true)
  | [], _ => ⟨rfl, fun _ h => h, fun _ h => by simp at h⟩
  | j :: l, b => by
    obtain ⟨hm, hs, hleaf⟩ := p.markStep_mono hidden b j
    obtain ⟨hs', hm', hleaf'⟩ := ParamSet.foldl_markStep_leaf hidden l (p.markStep hidden b j)
    refine ⟨hs'.trans hs, fun c h => hm' c (hm c h), fun i hi hlt => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hm' _ (hleaf hlt)
    · exact hleaf' i hi (by rw [hs]; exact hlt)

/-- **The hidden leaves are marked.** -/
theorem ParamSet.hiddenPaths_leaf {hidden : Array ℕ}
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1) {i : ℕ}
    (hi : i < p.tau) : (p.hiddenPaths hidden).1[p.posInTree i hidden[i]!]! = true := by
  rw [p.hiddenPaths_eq_foldl]
  exact (p.foldl_markStep_leaf hidden _ _).2.2 i (by simp; omega)
    (by rw [Array.size_replicate]; exact hvalid i hi)

/-- On every parameter set there are small trees, and at least two leaves. -/
theorem tau_pos_two_le_leaves : ∀ p ∈ allParamSets, 0 < p.tau ∧ 2 ≤ p.leaves := by decide

/-- **The root is marked**, for marks closed upwards and hidden leaves in the tree. -/
theorem ParamSet.hiddenPaths_root {hidden : Array ℕ} (hp : p ∈ allParamSets)
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1)
    (hpc : ParentClosed (p.hiddenPaths hidden).1) : (p.hiddenPaths hidden).1[0]! = true :=
  hpc.root _ (p.hiddenPaths_leaf hvalid (tau_pos_two_le_leaves p hp).1)

/-! ## What the real view shows of the root and the hidden leaves -/

/-- **The real view shows the masks' high bits at the root.** -/
theorem ParamSet.realView_ggmTree_root (hp : p ∈ allParamSets) (iv : ByteArray)
    {hidden : Array ℕ} (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1)
    (hpc : ParentClosed (p.hiddenPaths hidden).1) (k : p.TreeKey) :
    (p.ggmTree iv hidden uhash).realView 0 k 0 = (none, [p.prg k.1 iv (2 ^ 31 - 1) p.hiBytes]) := by
  rw [KeyedTree.realView_apply, KeyedTree.keyFrom_self]
  have hL := tau_pos_two_le_leaves p hp
  have hm : p.treeMarks hidden 0 = true := by
    rw [p.treeMarks_of_lt hidden (by omega)]; exact p.hiddenPaths_root hp hvalid hpc
  simp [hm, ParamSet.ggmTree, ParamSet.treePoints, ParamSet.prgAt]

/-- The key the real view passes to a marked leaf is the leaf's node of the tree. -/
theorem ParamSet.keyFrom_ggmTree_markedLeaf (hp : p ∈ allParamSets) (iv : ByteArray)
    {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1) (k : p.TreeKey) {i j : ℕ}
    (hi : i < p.tau) (hj : j < p.width i)
    (hm : (p.hiddenPaths hidden).1[p.posInTree i j]! = true) :
    ∃ kb, (p.ggmTree iv hidden uhash).keyFrom 0 k (p.posInTree i j) = some kb ∧
      kb.1 = p.nodeVal k.1 iv (p.posInTree i j) := by
  have hL := tau_pos_two_le_leaves p hp
  have hge : p.leaves - 1 ≤ p.posInTree i j := p.posInTree_ge _ _
  obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp
    (p.keyFrom_ggmTree_isSome iv hidden k hpc _ (p.posInTree_lt hi hj)
      (Or.inr (hpc _ hm (by omega))))
  exact ⟨kb, hkb, p.keyFrom_ggmTree iv hidden k _ (p.posInTree_lt hi hj) kb hkb⟩

/-- **The real view shows each marked leaf's commitment**, on FAEST's parameter sets. -/
theorem ParamSet.realView_ggmTree_markedLeaf (hp : p ∈ allParamSets) (hem : p.em = false)
    (iv : ByteArray) {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    (k : p.TreeKey) {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i)
    (hm : (p.hiddenPaths hidden).1[p.posInTree i j]! = true) :
    (p.ggmTree iv hidden uhash).realView 0 k (p.posInTree i j) =
      (none, [(p.leafCommitOfExp (p.leafExpansion (p.nodeVal k.1 iv (p.posInTree i j)) iv i)
        uhash).2]) := by
  -- Strategy: the parent is marked, so the view reaches the leaf's key, the node of the tree;
  -- the leaf is marked, so the view shows the commitment of its PRG output at the leaf tweak.
  obtain ⟨kb, hkb, hval⟩ := p.keyFrom_ggmTree_markedLeaf hp iv hpc k hi hj hm
  have hL := tau_pos_two_le_leaves p hp
  have hge : p.leaves - 1 ≤ p.posInTree i j := p.posInTree_ge _ _
  have hlt := p.posInTree_lt hi hj
  have hmk : (p.ggmTree iv hidden uhash).marked (p.posInTree i j) = true := by
    simp only [ParamSet.ggmTree]; rw [p.treeMarks_of_lt hidden hlt]; exact hm
  rw [KeyedTree.realView_apply, hkb]
  simp only [hmk, ↓reduceIte]
  have h0 : p.posInTree i j ≠ 0 := by omega
  have hleaf : ¬p.posInTree i j < p.leaves - 1 := by omega
  simp only [ParamSet.ggmTree, ParamSet.treePoints, h0, hleaf, hlt, ↓reduceIte, ParamSet.prgAt,
    List.map_cons, List.map_nil, List.headD_cons, ParamSet.leafBytes, hem, Bool.false_eq_true,
    hval, ParamSet.leafExpansion, p.leafTree_posInTree hi hj]

/-- **The real view shows each hidden seed's expansion for the small VOLEs**, below each marked
leaf, on FAEST's parameter sets. -/
theorem ParamSet.realView_ggmTree_seed (hp : p ∈ allParamSets) (hem : p.em = false)
    (iv : ByteArray) {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    (k : p.TreeKey) {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i)
    (hm : (p.hiddenPaths hidden).1[p.posInTree i j]! = true) :
    (p.ggmTree iv hidden uhash).realView 0 k (2 * p.posInTree i j + 1) =
      (none, [p.prg ((p.leafExpansion (p.nodeVal k.1 iv (p.posInTree i j)) iv i).extract 0
        (p.lambda / 8)) iv (i ^^^ 2 ^ 31) p.voleBytes]) := by
  -- Strategy: the leaf is a marked inner node of the extended tree, so its left child's key is
  -- the seed, the first `λ` bits of its expansion; the child is marked and shows its output.
  obtain ⟨kb, hkb, hval⟩ := p.keyFrom_ggmTree_markedLeaf hp iv hpc k hi hj hm
  have hL := tau_pos_two_le_leaves p hp
  have hge : p.leaves - 1 ≤ p.posInTree i j := p.posInTree_ge _ _
  have hlt := p.posInTree_lt hi hj
  have hpar : (2 * (p.posInTree i j) + 1 - 1) / 2 = (p.posInTree i j) := by omega
  have hmk : (p.ggmTree iv hidden uhash).marked (p.posInTree i j) = true := by
    simp only [ParamSet.ggmTree]; rw [p.treeMarks_of_lt hidden hlt]; exact hm
  have hmc : (p.ggmTree iv hidden uhash).marked (2 * (p.posInTree i j) + 1) = true := by
    simp only [ParamSet.ggmTree, ParamSet.treeMarks, hpar, hm]
    simp only [show ¬2 * (p.posInTree i j) + 1 < 2 * p.leaves - 1 by omega, ↓reduceIte]
    simp
  have hinner : (p.posInTree i j) < (p.ggmTree iv hidden uhash).inner := by
    simp only [ParamSet.ggmTree, p.treeInner_of_em_false hem]; exact hlt
  have hkey : (p.ggmTree iv hidden uhash).keyFrom 0 k (2 * (p.posInTree i j) + 1) =
      some (p.treeKeyOf ((p.leafExpansion (p.nodeVal k.1 iv (p.posInTree i j)) iv i).extract 0 (p.lambda / 8))) := by
    rw [KeyedTree.keyFrom_of_lt _ _ (by omega), hpar, hkb]
    simp only [KeyedTree.stepKey, hpar, hmk, hinner, and_self, ↓reduceIte, Nat.mul_add_mod]
    have h0 : (p.posInTree i j) ≠ 0 := by omega
    have hleaf : ¬(p.posInTree i j) < p.leaves - 1 := by omega
    simp only [↓reduceIte, ParamSet.ggmTree, ParamSet.treePoints, h0, hleaf, hlt,
      ParamSet.prgAt, List.map_cons, List.map_nil, List.headD_cons, ParamSet.leafBytes, hem,
      Bool.false_eq_true, hval, ParamSet.leafExpansion, p.leafTree_posInTree hi hj]
  rw [KeyedTree.realView_apply, hkey]
  simp only [hmc, ↓reduceIte]
  have h0 : 2 * (p.posInTree i j) + 1 ≠ 0 := by omega
  have hleaf : ¬2 * (p.posInTree i j) + 1 < p.leaves - 1 := by omega
  have hleaf' : ¬2 * (p.posInTree i j) + 1 < 2 * p.leaves - 1 := by omega
  have hsz : ((p.leafExpansion (p.nodeVal k.1 iv (p.posInTree i j)) iv i).extract 0 (p.lambda / 8)).size =
      p.lambda / 8 := by
    simp [ParamSet.leafExpansion, size_prg]; omega
  simp only [ParamSet.ggmTree, ParamSet.treePoints, h0, hleaf, hleaf', ↓reduceIte, hpar,
    ParamSet.prgAt, List.map_cons, List.map_nil, ParamSet.treeKeyOf, p.normKey_of_size hsz,
    p.leafTree_posInTree hi hj]

/-- **For FAEST-EM the real view shows each marked leaf's commitment and expansion**: the leaf's
key is its seed, so the leaf shows the PRG's outputs at the leaf tweak (the commitment) and at
`i ⊕ 2^31` (the bytes of the small VOLE). -/
theorem ParamSet.realView_ggmTree_markedLeaf_em (hp : p ∈ allParamSets) (hem : p.em = true)
    (iv : ByteArray) {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    (k : p.TreeKey) {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i)
    (hm : (p.hiddenPaths hidden).1[p.posInTree i j]! = true) :
    (p.ggmTree iv hidden uhash).realView 0 k (p.posInTree i j) =
      (none, [p.prg (p.nodeVal k.1 iv (p.posInTree i j)) iv (i + p.leaves - 1)
          (2 * (p.lambda / 8)),
        p.prg (p.nodeVal k.1 iv (p.posInTree i j)) iv (i ^^^ 2 ^ 31) p.voleBytes]) := by
  -- Strategy: as for FAEST, the view reaches the leaf's key, the node of the tree; the leaf is
  -- marked and shows both of its outputs.
  obtain ⟨kb, hkb, hval⟩ := p.keyFrom_ggmTree_markedLeaf hp iv hpc k hi hj hm
  have hL := tau_pos_two_le_leaves p hp
  have hge : p.leaves - 1 ≤ p.posInTree i j := p.posInTree_ge _ _
  have hlt := p.posInTree_lt hi hj
  have hmk : (p.ggmTree iv hidden uhash).marked (p.posInTree i j) = true := by
    simp only [ParamSet.ggmTree]; rw [p.treeMarks_of_lt hidden hlt]; exact hm
  rw [KeyedTree.realView_apply, hkb]
  simp only [hmk, ↓reduceIte]
  have h0 : p.posInTree i j ≠ 0 := by omega
  have hleaf : ¬p.posInTree i j < p.leaves - 1 := by omega
  simp only [ParamSet.ggmTree, ParamSet.treePoints, h0, hleaf, hlt, ↓reduceIte, ParamSet.prgAt,
    List.map_cons, List.map_nil, ParamSet.leafBytes, hem, hval, p.leafTree_posInTree hi hj]

/-! ## The ideal outputs split into fresh keys -/

/-- **The PRG's ideal output** at a point: a uniform string of the point's length. -/
noncomputable def idealBytes (x : PrgPoint) : ProbComp ByteArray :=
  Subtype.val <$> ($ᵗ {b : ByteArray // b.size = x.2.2})

/-- **The halves of a uniform `2λ`-bit string are two fresh uniform keys.** -/
theorem ParamSet.halves_evalDistEq (iv : ByteArray) (t : ℕ) :
    (fun a => (p.treeKeyOf (a.extract 0 (p.lambda / 8)),
        p.treeKeyOf (a.extract (p.lambda / 8) (2 * (p.lambda / 8))))) <$>
        idealBytes (iv, t, 2 * (p.lambda / 8)) =ᵈ
      (do
        let kl ← $ᵗ p.TreeKey
        let kr ← $ᵗ p.TreeKey
        pure (kl, kr)) := by
  unfold idealBytes
  generalize hn : 2 * (p.lambda / 8) = n
  have hn' : n = p.lambda / 8 + p.lambda / 8 := by omega
  subst hn'
  simp only [Functor.map_map]
  have h := (uniformBytes_split_evalDistEq (p.lambda / 8) (p.lambda / 8)).map
    (fun uv => (p.treeKeyOf uv.1, p.treeKeyOf uv.2))
  rw [Functor.map_map] at h
  refine h.trans ?_
  simp only [map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun y => ?_
  have hx : p.treeKeyOf x.1 = x := Subtype.ext (p.normKey_of_size x.2)
  have hy : p.treeKeyOf y.1 = y := Subtype.ext (p.normKey_of_size y.2)
  rw [hx, hy]

/-- On every parameter set the wide field's elements fill `3λ/8` bytes. -/
theorem wideField_bits_eq : ∀ p ∈ allParamSets, p.wideField.bits = 8 * (3 * (p.lambda / 8)) := by
  decide

/-- **A leaf commitment hides the seed**: from a uniform expansion, the seed (as a key) and the
commitment are independent, the commitment distributed as from an independent expansion. -/
theorem ParamSet.leafCommit_split (hp : p ∈ allParamSets) (iv uhash : ByteArray) (t : ℕ) :
    (fun e => (p.treeKeyOf (e.extract 0 (p.lambda / 8)), (p.leafCommitOfExp e uhash).2)) <$>
        idealBytes (iv, t, 4 * (p.lambda / 8)) =ᵈ
      (do
        let kl ← $ᵗ p.TreeKey
        let c ← idealBytes (iv, t, 4 * (p.lambda / 8))
        pure (kl, (p.leafCommitOfExp c uhash).2)) := by
  -- Strategy: the expansion is a uniform seed and an independent uniform `3λ`-bit string `x`;
  -- the commitment `uhash · seed + x` is uniform for each seed.
  have hA : ∀ sd : ByteArray, p.wideField.mul (bitsOf uhash) (bitsOf sd) <
      2 ^ (8 * (3 * (p.lambda / 8))) := fun sd => by
    rw [← wideField_bits_eq p hp]; exact Assay.BinaryField.mul_lt _ (wideField_wellFormed hp) _ _
  have hmask : ∀ sd : ByteArray,
      (fun x : {b : ByteArray // b.size = 3 * (p.lambda / 8)} =>
          bytesOf (p.wideField.mul (bitsOf uhash) (bitsOf sd) ^^^ bitsOf x.1)
            (3 * (p.lambda / 8))) <$> ($ᵗ {b : ByteArray // b.size = 3 * (p.lambda / 8)}) =ᵈ
        Subtype.val <$> ($ᵗ {b : ByteArray // b.size = 3 * (p.lambda / 8)}) :=
    fun sd => uniformBytes_xor_evalDistEq _ _ (hA sd)
  -- Both sides through the split of the expansion.
  have hsplit : ∀ {γ : Type} (F : ByteArray → ByteArray → γ),
      (fun e => F (e.extract 0 (p.lambda / 8)) (e.extract (p.lambda / 8) (4 * (p.lambda / 8)))) <$>
          idealBytes (iv, t, 4 * (p.lambda / 8)) =ᵈ
        (do
          let sd ← $ᵗ {b : ByteArray // b.size = p.lambda / 8}
          let x ← $ᵗ {b : ByteArray // b.size = 3 * (p.lambda / 8)}
          pure (F sd.1 x.1)) := by
    intro γ F
    unfold idealBytes
    simp only [Functor.map_map]
    generalize hn : 4 * (p.lambda / 8) = n
    have hn' : n = p.lambda / 8 + 3 * (p.lambda / 8) := by omega
    subst hn'
    have h := (uniformBytes_split_evalDistEq (p.lambda / 8) (3 * (p.lambda / 8))).map
      (fun uv => F uv.1 uv.2)
    rw [Functor.map_map] at h
    refine h.trans ?_
    simp only [map_bind, map_pure]
    exact EvalDistEq.refl _
  have hL := hsplit fun sd x => (p.treeKeyOf sd,
    bytesOf (p.wideField.mul (bitsOf uhash) (bitsOf sd) ^^^ bitsOf x) (3 * (p.lambda / 8)))
  have hR : ∀ kl : p.TreeKey, (fun e => (kl, (p.leafCommitOfExp e uhash).2)) <$>
      idealBytes (iv, t, 4 * (p.lambda / 8)) =ᵈ
        (fun c => (kl, c)) <$> (Subtype.val <$>
          ($ᵗ {b : ByteArray // b.size = 3 * (p.lambda / 8)})) := by
    intro kl
    refine (hsplit fun sd x => (kl,
      bytesOf (p.wideField.mul (bitsOf uhash) (bitsOf sd) ^^^ bitsOf x)
        (3 * (p.lambda / 8)))).trans ?_
    refine (EvalDistEq.bind_right _ fun sd => ?_).trans (EvalDistEq.bind_const _ _)
    have := (hmask sd.1).map (fun c => (kl, c))
    simp only [Functor.map_map] at this
    simpa [map_eq_bind_pure_comp] using this
  refine hL.trans ?_
  simp only [ParamSet.leafCommitOfExp] at hR ⊢
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ fun kl => (hR kl).symm.trans
    (by simp only [map_eq_bind_pure_comp, Function.comp_def]
        exact EvalDistEq.refl _))
  refine EvalDistEq.bind_right _ fun sd => ?_
  have hsd : p.treeKeyOf sd.1 = sd := Subtype.ext (p.normKey_of_size sd.2)
  have h2 := (hmask sd.1).map (fun c => (sd, c))
  simp only [hsd, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind] at h2 ⊢
  exact h2

/-- **A marked inner node's ideal outputs give its children fresh keys**, independent of what the
view shows, on FAEST's parameter sets: at the root and the inner nodes the two halves of the
children's string; at a leaf the seed, which the commitment hides, and the spare key. -/
theorem ParamSet.ggmTree_split (hp : p ∈ allParamSets) (iv : ByteArray)
    (hidden : Array ℕ) (α : ℕ) (hi : α < (p.ggmTree iv hidden uhash).inner) :
    (fun o => ((p.ggmTree iv hidden uhash).childKeys α o,
        (p.ggmTree iv hidden uhash).reveal α o)) <$>
        ((p.ggmTree iv hidden uhash).points α).mapM idealBytes =ᵈ
      (do
        let kl ← $ᵗ p.TreeKey
        let kr ← $ᵗ p.TreeKey
        let r ← (p.ggmTree iv hidden uhash).reveal α <$>
          ((p.ggmTree iv hidden uhash).points α).mapM idealBytes
        pure ((kl, kr), r)) := by
  have hL := tau_pos_two_le_leaves p hp
  by_cases h0 : α = 0
  · subst h0
    have hsplit0 := p.halves_evalDistEq iv 0
    simp only [ParamSet.ggmTree, ParamSet.treePoints, ↓reduceIte, List.mapM_cons, List.mapM_nil,
      bind_pure_comp, map_bind, map_pure, Functor.map_map, List.headD_cons, List.drop_succ_cons,
      List.drop_zero, show 0 < p.leaves - 1 by omega]
    have h1 := hsplit0.bind_left
      (fun kk => (fun b => (kk, [b])) <$> idealBytes (iv, 2 ^ 31 - 1, p.hiBytes))
    rw [bind_map_left] at h1
    simp only [bind_assoc, pure_bind] at h1
    refine h1.trans ?_
    exact EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_right _ fun kr =>
      (EvalDistEq.bind_const _ _).symm
  by_cases hi' : α < p.leaves - 1
  · have hsplit := p.halves_evalDistEq iv α
    simp only [ParamSet.ggmTree, ParamSet.treePoints, h0, hi', ↓reduceIte, List.mapM_cons,
      List.mapM_nil, bind_pure_comp, map_pure, Functor.map_map, List.headD_cons]
    have h1 := hsplit.map (fun kk => (kk, ([] : List ByteArray)))
    rw [Functor.map_map] at h1
    refine h1.trans ?_
    simp only [map_bind, map_pure]
    exact EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_right _ fun kr =>
      (EvalDistEq.map_const _ _).symm
  · -- A leaf: its expansion's seed and commitment, and the spare key (FAEST only: for
    -- FAEST-EM the leaves are not internal).
    cases hem : p.em
    swap
    · exfalso; simp only [ParamSet.ggmTree, ParamSet.treeInner, hem, ↓reduceIte] at hi; omega
    have hlt : α < 2 * p.leaves - 1 := by
      have := hi; simp only [ParamSet.ggmTree, p.treeInner_of_em_false hem] at this; exact this
    simp only [ParamSet.ggmTree, ParamSet.treePoints, h0, hi', hlt, ↓reduceIte,
      ParamSet.leafBytes, hem, Bool.false_eq_true, List.mapM_cons, List.mapM_nil,
      bind_pure_comp, map_bind, map_pure, Functor.map_map, List.headD_cons]
    have h1 := (p.leafCommit_split hp iv uhash (p.leafTree α + p.leaves - 1)).bind_left
      (fun pr => (fun s => ((pr.1, p.treeKeyOf s), [pr.2])) <$>
        idealBytes (iv, spareTweak, p.lambda / 8))
    rw [bind_map_left] at h1
    refine h1.trans ?_
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun kl => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ fun kr => EvalDistEq.bind_right _ fun a =>
      (EvalDistEq.map_const _ _).symm)
    have htk : ∀ s : p.TreeKey, p.treeKeyOf s.1 = s := fun s => Subtype.ext (p.normKey_of_size s.2)
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    simp only [idealBytes, bind_map_left, htk]
    exact EvalDistEq.refl _

end FAEST
