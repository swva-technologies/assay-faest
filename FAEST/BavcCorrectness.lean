/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.GgmTree
public import FAEST.VoleExtraction
public import FAEST.ViewShift

/-!
# The honest opening reconstructs the commitment

For the batch vector commitment of a root key and the opening of all leaves but one per small
tree (`bavcOpen`), the verifier's reconstruction (`bavcReconstructWith`) succeeds, recomputes the
commitment `h`, and gives the prover's seeds off the hidden leaves.

* The hidden paths' marks (`hiddenPaths`) mark exactly the hidden leaves among the leaves, and
  at most as many nodes as the count the opening checks.
* Counting the edges between marked nodes, the nodes the opening reveals (the unmarked children
  of marked nodes) number the marked nodes, plus one, minus twice the hidden leaves; so the
  opening's size check bounds them by `T_open`.
* The verifier's walk (`keysStep`) marks the same nodes and reads the revealed nodes back from
  the opening; the expansion (`expandStep`) recomputes every unmarked node.

## Main results

* `FAEST.ParamSet.bavcKeys_bavcOpen` — the verifier's keys are the GGM tree's nodes off the
  hidden paths.
* `FAEST.ParamSet.bavcReconstructWith_bavcOpen` — the reconstruction gives `h` and the prover's
  seeds off the hidden leaves.
-/

@[expose] public section

open Finset Assay
open Assay.Kat.Bytes (extract_foldl_append_block getElem?_flatMap_range foldl_append_eq
  extract_append_of_le)

namespace FAEST

variable {p : ParamSet}

/-- The trees' parameters the proofs need, for every parameter set. -/
theorem treeShape_facts : ∀ p ∈ allParamSets, 1 ≤ p.tau ∧ 0 < p.lambda / 8 := by
  decide

/-! ## The hidden paths' marks -/

/-- The number of marked nodes among the first `n`. -/
def markSum (n : ℕ) (s : Array Bool) : ℕ := ∑ β ∈ range n, if s[β]! then 1 else 0

/-- Marking a node adds at most one marked node. -/
theorem markSum_set!_le (n : ℕ) (s : Array Bool) (j : ℕ) :
    markSum n (s.set! j true) ≤ markSum n s + 1 := by
  -- Pointwise, the new marks are the old ones plus at most node `j`.
  unfold markSum
  calc ∑ β ∈ range n, (if (s.set! j true)[β]! then 1 else 0)
      ≤ ∑ β ∈ range n, ((if s[β]! then 1 else 0) + if β = j then 1 else 0) := by
        refine Finset.sum_le_sum fun β _ => ?_
        by_cases hβ : β = j
        · subst hβ; split_ifs <;> simp_all
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hβ)]; simp [hβ]
    _ ≤ ∑ β ∈ range n, (if s[β]! then 1 else 0) + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        split_ifs <;> omega

/-- Hidden leaves in their trees: `hidden[i] < 2^depth i` for each small tree `i`. -/
def ParamSet.ValidHidden (p : ParamSet) (hidden : Array ℕ) : Prop :=
  ∀ i < p.tau, hidden[i]! < p.width i

/-- The marks while the hidden paths are built: of the tree's size, the leaves marked are the
hidden leaves of the trees `done`, all of which are marked, and the count `nh` is at least the
number of marked nodes. -/
def ParamSet.MarkInv (p : ParamSet) (hidden : Array ℕ) (done : List ℕ) (s : Array Bool)
    (nh : ℕ) : Prop :=
  s.size = 2 * p.leaves - 1 ∧
    (∀ c, p.leaves - 1 ≤ c → s[c]! = true → ∃ i ∈ done, c = p.posInTree i hidden[i]!) ∧
    (∀ i ∈ done, s[p.posInTree i hidden[i]!]! = true) ∧ markSum (2 * p.leaves - 1) s ≤ nh

/-- A step of the climb keeps the marks' invariant, from a node of the tree. -/
theorem ParamSet.markInv_climbStep {hidden : Array ℕ} {done : List ℕ}
    {b : Array Bool × ℕ × ℕ} (hb : p.MarkInv hidden done b.1 b.2.1)
    (hα : b.2.2 < 2 * p.leaves - 1) (x : ℕ) :
    p.MarkInv hidden done (climbStep b x).1 (climbStep b x).2.1 ∧
      (climbStep b x).2.2 < 2 * p.leaves - 1 := by
  obtain ⟨hsz, hleaf, hdone, hsum⟩ := hb
  unfold climbStep
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp only
    have hpar : (b.2.2 - 1) / 2 < p.leaves - 1 := by omega
    refine ⟨⟨by rw [Array.size_set!]; exact hsz, fun c hc hm => ?_, fun i hi =>
      Assay.getElem!_set!_of_eq _ (hdone i hi), le_trans (markSum_set!_le _ _ _) (by omega)⟩,
      by omega⟩
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega)] at hm
    exact hleaf c hc hm
  · exact ⟨⟨hsz, hleaf, hdone, hsum⟩, hα⟩

/-- The climbs from the hidden leaves keep the marks' invariant, the trees done growing. -/
theorem ParamSet.markInv_foldl_markStep {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) :
    ∀ (l done : List ℕ) (b : Array Bool × ℕ), (∀ i ∈ l, i < p.tau) →
      p.MarkInv hidden done b.1 b.2 →
      p.MarkInv hidden (done ++ l) (l.foldl (p.markStep hidden) b).1
        (l.foldl (p.markStep hidden) b).2
  | [], done, b, _, hb => by simpa using hb
  | i :: l, done, b, hl, hb => by
    have hi := hl i List.mem_cons_self
    have hpos := p.posInTree_lt hi (hval i hi)
    obtain ⟨hsz, hleaf, hdone, hsum⟩ := hb
    -- Mark the hidden leaf of tree `i`, then climb.
    have hstart : p.MarkInv hidden (done ++ [i])
        (b.1.set! (p.posInTree i hidden[i]!) true) (b.2 + 1) := by
      refine ⟨by rw [Array.size_set!]; exact hsz, fun c hc hm => ?_, fun j hj => ?_,
        le_trans (markSum_set!_le _ _ _) (by omega)⟩
      · by_cases hce : c = p.posInTree i hidden[i]!
        · exact ⟨i, by simp, hce⟩
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hce)] at hm
          obtain ⟨j, hj, hcj⟩ := hleaf c hc hm
          exact ⟨j, by simp [hj], hcj⟩
      · rcases List.mem_append.1 hj with hj | hj
        · exact Assay.getElem!_set!_of_eq _ (hdone j hj)
        · simp only [List.mem_singleton] at hj; subst hj
          exact Array.getElem!_set!_self _ _ _ (by rw [hsz]; exact hpos)
    have hclimb : ∀ (m : List ℕ) (c : Array Bool × ℕ × ℕ),
        p.MarkInv hidden (done ++ [i]) c.1 c.2.1 → c.2.2 < 2 * p.leaves - 1 →
        p.MarkInv hidden (done ++ [i]) (m.foldl climbStep c).1 (m.foldl climbStep c).2.1 := by
      intro m
      induction m with
      | nil => exact fun c hc _ => hc
      | cons x m ih =>
        intro c hc hα
        have := p.markInv_climbStep hc hα x
        exact ih _ this.1 this.2
    have h := hclimb (List.range' 0 (2 * p.k + 2))
      (b.1.set! (p.posInTree i hidden[i]!) true, b.2 + 1, p.posInTree i hidden[i]!) hstart hpos
    rw [List.foldl_cons, show done ++ i :: l = (done ++ [i]) ++ l by simp]
    exact ParamSet.markInv_foldl_markStep hval l (done ++ [i]) _
      (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h

/-- **The hidden paths' marks**: of the tree's size; among the leaves, exactly the hidden leaves
are marked; and the count `nh` is at least the number of marked nodes. -/
theorem ParamSet.markInv_hiddenPaths {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) :
    p.MarkInv hidden (List.range' 0 p.tau) (p.hiddenPaths hidden).1
      (p.hiddenPaths hidden).2 := by
  rw [p.hiddenPaths_eq_foldl]
  refine p.markInv_foldl_markStep hval _ [] _ (fun i hi => by simp at hi; omega)
    ⟨Array.size_replicate, fun c _ hm => ?_, fun i hi => by simp at hi, ?_⟩
  · exfalso
    have : (Array.replicate (2 * p.leaves - 1) false)[c]! = false := by
      by_cases hc : c < 2 * p.leaves - 1
      · rw [getElem!_pos _ _ (by simpa using hc)]; simp
      · rw [getElem!_neg _ _ (by simpa using hc)]; rfl
    simp_all
  · unfold markSum
    refine le_of_eq (Finset.sum_eq_zero fun β hβ => ?_)
    rw [getElem!_pos _ _ (by simpa using hβ)]; simp

/-! ## Counting the revealed nodes -/

/-- The nodes `1, …, 2n` are the children of the internal nodes `0, …, n - 1`. -/
theorem sum_range_children (f : ℕ → ℕ) :
    ∀ n, ∑ β ∈ range (2 * n + 1), f β = f 0 + ∑ i ∈ range n, (f (2 * i + 1) + f (2 * i + 2))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_range_children f n, Finset.sum_range_succ]
    ring_nf

/-- **The revealed nodes, counted**: in marks closed upwards and downwards with the root marked,
the internal nodes with exactly one marked child, plus twice the marked leaves, number the
marked nodes plus one (each marked node but the root is a marked node's child). -/
theorem revealed_add_two_mul_leaves (n : ℕ) (s : Array Bool) (hpc : ParentClosed s)
    (hcc : ∀ i < n, s[i]! = true → s[2 * i + 1]! = true ∨ s[2 * i + 2]! = true)
    (hroot : s[0]! = true) :
    (∑ i ∈ range n, if (s[2 * i + 1]! != s[2 * i + 2]!) = true then 1 else 0) +
        2 * ∑ β ∈ Ico n (2 * n + 1), (if s[β]! then 1 else 0) =
      markSum (2 * n + 1) s + 1 := by
  -- Each internal node's marked children, plus one if exactly one is marked, are twice its mark.
  have hnode : ∀ i < n, ((if s[2 * i + 1]! then 1 else 0) + (if s[2 * i + 2]! then 1 else 0)) +
      (if (s[2 * i + 1]! != s[2 * i + 2]!) = true then 1 else 0) =
        2 * (if s[i]! then 1 else 0) := by
    intro i hi
    have h1 : s[2 * i + 1]! = true → s[i]! = true := fun h => by
      have := hpc _ h (by omega); rwa [show (2 * i + 1 - 1) / 2 = i by omega] at this
    have h2 : s[2 * i + 2]! = true → s[i]! = true := fun h => by
      have := hpc _ h (by omega); rwa [show (2 * i + 2 - 1) / 2 = i by omega] at this
    have h3 := hcc i hi
    cases ha : s[2 * i + 1]! <;> cases hb : s[2 * i + 2]! <;> cases hc : s[i]! <;> simp_all
  have hsplit := Finset.sum_range_add_sum_Ico (fun β => if s[β]! then 1 else 0)
    (show n ≤ 2 * n + 1 by omega)
  have hch := sum_range_children (fun β => if s[β]! then 1 else 0) n
  have hsum := Finset.sum_congr rfl fun i hi => hnode i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold markSum
  simp only [hroot, ite_true] at hch
  omega

/-- The marked leaves of the hidden paths are the `τ` hidden leaves. -/
theorem ParamSet.markedLeaves_hiddenPaths {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) :
    ∑ β ∈ Ico (p.leaves - 1) (2 * p.leaves - 1),
      (if (p.hiddenPaths hidden).1[β]! then 1 else 0) = p.tau := by
  obtain ⟨-, hleaf, hdone, -⟩ := p.markInv_hiddenPaths hval
  rw [Finset.sum_boole, Nat.cast_id]
  have : (Ico (p.leaves - 1) (2 * p.leaves - 1)).filter
      (fun β => (p.hiddenPaths hidden).1[β]! = true) =
      (range p.tau).image fun i => p.posInTree i hidden[i]! := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, -⟩, hm⟩
      obtain ⟨i, hi, rfl⟩ := hleaf β hlo hm
      exact ⟨i, by simpa using hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨p.posInTree_ge _ _, p.posInTree_lt hi (hval i hi)⟩,
        hdone i (by simp; omega)⟩
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact (p.posInTree_inj (Finset.mem_range.1 hi) (hval i (Finset.mem_range.1 hi))
    (Finset.mem_range.1 hj) (hval j (Finset.mem_range.1 hj)) hij).1

/-! ## The opening -/

/-- The node the opening reveals at step `r` of its walk, for the internal node
`i = L - 2 - r`: its unmarked child when exactly one child is marked. -/
def ParamSet.revealAt (p : ParamSet) (s : Array Bool) (r : ℕ) : Option ℕ :=
  let i := p.leaves - 2 - r
  if (s[2 * i + 1]! != s[2 * i + 2]!) = true then
    some (2 * i + 1 + if s[2 * i + 1]! = true then 1 else 0)
  else none

/-- The nodes the opening reveals, in its order: `revealAt` over the internal nodes. -/
def ParamSet.revealed (p : ParamSet) (s : Array Bool) : List ℕ :=
  (List.range' 0 (p.leaves - 1)).filterMap (p.revealAt s)

/-- The hidden paths' marks as the walks use them: of the tree's size, closed both ways, the
root marked, each internal node marked exactly when a child is, and among the leaves exactly the
`τ` hidden leaves marked. -/
structure ParamSet.PathMarks (p : ParamSet) (hidden : Array ℕ) (s : Array Bool) : Prop where
  /-- The tree's size. -/
  size : s.size = 2 * p.leaves - 1
  /-- Closed upwards. -/
  parent : ParentClosed s
  /-- An internal node is marked exactly when a child is. -/
  inner : ∀ i < p.leaves - 1, s[i]! = (s[2 * i + 1]! || s[2 * i + 2]!)
  /-- The root is marked. -/
  root : s[0]! = true
  /-- The marked leaves are the hidden leaves. -/
  leaf : ∀ c, p.leaves - 1 ≤ c → (s[c]! = true ↔ ∃ i < p.tau, c = p.posInTree i hidden[i]!)

/-- The hidden paths' marks, for hidden leaves in their trees. -/
theorem ParamSet.pathMarks_hiddenPaths (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) : p.PathMarks hidden (p.hiddenPaths hidden).1 := by
  obtain ⟨hsz, hleaf, hdone, -⟩ := p.markInv_hiddenPaths hval
  have hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1 :=
    fun i hi => p.posInTree_lt hi (hval i hi)
  have hpc := p.parentClosed_hiddenPaths hvalid (leaves_lt_climbFuel p hp)
  have hcc := p.childClosed_hiddenPaths hvalid
  have htau := (treeShape_facts p hp).1
  refine ⟨hsz, hpc, fun i hi => ?_, hpc.root _ (hdone 0 (by simp; omega)), fun c hc => ?_⟩
  · have h1 : (p.hiddenPaths hidden).1[2 * i + 1]! = true →
        (p.hiddenPaths hidden).1[i]! = true := fun h => by
      have := hpc _ h (by omega); rwa [show (2 * i + 1 - 1) / 2 = i by omega] at this
    have h2 : (p.hiddenPaths hidden).1[2 * i + 2]! = true →
        (p.hiddenPaths hidden).1[i]! = true := fun h => by
      have := hpc _ h (by omega); rwa [show (2 * i + 2 - 1) / 2 = i by omega] at this
    have h3 := hcc i hi
    cases ha : (p.hiddenPaths hidden).1[2 * i + 1]! <;>
      cases hb : (p.hiddenPaths hidden).1[2 * i + 2]! <;>
      cases hc : (p.hiddenPaths hidden).1[i]! <;> simp_all
  · constructor
    · intro hm
      obtain ⟨i, hi, hci⟩ := hleaf c hc hm
      exact ⟨i, by simpa using hi, hci⟩
    · rintro ⟨i, hi, rfl⟩
      exact hdone i (by simp; omega)

/-- With marks fixed by the walk, the opening's walk appends the revealed nodes and keeps the
marks. -/
theorem ParamSet.foldl_openStep (nodes : Array ByteArray) {s : Array Bool}
    (hfix : ∀ i < p.leaves - 1, s.set! i (s[2 * i + 1]! || s[2 * i + 2]!) = s) :
    ∀ (l : List ℕ) (acc : ByteArray), (∀ r ∈ l, r < p.leaves - 1) →
      l.foldl (p.openStep nodes) (acc, s) =
        ((l.filterMap fun r =>
          let i := p.leaves - 2 - r
          if (s[2 * i + 1]! != s[2 * i + 2]!) = true then
            some (2 * i + 1 + if s[2 * i + 1]! = true then 1 else 0)
          else none).foldl (fun a c => a ++ nodes[c]!) acc, s)
  | [], _, _ => rfl
  | r :: l, acc, hl => by
    have hr := hl r List.mem_cons_self
    have hfix' := hfix (p.leaves - 2 - r) (by omega)
    rw [List.foldl_cons]
    unfold ParamSet.openStep
    simp only [hfix']
    by_cases h : (s[2 * (p.leaves - 2 - r) + 1]! != s[2 * (p.leaves - 2 - r) + 2]!) = true
    · simp only [h, ↓reduceIte]
      rw [List.filterMap_cons_some
        (b := 2 * (p.leaves - 2 - r) + 1 + if s[2 * (p.leaves - 2 - r) + 1]! = true then 1 else 0)
        (by simp only [h, ↓reduceIte]), List.foldl_cons]
      exact ParamSet.foldl_openStep nodes hfix l _ (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    · rw [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [List.filterMap_cons_none (by simp only [h, Bool.false_eq_true, ↓reduceIte])]
      exact ParamSet.foldl_openStep nodes hfix l _ (fun r hr => hl r (List.mem_cons_of_mem _ hr))

/-- A list's `filterMap` has as many entries as the list has entries that map to some value. -/
theorem length_filterMap_range' {β : Type} (g : ℕ → Option β) :
    ∀ n, ((List.range' 0 n).filterMap g).length =
      ∑ r ∈ range n, if (g r).isSome then 1 else 0
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_concat, List.filterMap_append, List.length_append,
      length_filterMap_range' g n, Finset.sum_range_succ, Nat.zero_add]
    congr 1
    cases hg : g n <;> simp [hg]

/-- The revealed nodes number the internal nodes with exactly one marked child. -/
theorem ParamSet.length_revealed (s : Array Bool) :
    (p.revealed s).length =
      ∑ i ∈ range (p.leaves - 1), if (s[2 * i + 1]! != s[2 * i + 2]!) = true then 1 else 0 := by
  unfold ParamSet.revealed
  rw [length_filterMap_range', ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr := Finset.mem_range.1 hr
  rw [show p.revealAt s (p.leaves - 1 - 1 - r) = p.revealAt s (p.leaves - 2 - r) from rfl]
  simp only [ParamSet.revealAt, show p.leaves - 2 - (p.leaves - 2 - r) = r by omega]
  split_ifs <;> simp_all

/-- **The opening reveals at most `T_open` nodes**: its size check passes only then. -/
theorem ParamSet.length_revealed_le (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hval : p.ValidHidden hidden)
    (hcheck : (p.hiddenPaths hidden).2 + 1 ≤ p.tOpen + 2 * p.tau) :
    (p.revealed (p.hiddenPaths hidden).1).length ≤ p.tOpen := by
  -- The revealed nodes plus twice the `τ` hidden leaves are the marked nodes plus one.
  have hm := p.pathMarks_hiddenPaths hp hval
  have hL : 1 ≤ p.leaves := by
    have := p.posInTree_lt (i := 0) (j := 0) (treeShape_facts p hp).1
      (Nat.two_pow_pos _); omega
  have hcount := revealed_add_two_mul_leaves (p.leaves - 1) _ hm.parent
    (fun i hi h => by rw [hm.inner i hi] at h; simpa using h) hm.root
  rw [show 2 * (p.leaves - 1) + 1 = 2 * p.leaves - 1 by omega,
    p.markedLeaves_hiddenPaths hval] at hcount
  have hsum := (p.markInv_hiddenPaths hval).2.2.2
  rw [p.length_revealed]
  omega

/-- Writing an entry's own value back leaves an array unchanged. -/
theorem set!_getElem!_self {α : Type} [Inhabited α] (s : Array α) (i : ℕ) : s.set! i s[i]! = s := by
  by_cases h : i < s.size
  · rw [getElem!_pos s i h]
    simp [Array.set!, Array.setIfInBounds, h]
  · simp [Array.set!, Array.setIfInBounds, h]

/-- **The honest opening's layout**: when it succeeds, the hidden leaves' commitments, then the
revealed nodes in the walk's order, then zero padding to `τ · comBytes + T_open · λ/8` bytes. -/
theorem ParamSet.bavcOpen_eq_some (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) {vc : Bavc} {decom : ByteArray}
    (h : p.bavcOpen vc hidden = some decom) :
    (p.hiddenPaths hidden).2 + 1 ≤ p.tOpen + 2 * p.tau ∧
      decom = (p.revealed (p.hiddenPaths hidden).1).foldl (fun a c => a ++ vc.nodes[c]!)
          ((List.range' 0 p.tau).foldl (fun acc i => acc ++ vc.coms[p.leafOffset i + hidden[i]!]!)
            ByteArray.empty) ++
        ByteArray.mk (Array.replicate (p.tau * p.comBytes + p.tOpen * (p.lambda / 8) -
          ((p.revealed (p.hiddenPaths hidden).1).foldl (fun a c => a ++ vc.nodes[c]!)
            ((List.range' 0 p.tau).foldl
              (fun acc i => acc ++ vc.coms[p.leafOffset i + hidden[i]!]!)
              ByteArray.empty)).size) 0) := by
  -- The size check passed, and with the marks fixed by the walk, it appends the revealed nodes.
  have hm := p.pathMarks_hiddenPaths hp hval
  rw [p.bavcOpen_eq_foldl] at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hc
    rw [p.foldl_openStep vc.nodes (fun i hi => by rw [← hm.inner i hi, set!_getElem!_self]) _ _
      (fun r hr => by simp at hr; omega)] at h
    exact ⟨hc.2, (Option.some.inj h).symm⟩

/-! ## The verifier's walk -/

/-- Marking positions `P i` for `i ∈ l`: a node is marked if it was, or it is in bounds and one
of them. -/
theorem getElem!_foldl_set!_true (P : ℕ → ℕ) :
    ∀ (l : List ℕ) (s : Array Bool) (c : ℕ),
      ((l.foldl (fun s i => s.set! (P i) true) s)[c]! = true ↔
        s[c]! = true ∨ (c < s.size ∧ ∃ i ∈ l, c = P i)) ∧
      (l.foldl (fun s i => s.set! (P i) true) s).size = s.size
  | [], s, c => by simp
  | i :: l, s, c => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := getElem!_foldl_set!_true P l (s.set! (P i) true) c
    rw [Array.size_set!] at h1 h2
    refine ⟨?_, h2⟩
    rw [h1]
    by_cases hc : c = P i
    · subst hc
      by_cases hs : P i < s.size
      · rw [Array.getElem!_set!_self _ _ _ hs]; simp [hs]
      · simp only [Array.set!, Array.setIfInBounds, hs, ↓reduceDIte]
        rw [getElem!_neg s _ hs]; simp
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hc)]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨hcs, j, hj, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hcs, j, Or.inr hj, rfl⟩
      · rintro (h | ⟨hcs, j, rfl | hj, rfl⟩)
        · exact Or.inl h
        · exact absurd rfl hc
        · exact Or.inr ⟨hcs, j, hj, rfl⟩

/-- **The verifier's walk**: from marks agreeing with the hidden paths' on the leaves, after `m`
steps the walk has read the revealed nodes of its first `m` steps from consecutive `λ/8`-byte
blocks of the opening, and its marks agree with the hidden paths' from node `L - 1 - m` on. -/
theorem ParamSet.foldl_keysStep {hidden : Array ℕ} {S0 : Array Bool} (hm : p.PathMarks hidden S0)
    (N : ℕ → ByteArray) (decom : ByteArray) (start stop : ℕ) (s1 : Array Bool)
    (hs1size : s1.size = 2 * p.leaves - 1) (hs1 : ∀ c, p.leaves - 1 ≤ c → s1[c]! = S0[c]!)
    (E : Array ByteArray) (hE : E.size = 2 * p.leaves - 1)
    (hblock : ∀ m < p.leaves - 1, ∀ c, p.revealAt S0 m = some c →
      start + ((List.range' 0 m).filterMap (p.revealAt S0)).length * (p.lambda / 8) ≠ stop ∧
      decom.extract (start + ((List.range' 0 m).filterMap (p.revealAt S0)).length * (p.lambda / 8))
        (start + ((List.range' 0 m).filterMap (p.revealAt S0)).length * (p.lambda / 8) +
          p.lambda / 8) = N c) :
    ∀ m ≤ p.leaves - 1, ∃ s k,
      (List.range m).foldl (p.keysStep decom stop) (some (s1, E, start)) =
        some (s, k, start + ((List.range' 0 m).filterMap (p.revealAt S0)).length * (p.lambda / 8)) ∧
      s.size = 2 * p.leaves - 1 ∧ (∀ c, p.leaves - 1 - m ≤ c → s[c]! = S0[c]!) ∧
      k.size = 2 * p.leaves - 1 ∧ ∀ c ∈ (List.range' 0 m).filterMap (p.revealAt S0), k[c]! = N c
  | 0, _ => ⟨s1, E, by simp, hs1size, fun c hc => hs1 c (by omega), hE, by simp⟩
  | m + 1, hmL => by
    obtain ⟨s, k, hfold, hsz, hs, hk, hkv⟩ := ParamSet.foldl_keysStep hm N decom start stop s1
      hs1size hs1 E hE hblock m (by omega)
    -- Step `m` handles node `i = L - 2 - m`, whose children the marks already agree on.
    have hl : s[2 * (p.leaves - 2 - m) + 1]! = S0[2 * (p.leaves - 2 - m) + 1]! := hs _ (by omega)
    have hr : s[2 * (p.leaves - 2 - m) + 2]! = S0[2 * (p.leaves - 2 - m) + 2]! := hs _ (by omega)
    have hin := hm.inner (p.leaves - 2 - m) (by omega)
    have hmark : ∀ c, p.leaves - 1 - (m + 1) ≤ c →
        (s.set! (p.leaves - 2 - m) (S0[2 * (p.leaves - 2 - m) + 1]! ||
          S0[2 * (p.leaves - 2 - m) + 2]!))[c]! = S0[c]! := by
      intro c hc
      by_cases hci : c = p.leaves - 2 - m
      · subst hci
        rw [← hin, Array.getElem!_set!_self _ _ _ (by omega)]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hci)]
        exact hs c (by omega)
    rw [List.range_succ, List.foldl_append, hfold, List.foldl_cons, List.foldl_nil,
      List.range'_concat, List.filterMap_append]
    unfold ParamSet.keysStep
    simp only [Option.bind_some, hl, hr]
    by_cases hd : (S0[2 * (p.leaves - 2 - m) + 1]! != S0[2 * (p.leaves - 2 - m) + 2]!) = true
    · have hrev : p.revealAt S0 m = some (2 * (p.leaves - 2 - m) + 1 +
          if S0[2 * (p.leaves - 2 - m) + 1]! = true then 1 else 0) := by
        simp only [ParamSet.revealAt, hd, ↓reduceIte]
      obtain ⟨hne, hext⟩ := hblock m (by omega) _ hrev
      simp only [hd, ↓reduceIte, hne, Nat.zero_add, Nat.one_mul]
      rw [List.filterMap_cons_some hrev, List.filterMap_nil, List.length_append,
        List.length_singleton, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      refine ⟨_, _, rfl, by rw [Array.size_set!, hsz], hmark, by rw [Array.size_set!, hk],
        fun c hc => ?_⟩
      · rcases List.mem_append.1 hc with hc | hc
        · have hcne : c ≠ 2 * (p.leaves - 2 - m) + 1 +
              if S0[2 * (p.leaves - 2 - m) + 1]! = true then 1 else 0 := by
            rintro rfl
            obtain ⟨r, hr, hrc⟩ := List.mem_filterMap.1 hc
            have hr' := List.mem_range'.1 hr
            simp only [ParamSet.revealAt] at hrc
            split_ifs at hrc <;> simp at hrc <;> omega
          rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hcne)]
          exact hkv c hc
        · simp only [List.mem_singleton] at hc
          subst hc
          rw [Array.getElem!_set!_self _ _ _ (by rw [hk]; split_ifs <;> omega), ← hext]
    · rw [Bool.not_eq_true] at hd
      have hrev : p.revealAt S0 m = none := by
        simp only [ParamSet.revealAt, hd, Bool.false_eq_true, ↓reduceIte]
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.one_mul]
      rw [List.filterMap_cons_none hrev, List.filterMap_nil, List.append_nil]
      exact ⟨_, _, rfl, by rw [Array.size_set!, hsz], hmark, hk, hkv⟩

/-! ## The commitment's parts -/

/-- A node below the root has `λ/8` bytes. -/
theorem ParamSet.size_nodeVal (rootKey iv : ByteArray) {c : ℕ} (hc : 1 ≤ c) :
    (p.nodeVal rootKey iv c).size = p.lambda / 8 := by
  obtain ⟨α, rfl⟩ : ∃ α, c = α + 1 := ⟨c - 1, by omega⟩
  rw [ParamSet.nodeVal]
  split_ifs <;> simp only [ByteArray.size_extract, size_prg] <;> omega

/-- The left child of node `i` is the first half of its PRG output. -/
theorem ParamSet.nodeVal_left (rootKey iv : ByteArray) (i : ℕ) :
    p.nodeVal rootKey iv (2 * i + 1) =
      (p.prg (p.nodeVal rootKey iv i) iv i (2 * (p.lambda / 8))).extract 0 (p.lambda / 8) := by
  rw [ParamSet.nodeVal]
  simp [show 2 * i / 2 = i by omega]

/-- The right child of node `i` is the second half of its PRG output. -/
theorem ParamSet.nodeVal_right (rootKey iv : ByteArray) (i : ℕ) :
    p.nodeVal rootKey iv (2 * i + 2) =
      (p.prg (p.nodeVal rootKey iv i) iv i (2 * (p.lambda / 8))).extract (p.lambda / 8)
        (2 * (p.lambda / 8)) := by
  rw [show 2 * i + 2 = (2 * i + 1) + 1 from rfl, ParamSet.nodeVal]
  simp [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]

/-- The prover's leaf commitments, small tree by small tree. -/
theorem ParamSet.getElem!_coms_bavcCommitWith (hash0 hash1 : ByteArray → ByteArray)
    (rootKey iv : ByteArray) {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) :
    (p.bavcCommitWith hash0 hash1 rootKey iv).coms[p.leafOffset i + j]! =
      (p.leafCommit (p.ggmNodes rootKey iv)[p.posInTree i j]! iv
        (if p.em then ByteArray.empty else hash0 iv) i).2 := by
  -- The flattened list, read through `getElem?`.
  have h := getElem?_flatMap_range (fun i => (p.commitLeaves (p.ggmNodes rootKey iv) iv
    (if p.em then ByteArray.empty else hash0 iv) i).map Prod.snd) p.tau i hi j
    (by simpa [ParamSet.commitLeaves] using hj)
  simp only [ParamSet.commitLeaves, List.length_map, List.length_range] at h
  simp only [ParamSet.bavcCommitWith, List.flatMap_map]
  rw [getElem!_def, List.getElem?_toArray, p.leafOffset_eq_sum]
  simp only [ParamSet.commitLeaves] at h ⊢
  rw [h]
  simp [hj]

/-- The prover's leaf seeds, small tree by small tree. -/
theorem ParamSet.getElem!_seeds_bavcCommitWith (hash0 hash1 : ByteArray → ByteArray)
    (rootKey iv : ByteArray) {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) :
    (p.bavcCommitWith hash0 hash1 rootKey iv).seeds[p.leafOffset i + j]! =
      (p.leafCommit (p.ggmNodes rootKey iv)[p.posInTree i j]! iv
        (if p.em then ByteArray.empty else hash0 iv) i).1 := by
  -- The flattened list, read through `getElem?`.
  have h := getElem?_flatMap_range (fun i => (p.commitLeaves (p.ggmNodes rootKey iv) iv
    (if p.em then ByteArray.empty else hash0 iv) i).map Prod.fst) p.tau i hi j
    (by simpa [ParamSet.commitLeaves] using hj)
  simp only [ParamSet.commitLeaves, List.length_map, List.length_range] at h
  simp only [ParamSet.bavcCommitWith, List.flatMap_map]
  rw [getElem!_def, List.getElem?_toArray, p.leafOffset_eq_sum]
  simp only [ParamSet.commitLeaves] at h ⊢
  rw [h]
  simp [hj]

/-! ## The verifier's keys -/

/-- The revealed nodes before step `m`, the one at step `m`, then the rest. -/
theorem ParamSet.revealed_eq_append {s : Array Bool} {m c : ℕ} (hm : m < p.leaves - 1)
    (hc : p.revealAt s m = some c) :
    p.revealed s = (List.range' 0 m).filterMap (p.revealAt s) ++
      c :: (List.range' (m + 1) (p.leaves - 1 - (m + 1))).filterMap (p.revealAt s) := by
  unfold ParamSet.revealed
  obtain ⟨n, hn⟩ : ∃ n, p.leaves - 1 = m + (n + 1) := ⟨p.leaves - 1 - (m + 1), by omega⟩
  rw [hn, show m + (n + 1) - (m + 1) = n by omega, ← List.range'_append, List.range'_succ]
  simp only [Nat.zero_add, Nat.one_mul]
  rw [List.filterMap_append, List.filterMap_cons_some hc]

/-- An unmarked node with a marked parent is revealed. -/
theorem ParamSet.mem_revealed {hidden : Array ℕ} {S0 : Array Bool} (hm : p.PathMarks hidden S0)
    {c : ℕ} (hc1 : 1 ≤ c) (hc : c < 2 * p.leaves - 1) (hcm : S0[c]! = false)
    (hq : S0[(c - 1) / 2]! = true) : c ∈ p.revealed S0 := by
  -- The parent `q` is internal, so step `L - 2 - q` reveals its unmarked child `c`.
  have hqL : (c - 1) / 2 < p.leaves - 1 := by omega
  refine List.mem_filterMap.2 ⟨p.leaves - 2 - (c - 1) / 2,
    List.mem_range'_1.2 ⟨by omega, by omega⟩, ?_⟩
  have hin := hm.inner _ hqL
  simp only [ParamSet.revealAt, show p.leaves - 2 - (p.leaves - 2 - (c - 1) / 2) = (c - 1) / 2 by
    omega]
  rcases show c = 2 * ((c - 1) / 2) + 1 ∨ c = 2 * ((c - 1) / 2) + 2 by omega with hcl | hcr
  · rw [← hcl, hcm] at hin ⊢
    rw [hin] at hq
    simp only [Bool.false_or] at hq
    rw [hq]
    simp only [Bool.false_bne, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
  · rw [← hcr, hcm] at hin ⊢
    rw [hin] at hq
    simp only [Bool.or_false] at hq
    rw [hq]
    simp only [Bool.bne_false, ↓reduceIte, Option.some.injEq]
    omega

/-- **The expansion**: with marks `s` those of the hidden paths and keys right at the unmarked
nodes with marked parents, after the first `n` steps the keys are right at every unmarked node
whose parent is marked or below `n`. -/
theorem ParamSet.foldl_expandStep {hidden : Array ℕ} {S0 : Array Bool}
    (hm : p.PathMarks hidden S0) (rootKey iv : ByteArray) {s : Array Bool}
    (hs : ∀ c : ℕ, s[c]! = S0[c]!) {keys0 : Array ByteArray} (hsz : keys0.size = 2 * p.leaves - 1)
    (h0 : ∀ c : ℕ, 1 ≤ c → c < 2 * p.leaves - 1 → S0[c]! = false → S0[(c - 1) / 2]! = true →
      keys0[c]! = p.nodeVal rootKey iv c) :
    ∀ n ≤ p.leaves - 1, ((List.range n).foldl (p.expandStep iv s) keys0).size =
        2 * p.leaves - 1 ∧
      ∀ c : ℕ, 1 ≤ c → c < 2 * p.leaves - 1 → S0[c]! = false →
        ((c - 1) / 2 < n ∨ S0[(c - 1) / 2]! = true) →
        ((List.range n).foldl (p.expandStep iv s) keys0)[c]! = p.nodeVal rootKey iv c
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil]
    exact ⟨hsz, fun c hc1 hc hcm hq => h0 c hc1 hc hcm (hq.resolve_left (by omega))⟩
  | n + 1, hn => by
    obtain ⟨hsz', hkeys⟩ := ParamSet.foldl_expandStep hm rootKey iv hs hsz h0 n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (p.expandStep iv s) keys0 = keys at hsz' hkeys
    unfold ParamSet.expandStep
    rw [hs n]
    by_cases hn0 : S0[n]! = true
    · simp only [hn0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hsz', fun c hc1 hc hcm hq => hkeys c hc1 hc hcm ?_⟩
      rcases hq with hq | hq
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
        · exact Or.inl hq
        · exact Or.inr (hq ▸ hn0)
      · exact Or.inr hq
    · rw [Bool.not_eq_true] at hn0
      simp only [hn0, Bool.not_false, ↓reduceIte]
      -- Node `n` is unmarked, so not the root, and its key is right; its children get theirs.
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · rw [hm.root] at hn0; exact absurd hn0 (by simp)
        · exact h
      have hkn := hkeys n hn1 (by omega) hn0 (Or.inl (by omega))
      rw [hkn]
      refine ⟨by simp only [Array.size_set!]; exact hsz', fun c hc1 hc hcm hq => ?_⟩
      by_cases hcr : c = 2 * n + 2
      · subst hcr
        rw [Array.getElem!_set!_self _ _ _ (by simp only [Array.size_set!]; omega),
          p.nodeVal_right]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hcr)]
        by_cases hcl : c = 2 * n + 1
        · subst hcl
          rw [Array.getElem!_set!_self _ _ _ (by omega), p.nodeVal_left]
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hcl)]
          refine hkeys c hc1 hc hcm ?_
          rcases hq with hq | hq
          · exact Or.inl (by omega)
          · exact Or.inr hq

/-- A revealed node is an internal node's child: below the root, inside the tree. -/
theorem ParamSet.bounds_of_mem_revealed {s : Array Bool} {c : ℕ} (hc : c ∈ p.revealed s) :
    1 ≤ c ∧ c < 2 * p.leaves - 1 := by
  obtain ⟨r, hr, hrc⟩ := List.mem_filterMap.1 hc
  have hr' := List.mem_range'_1.1 hr
  simp only [ParamSet.revealAt] at hrc
  split_ifs at hrc <;> simp only [Option.some.injEq] at hrc <;> omega

/-- **The verifier's keys from the honest opening**: when the opening of the batch vector
commitment succeeds, the verifier's walk and expansion succeed, and its key of every node off the
hidden paths is the GGM tree's node. -/
theorem ParamSet.bavcKeys_bavcOpen (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) {hash0 hash1 : ByteArray → ByteArray} {rootKey iv : ByteArray}
    {decom : ByteArray}
    (h : p.bavcOpen (p.bavcCommitWith hash0 hash1 rootKey iv) hidden = some decom) :
    ∃ keys, p.bavcKeys decom hidden iv = some keys ∧
      ∀ c < 2 * p.leaves - 1, (p.hiddenPaths hidden).1[c]! = false →
        keys[c]! = p.nodeVal rootKey iv c := by
  -- The opening is the hidden leaves' commitments `pre`, the revealed nodes `B`, then zeros;
  -- the walk reads `B` block by block, the padding check passes, and the expansion fills in.
  have hm := p.pathMarks_hiddenPaths hp hval
  obtain ⟨hcheck, hdecom⟩ := p.bavcOpen_eq_some hp hval h
  have hrlen := p.length_revealed_le hp hval hcheck
  have hlb := (treeShape_facts p hp).2
  set S0 := (p.hiddenPaths hidden).1 with hS0
  set vc := p.bavcCommitWith hash0 hash1 rootKey iv with hvc
  set N := p.nodeVal rootKey iv with hN
  set lb := p.lambda / 8 with hlbdef
  set pre := (List.range' 0 p.tau).foldl
    (fun acc i => acc ++ vc.coms[p.leafOffset i + hidden[i]!]!) ByteArray.empty with hpre
  set B := ((p.revealed S0).map fun c => vc.nodes[c]!).foldl (· ++ ·) ByteArray.empty with hB
  have hsizeFold : ∀ (n : ℕ) (l : List ByteArray) (acc : ByteArray), (∀ b ∈ l, b.size = n) →
      (l.foldl (· ++ ·) acc).size = acc.size + n * l.length := by
    intro n l
    induction l with
    | nil => intro acc _; simp
    | cons b l ih =>
      intro acc hl
      rw [List.foldl_cons, ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
        ByteArray.size_append, hl b List.mem_cons_self, List.length_cons]
      ring
  have hnodes : ∀ c ∈ p.revealed S0, vc.nodes[c]! = N c := fun c hc => by
    have hb := p.bounds_of_mem_revealed hc
    exact p.getElem!_ggmNodes hp rootKey iv hb.2
  have hBsize : B.size = (p.revealed S0).length * lb := by
    rw [hB, hsizeFold lb _ _ (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      rw [hnodes c hc]; exact p.size_nodeVal rootKey iv (p.bounds_of_mem_revealed hc).1)]
    simp [Nat.mul_comm]
  have hpreList : pre = ((List.range' 0 p.tau).map fun i =>
      vc.coms[p.leafOffset i + hidden[i]!]!).foldl (· ++ ·) ByteArray.empty := by
    rw [hpre, List.foldl_map]
  have hcomSize : ∀ i < p.tau, vc.coms[p.leafOffset i + hidden[i]!]!.size = p.comBytes :=
    fun i hi => by
      rw [hvc, p.getElem!_coms_bavcCommitWith hash0 hash1 rootKey iv hi (hval i hi)]
      exact p.size_leafCommit_snd _ _ _ _
  have hpreSize : pre.size = p.tau * p.comBytes := by
    rw [hpreList, hsizeFold p.comBytes _ _ (fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
      exact hcomSize i (by have := List.mem_range'_1.1 hi; omega))]
    simp [Nat.mul_comm]
  have hout : (p.revealed S0).foldl (fun a c => a ++ vc.nodes[c]!) pre = pre ++ B := by
    rw [hB, ← foldl_append_eq, List.foldl_map]
  rw [hout] at hdecom
  -- The walk's blocks.
  have hblock : ∀ m < p.leaves - 1, ∀ c, p.revealAt S0 m = some c →
      p.tau * p.comBytes + ((List.range' 0 m).filterMap (p.revealAt S0)).length * lb ≠
        p.tau * p.comBytes + p.tOpen * lb ∧
      decom.extract (p.tau * p.comBytes + ((List.range' 0 m).filterMap (p.revealAt S0)).length * lb)
        (p.tau * p.comBytes + ((List.range' 0 m).filterMap (p.revealAt S0)).length * lb + lb) =
        N c := by
    intro m hm' c hc
    have hsplit := p.revealed_eq_append hm' hc
    set k := ((List.range' 0 m).filterMap (p.revealAt S0)).length with hk
    have hklt : k < (p.revealed S0).length := by rw [hsplit]; simp [hk]
    have hget : (p.revealed S0)[k] = c := by simp only [hsplit, hk]; simp
    refine ⟨fun heq => by
      have : k * lb < p.tOpen * lb := Nat.mul_lt_mul_of_pos_right (by omega) hlb
      omega, ?_⟩
    have hle : p.tau * p.comBytes + k * lb + lb ≤ (pre ++ B).size := by
      have : (k + 1) * lb ≤ (p.revealed S0).length * lb := Nat.mul_le_mul_right _ hklt
      rw [ByteArray.size_append, hBsize, hpreSize]
      rw [Nat.add_mul] at this; omega
    rw [hdecom, extract_append_of_le _ _ hle, Nat.add_assoc,
      ByteArray.extract_append_size_add' hpreSize.symm,
      show k * lb = lb * k by ring, show lb * k + lb = lb * (k + 1) by ring,
      hB, extract_foldl_append_block _ (fun b hb => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        rw [hnodes c hc]; exact p.size_nodeVal rootKey iv (p.bounds_of_mem_revealed hc).1) k
        (by simpa using hklt)]
    rw [List.getElem_map]
    simp only [hget]
    exact hnodes c (hget ▸ List.getElem_mem hklt)
  -- The walk from the hidden leaves' marks.
  have hrep : ∀ c : ℕ, (Array.replicate (2 * p.leaves - 1) false)[c]! = false := fun c => by
    by_cases hc : c < 2 * p.leaves - 1
    · rw [getElem!_pos _ _ (by simpa using hc)]; simp
    · rw [getElem!_neg _ _ (by simpa using hc)]; rfl
  have hs1size := (getElem!_foldl_set!_true (fun i => p.posInTree i hidden[i]!) (List.range p.tau)
    (Array.replicate (2 * p.leaves - 1) false) 0).2
  rw [Array.size_replicate] at hs1size
  have hs1 : ∀ c, p.leaves - 1 ≤ c →
      ((List.range p.tau).foldl (fun s i => s.set! (p.posInTree i hidden[i]!) true)
        (Array.replicate (2 * p.leaves - 1) false))[c]! = S0[c]! := by
    intro c hc
    rw [Bool.eq_iff_iff, (getElem!_foldl_set!_true _ _ _ c).1, hm.leaf c hc, hrep c,
      Array.size_replicate]
    constructor
    · rintro (h | ⟨-, i, hi, rfl⟩)
      · exact absurd h (by simp)
      · exact ⟨i, List.mem_range.1 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact Or.inr ⟨p.posInTree_lt hi (hval i hi), i, List.mem_range.2 hi, rfl⟩
  obtain ⟨s, k, hfold, hsz, hs, hk, hkv⟩ := p.foldl_keysStep hm N decom (p.tau * p.comBytes)
    (p.tau * p.comBytes + p.tOpen * lb) _ hs1size hs1 (Array.replicate (2 * p.leaves - 1)
      ByteArray.empty) (by simp) hblock (p.leaves - 1) le_rfl
  -- The padding is zero.
  have hpad : (decom.extract (p.tau * p.comBytes + (p.revealed S0).length * lb)
      (p.tau * p.comBytes + p.tOpen * lb)).data.any (· != 0) = false := by
    have hPB : (pre ++ B).size = p.tau * p.comBytes + (p.revealed S0).length * lb := by
      rw [ByteArray.size_append, hBsize, hpreSize]
    have hle : (p.revealed S0).length * lb ≤ p.tOpen * lb := Nat.mul_le_mul_right _ hrlen
    rw [hdecom, hPB, ByteArray.extract_append_eq_right hPB.symm (by
      rw [hPB]
      change _ = _ + (Array.replicate _ 0).size
      rw [Array.size_replicate]
      omega)]
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨i, hn, -, -, hi⟩ := Array.any_iff_exists.1 hany
    rw [Array.getElem_replicate] at hi
    exact absurd hi (by decide)
  -- The expansion.
  have hsall : ∀ c : ℕ, s[c]! = S0[c]! := fun c => hs c (by omega)
  have hfill := p.foldl_expandStep hm rootKey iv hsall hk
    (fun c hc1 hc hcm hq => hkv c (p.mem_revealed hm hc1 hc hcm hq)) (p.leaves - 1) le_rfl
  have hL2 := (tau_pos_two_le_leaves p hp).2
  refine ⟨_, ?_, fun c hc hcm => hfill.2 c ?_ hc hcm
    (Or.inl (show (c - 1) / 2 < p.leaves - 1 by omega))⟩
  · unfold ParamSet.bavcKeys
    dsimp only
    rw [hfold]
    simp only [Option.bind_some]
    rw [show p.revealed S0 = (List.range' 0 (p.leaves - 1)).filterMap (p.revealAt S0) from rfl]
      at hpad
    simp only [← hlbdef, hpad, Bool.false_eq_true, ↓reduceIte]
  · rcases Nat.eq_zero_or_pos c with rfl | h
    · rw [hm.root] at hcm; exact absurd hcm (by simp)
    · exact h

/-! ## The reconstruction -/

/-- The honest opening starts with the hidden leaves' commitments, `comBytes` bytes each. -/
theorem ParamSet.extract_bavcOpen_com (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) {hash0 hash1 : ByteArray → ByteArray} {rootKey iv : ByteArray}
    {decom : ByteArray}
    (h : p.bavcOpen (p.bavcCommitWith hash0 hash1 rootKey iv) hidden = some decom)
    {i : ℕ} (hi : i < p.tau) :
    decom.extract (i * p.comBytes) ((i + 1) * p.comBytes) =
      (p.bavcCommitWith hash0 hash1 rootKey iv).coms[p.leafOffset i + hidden[i]!]! := by
  -- The block lies in the commitments' part, a concatenation of `comBytes`-byte blocks.
  obtain ⟨-, hdecom⟩ := p.bavcOpen_eq_some hp hval h
  set vc := p.bavcCommitWith hash0 hash1 rootKey iv with hvc
  set l := (List.range' 0 p.tau).map fun i => vc.coms[p.leafOffset i + hidden[i]!]! with hl
  have hlsize : ∀ b ∈ l, b.size = p.comBytes := fun b hb => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    have ht' := List.mem_range'_1.1 ht
    rw [hvc, p.getElem!_coms_bavcCommitWith hash0 hash1 rootKey iv (by omega) (hval t (by omega))]
    exact p.size_leafCommit_snd _ _ _ _
  have hpre : (List.range' 0 p.tau).foldl
      (fun acc i => acc ++ vc.coms[p.leafOffset i + hidden[i]!]!) ByteArray.empty =
      l.foldl (· ++ ·) ByteArray.empty := by rw [hl, List.foldl_map]
  have hpreSize : (l.foldl (· ++ ·) ByteArray.empty).size = p.tau * p.comBytes := by
    have hsz : ∀ (m : List ByteArray) (acc : ByteArray), (∀ b ∈ m, b.size = p.comBytes) →
        (m.foldl (· ++ ·) acc).size = acc.size + p.comBytes * m.length := by
      intro m
      induction m with
      | nil => intro acc _; simp
      | cons b m ih =>
        intro acc hm
        rw [List.foldl_cons, ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)),
          ByteArray.size_append, hm b List.mem_cons_self, List.length_cons]
        ring
    rw [hsz l _ hlsize, hl]
    simp [Nat.mul_comm]
  rw [hpre] at hdecom
  have hout : ∀ (P : ByteArray), (p.revealed (p.hiddenPaths hidden).1).foldl
      (fun a c => a ++ vc.nodes[c]!) P = P ++ ((p.revealed (p.hiddenPaths hidden).1).map
        fun c => vc.nodes[c]!).foldl (· ++ ·) ByteArray.empty := fun P => by
    rw [← foldl_append_eq, List.foldl_map]
  rw [hdecom, hout, ByteArray.append_assoc, extract_append_of_le _ _ (by rw [hpreSize]; nlinarith),
    show i * p.comBytes = p.comBytes * i by ring,
    show (i + 1) * p.comBytes = p.comBytes * (i + 1) by ring, extract_foldl_append_block l hlsize i (by simpa [hl] using hi)]
  simp [hl, List.getElem_range']

/-- **The honest opening's size**: `τ · comBytes + T_open · λ/8` bytes. -/
theorem ParamSet.size_bavcOpen (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) {hash0 hash1 : ByteArray → ByteArray} {rootKey iv : ByteArray}
    {decom : ByteArray}
    (h : p.bavcOpen (p.bavcCommitWith hash0 hash1 rootKey iv) hidden = some decom) :
    decom.size = p.tau * p.comBytes + p.tOpen * (p.lambda / 8) := by
  -- The commitments and the revealed nodes fill at most that, and the padding fills the rest.
  obtain ⟨hcheck, hdecom⟩ := p.bavcOpen_eq_some hp hval h
  have hrlen := p.length_revealed_le hp hval hcheck
  set vc := p.bavcCommitWith hash0 hash1 rootKey iv with hvc
  have hsz : ∀ (n : ℕ) (m : List ByteArray) (acc : ByteArray), (∀ b ∈ m, b.size = n) →
      (m.foldl (· ++ ·) acc).size = acc.size + n * m.length := by
    intro n m
    induction m with
    | nil => intro acc _; simp
    | cons b m ih =>
      intro acc hm
      rw [List.foldl_cons, ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)),
        ByteArray.size_append, hm b List.mem_cons_self, List.length_cons]
      ring
  have hpre : ((List.range' 0 p.tau).foldl
      (fun acc i => acc ++ vc.coms[p.leafOffset i + hidden[i]!]!) ByteArray.empty).size =
      p.tau * p.comBytes := by
    rw [← List.foldl_map, hsz p.comBytes _ _ (fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
      have hi' := List.mem_range'_1.1 hi
      rw [hvc, p.getElem!_coms_bavcCommitWith hash0 hash1 rootKey iv (by omega) (hval i (by omega))]
      exact p.size_leafCommit_snd _ _ _ _)]
    simp [Nat.mul_comm]
  have hout : ∀ P : ByteArray, ((p.revealed (p.hiddenPaths hidden).1).foldl
      (fun a c => a ++ vc.nodes[c]!) P).size =
      P.size + (p.lambda / 8) * (p.revealed (p.hiddenPaths hidden).1).length := fun P => by
    rw [← List.foldl_map, hsz _ _ _ (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have hb := p.bounds_of_mem_revealed hc
      change (p.ggmNodes rootKey iv)[c]!.size = _
      rw [p.getElem!_ggmNodes hp rootKey iv hb.2]
      exact p.size_nodeVal rootKey iv hb.1)]
    simp
  rw [hdecom, ByteArray.size_append, hout, hpre]
  change _ + (Array.replicate _ 0).size = _
  rw [Array.size_replicate]
  have : (p.lambda / 8) * (p.revealed (p.hiddenPaths hidden).1).length ≤
      p.tOpen * (p.lambda / 8) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hrlen
  omega

/-- Off the hidden leaves, the verifier's key of a leaf is the GGM tree's node. -/
theorem ParamSet.key_leaf_of_ne {hidden : Array ℕ} (hval : p.ValidHidden hidden)
    {S0 : Array Bool} (hm : p.PathMarks hidden S0) {keys : Array ByteArray} {N : ℕ → ByteArray}
    (hkeys : ∀ c < 2 * p.leaves - 1, S0[c]! = false → keys[c]! = N c) {i j : ℕ} (hi : i < p.tau)
    (hj : j < p.width i) (hne : j ≠ hidden[i]!) : keys[p.posInTree i j]! = N (p.posInTree i j) := by
  -- The leaf is unmarked: the marked leaves are the hidden ones, and leaves are distinct.
  refine hkeys _ (p.posInTree_lt hi hj) ?_
  rw [Bool.eq_false_iff]
  intro hmark
  obtain ⟨i', hi', heq⟩ := (hm.leaf _ (p.posInTree_ge _ _)).1 (by simpa using hmark)
  obtain ⟨rfl, hji⟩ := p.posInTree_inj hi hj hi' (hval i' hi') heq
  exact hne hji

/-- **The honest opening reconstructs the commitment**: when the opening of the batch vector
commitment succeeds, the verifier's reconstruction succeeds, recomputes the commitment `h`, and
gives the prover's seeds off the hidden leaves. -/
theorem ParamSet.bavcReconstructWith_bavcOpen (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hval : p.ValidHidden hidden) {hash0 hash1 : ByteArray → ByteArray} {rootKey iv : ByteArray}
    {decom : ByteArray}
    (h : p.bavcOpen (p.bavcCommitWith hash0 hash1 rootKey iv) hidden = some decom) :
    ∃ seeds, p.bavcReconstructWith hash0 hash1 decom hidden iv =
        some ((p.bavcCommitWith hash0 hash1 rootKey iv).h, seeds) ∧
      ∀ i < p.tau, ∀ x < p.width i, x ≠ hidden[i]! →
        seeds[p.leafOffset i + x]! =
          (p.bavcCommitWith hash0 hash1 rootKey iv).seeds[p.leafOffset i + x]! := by
  -- Off the hidden leaves the keys are the tree's nodes, so the leaves' commitments and seeds
  -- are the prover's; the hidden leaves' commitments are read from the opening.
  obtain ⟨keys, hkeys, hval'⟩ := p.bavcKeys_bavcOpen hp hval h
  have hm := p.pathMarks_hiddenPaths hp hval
  have hleaf : ∀ i < p.tau, ∀ j < p.width i, j ≠ hidden[i]! →
      keys[p.posInTree i j]! = (p.ggmNodes rootKey iv)[p.posInTree i j]! :=
    fun i hi j hj hne => by
      rw [p.key_leaf_of_ne hval hm hval' hi hj hne,
        p.getElem!_ggmNodes hp rootKey iv (p.posInTree_lt hi hj)]
  rw [p.bavcReconstructWith_eq, hkeys, Option.map_some]
  refine ⟨_, congrArg some (Prod.ext ?_ rfl), fun i hi x hx hne => ?_⟩
  · simp only [ParamSet.bavcCommitWith, List.map_map]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [Function.comp_apply, ParamSet.treeComs, concatComs, ParamSet.commitLeaves,
      List.map_map]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [Function.comp_apply]
    by_cases hji : j = hidden[i]!
    · subst hji
      simp only [↓reduceIte]
      rw [p.extract_bavcOpen_com hp hval h hi,
        p.getElem!_coms_bavcCommitWith hash0 hash1 rootKey iv hi hj]
    · simp only [hji, ↓reduceIte]
      rw [hleaf i hi j hj hji]
  · rw [p.getElem!_treeSeeds hidden keys iv _ hi hx]
    simp only [hne, ↓reduceIte]
    rw [hleaf i hi x hx hne,
      p.getElem!_seeds_bavcCommitWith hash0 hash1 rootKey iv hi hx]

end FAEST
