/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Sign
public import Assay.BinaryField.Algebra
public import Assay.BinaryField.Words

/-!
# The opening reads only nodes off the hidden paths

The opening of the batch vector commitment (`ParamSet.bavcOpen`) reveals, for each internal node
with exactly one child above a hidden leaf, the other child. Each node it reveals is off the paths
from the hidden leaves to the root that `ParamSet.hiddenPaths` marks: those marks are closed
downwards (a marked internal node has a marked child), so a node the opening sees as unmarked is
unmarked there too. Hence the opening does not depend on the nodes of the hidden paths.

## Main statements

* `FAEST.ParamSet.childClosed_hiddenPaths` — the marks of the hidden paths are closed downwards.
* `FAEST.ParamSet.bavcOpen_congr_nodes` — commitments with the same leaf commitments and the same
  nodes off the hidden paths have the same opening.
-/

@[expose] public section

namespace FAEST

variable (p : ParamSet)

/-- Marks closed downwards: every marked internal node has a marked child. -/
def ParamSet.ChildClosed (s : Array Bool) : Prop :=
  ∀ i, i < p.leaves - 1 → s[i]! = true → s[2 * i + 1]! = true ∨ s[2 * i + 2]! = true

/-- One step of the opening's walk over the internal nodes, from the last: node
`i = L - 2 - r`, revealing its unmarked child if exactly one child is marked, then marking `i`
if either child is. -/
def ParamSet.openStep (nodes : Array ByteArray) (st : ByteArray × Array Bool) (r : ℕ) :
    ByteArray × Array Bool :=
  let i := p.leaves - 2 - r
  let l := st.2[2 * i + 1]!
  let rt := st.2[2 * i + 2]!
  if (l != rt) = true then (st.1 ++ nodes[2 * i + 1 + if l = true then 1 else 0]!, st.2.set! i (l || rt))
  else (st.1, st.2.set! i (l || rt))

/-- The opening is the leaf commitments, then the walk `openStep`, then padding. -/
theorem ParamSet.bavcOpen_eq_foldl (vc : Bavc) (hidden : Array Nat) :
    p.bavcOpen vc hidden =
      if (decide ((p.hiddenPaths hidden).2 + 1 < 2 * p.tau) ||
          decide ((p.hiddenPaths hidden).2 + 1 > p.tOpen + 2 * p.tau)) = true then none
      else
        let st := (List.range' 0 (p.leaves - 1)).foldl (p.openStep vc.nodes)
          ((List.range' 0 p.tau).foldl (fun acc i => acc ++ vc.coms[p.leafOffset i + hidden[i]!]!)
            ByteArray.empty, (p.hiddenPaths hidden).1)
        some (st.1 ++ ByteArray.mk
          (Array.replicate (p.tau * p.comBytes + p.tOpen * (p.lambda / 8) - st.1.size) 0)) := by
  unfold ParamSet.bavcOpen
  simp only [Id.run, Assay.ite_pure_yield, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, bind_pure_comp, map_pure,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  split <;> rfl

section congr

variable {p} {s0 : Array Bool}

/-- The walk's marks cover the hidden paths' marks: a node it sees unmarked is unmarked there. -/
def CoversMarks (s0 s : Array Bool) : Prop := ∀ c : ℕ, s[c]! = false → s0[c]! = false

/-- A step of the walk keeps the marks covering marks closed downwards. -/
theorem ParamSet.coversMarks_openStep (hs0 : p.ChildClosed s0) (nodes : Array ByteArray)
    {st : ByteArray × Array Bool} (hst : CoversMarks s0 st.2) {r : ℕ} (hr : r < p.leaves - 1) :
    CoversMarks s0 (p.openStep nodes st r).2 := by
  -- Strategy: only node `i` changes; if it ends unmarked both children were unmarked, so it
  -- is unmarked in `s0` by closure.
  have hsnd : (p.openStep nodes st r).2 =
      st.2.set! (p.leaves - 2 - r) (st.2[2 * (p.leaves - 2 - r) + 1]! ||
        st.2[2 * (p.leaves - 2 - r) + 2]!) := by
    unfold ParamSet.openStep
    simp only
    split <;> rfl
  intro c hc
  rw [hsnd] at hc
  by_cases hci : c = p.leaves - 2 - r
  · subst hci
    by_cases hb : p.leaves - 2 - r < st.2.size
    · rw [Array.getElem!_set!_self _ _ _ hb, Bool.or_eq_false_iff] at hc
      have h1 := hst _ hc.1
      have h2 := hst _ hc.2
      cases h : s0[p.leaves - 2 - r]!
      · rfl
      · rcases hs0 _ (by omega) h with h' | h' <;> simp_all
    · simp only [Array.set!, Array.setIfInBounds, hb, dite_false] at hc
      exact hst _ hc
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hci)] at hc
    exact hst _ hc

/-- A step of the walk reads only nodes the walk sees unmarked. -/
theorem ParamSet.openStep_congr {nodes nodes' : Array ByteArray}
    (hn : ∀ c : ℕ, s0[c]! = false → nodes[c]! = nodes'[c]!) {st : ByteArray × Array Bool}
    (hst : CoversMarks s0 st.2) (r : ℕ) : p.openStep nodes st r = p.openStep nodes' st r := by
  unfold ParamSet.openStep
  simp only
  split
  · rename_i h
    congr 2
    apply hn
    apply hst
    cases hl : st.2[2 * (p.leaves - 2 - r) + 1]! <;>
      cases hr : st.2[2 * (p.leaves - 2 - r) + 2]! <;> simp_all
  · rfl

/-- The walk reads only nodes off the hidden paths. -/
theorem ParamSet.foldl_openStep_congr (hs0 : p.ChildClosed s0) {nodes nodes' : Array ByteArray}
    (hn : ∀ c : ℕ, s0[c]! = false → nodes[c]! = nodes'[c]!) :
    ∀ (l : List ℕ), (∀ r ∈ l, r < p.leaves - 1) → ∀ st : ByteArray × Array Bool,
      CoversMarks s0 st.2 → l.foldl (p.openStep nodes) st = l.foldl (p.openStep nodes') st
  | [], _, _, _ => rfl
  | r :: l, hl, st, hst => by
    have hr := hl r List.mem_cons_self
    have hnext := p.coversMarks_openStep hs0 nodes' hst hr
    rw [List.foldl_cons, List.foldl_cons, p.openStep_congr hn hst r]
    exact ParamSet.foldl_openStep_congr hs0 hn l (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))
      _ hnext

/-- **The opening does not depend on the hidden paths' nodes**, when the hidden paths' marks are
closed downwards: commitments with the same leaf commitments and the same nodes off the marks
have the same opening. -/
theorem ParamSet.bavcOpen_congr_of_childClosed {vc vc' : Bavc} {hidden : Array Nat}
    (hs0 : p.ChildClosed (p.hiddenPaths hidden).1) (hcoms : vc.coms = vc'.coms)
    (hn : ∀ c : ℕ, (p.hiddenPaths hidden).1[c]! = false → vc.nodes[c]! = vc'.nodes[c]!) :
    p.bavcOpen vc hidden = p.bavcOpen vc' hidden := by
  rw [p.bavcOpen_eq_foldl, p.bavcOpen_eq_foldl, hcoms,
    p.foldl_openStep_congr hs0 hn _ (fun r hr => by simp at hr; omega) _ (fun _ h => h)]

end congr

/-! ## The hidden paths' marks -/

/-- One step of the climb from a hidden leaf: mark the parent and move to it, if it is unmarked. -/
def climbStep (b : Array Bool × ℕ × ℕ) (_ : ℕ) : Array Bool × ℕ × ℕ :=
  if (decide (b.2.2 > 0) && !b.1[(b.2.2 - 1) / 2]!) = true then
    (b.1.set! ((b.2.2 - 1) / 2) true, b.2.1 + 1, (b.2.2 - 1) / 2)
  else (b.1, b.2.1, b.2.2)

/-- The marks from one hidden leaf: mark its position, then climb. -/
def ParamSet.markStep (hidden : Array Nat) (b : Array Bool × ℕ) (i : ℕ) : Array Bool × ℕ :=
  let r := (List.range' 0 (2 * p.k + 2)).foldl climbStep
    (b.1.set! (p.posInTree i hidden[i]!) true, b.2 + 1, p.posInTree i hidden[i]!)
  (r.1, r.2.1)

/-- The hidden paths are the marks of `markStep` over the small trees. -/
theorem ParamSet.hiddenPaths_eq_foldl (hidden : Array Nat) :
    p.hiddenPaths hidden = (List.range' 0 p.tau).foldl (p.markStep hidden)
      (Array.replicate (2 * p.leaves - 1) false, 0) := by
  unfold ParamSet.hiddenPaths
  simp only [Id.run, Assay.ite_pure_yield, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, bind_pure_comp, map_pure,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- A leaf position is past the internal nodes. -/
theorem ParamSet.posInTree_ge (i j : ℕ) : p.leaves - 1 ≤ p.posInTree i j := by
  unfold ParamSet.posInTree
  simp only
  split <;> omega

/-- Marking a leaf position keeps marks closed downwards. -/
theorem ParamSet.childClosed_set!_of_ge {s : Array Bool} (hs : p.ChildClosed s) {j : ℕ}
    (hj : p.leaves - 1 ≤ j) : p.ChildClosed (s.set! j true) := by
  intro i hi h
  rw [Array.getElem!_set!_ne _ _ _ _ (by omega)] at h
  rcases hs i hi h with h' | h'
  · exact Or.inl (Assay.getElem!_set!_of_eq j h')
  · exact Or.inr (Assay.getElem!_set!_of_eq j h')

/-- Marking a node with a marked child keeps marks closed downwards. -/
theorem ParamSet.childClosed_set!_of_child {s : Array Bool} (hs : p.ChildClosed s) {q : ℕ}
    (hq : s[2 * q + 1]! = true ∨ s[2 * q + 2]! = true) : p.ChildClosed (s.set! q true) := by
  intro i hi h
  by_cases hiq : i = q
  · subst hiq
    rcases hq with h' | h'
    · exact Or.inl (Assay.getElem!_set!_of_eq i h')
    · exact Or.inr (Assay.getElem!_set!_of_eq i h')
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hiq)] at h
    rcases hs i hi h with h' | h'
    · exact Or.inl (Assay.getElem!_set!_of_eq q h')
    · exact Or.inr (Assay.getElem!_set!_of_eq q h')

/-- The climb's invariant: marks closed downwards, of the tree's size, with the current node
marked and in the tree. -/
def ParamSet.ClimbInv (b : Array Bool × ℕ × ℕ) : Prop :=
  p.ChildClosed b.1 ∧ b.1.size = 2 * p.leaves - 1 ∧ b.2.2 < 2 * p.leaves - 1 ∧ b.1[b.2.2]! = true

/-- A step of the climb keeps its invariant. -/
theorem ParamSet.climbInv_climbStep {b : Array Bool × ℕ × ℕ} (hb : p.ClimbInv b) (r : ℕ) :
    p.ClimbInv (climbStep b r) := by
  obtain ⟨hcl, hsz, hlt, hm⟩ := hb
  unfold climbStep
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hq : (b.2.2 - 1) / 2 < b.2.2 := by omega
    refine ⟨p.childClosed_set!_of_child hcl ?_, by rw [Array.size_set!]; exact hsz,
      show (b.2.2 - 1) / 2 < 2 * p.leaves - 1 by omega, ?_⟩
    · rcases Nat.even_or_odd b.2.2 with ⟨m, hm'⟩ | ⟨m, hm'⟩
      · right
        have : 2 * ((b.2.2 - 1) / 2) + 2 = b.2.2 := by omega
        rw [this]; exact hm
      · left
        have : 2 * ((b.2.2 - 1) / 2) + 1 = b.2.2 := by omega
        rw [this]; exact hm
    · exact Array.getElem!_set!_self _ _ _ (by omega)
  · exact ⟨hcl, hsz, hlt, hm⟩

/-- The climbs keep the marks closed downwards, from positions in the tree. -/
theorem ParamSet.childClosed_foldl_markStep {hidden : Array Nat}
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1) :
    ∀ (l : List ℕ), (∀ i ∈ l, i < p.tau) → ∀ b : Array Bool × ℕ, p.ChildClosed b.1 →
      b.1.size = 2 * p.leaves - 1 →
      p.ChildClosed (l.foldl (p.markStep hidden) b).1 ∧
        (l.foldl (p.markStep hidden) b).1.size = 2 * p.leaves - 1
  | [], _, _, hcl, hsz => ⟨hcl, hsz⟩
  | i :: l, hl, b, hcl, hsz => by
    have hi := hl i List.mem_cons_self
    have hstart : p.ClimbInv (b.1.set! (p.posInTree i hidden[i]!) true, b.2 + 1,
        p.posInTree i hidden[i]!) :=
      ⟨p.childClosed_set!_of_ge hcl (p.posInTree_ge _ _), by rw [Array.size_set!]; exact hsz,
        hvalid i hi, Array.getElem!_set!_self _ _ _ (by rw [hsz]; exact hvalid i hi)⟩
    have hend : ∀ (m : List ℕ) (c : Array Bool × ℕ × ℕ), p.ClimbInv c →
        p.ClimbInv (m.foldl climbStep c) := by
      intro m
      induction m with
      | nil => exact fun c hc => hc
      | cons r m ih => exact fun c hc => ih _ (p.climbInv_climbStep hc r)
    have h := hend (List.range' 0 (2 * p.k + 2)) _ hstart
    rw [List.foldl_cons]
    exact ParamSet.childClosed_foldl_markStep hvalid l
      (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ h.1 h.2.1

/-- **The hidden paths' marks are closed downwards**, for hidden leaves in the tree. -/
theorem ParamSet.childClosed_hiddenPaths {hidden : Array Nat}
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1) :
    p.ChildClosed (p.hiddenPaths hidden).1 := by
  rw [p.hiddenPaths_eq_foldl]
  refine (p.childClosed_foldl_markStep hvalid _ (fun i hi => by simp at hi; omega) _ ?_
    (Array.size_replicate)).1
  intro i _ h
  exfalso
  have : (Array.replicate (2 * p.leaves - 1) false)[i]! = false := by
    by_cases hi : i < 2 * p.leaves - 1
    · rw [getElem!_pos _ _ (by simpa using hi)]; simp
    · rw [getElem!_neg _ _ (by simpa using hi)]; rfl
  simp_all

/-- **The opening does not depend on the hidden paths' nodes**: for hidden leaves in the tree,
commitments with the same leaf commitments and the same nodes off the hidden paths have the
same opening. -/
theorem ParamSet.bavcOpen_congr_nodes {vc vc' : Bavc} {hidden : Array Nat}
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1)
    (hcoms : vc.coms = vc'.coms)
    (hn : ∀ c : ℕ, (p.hiddenPaths hidden).1[c]! = false → vc.nodes[c]! = vc'.nodes[c]!) :
    p.bavcOpen vc hidden = p.bavcOpen vc' hidden :=
  p.bavcOpen_congr_of_childClosed (p.childClosed_hiddenPaths hvalid) hcoms hn

end FAEST
