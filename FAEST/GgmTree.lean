/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.GgmOpening

/-!
# The GGM tree node by node

The GGM tree's nodes in heap order (`ParamSet.ggmNodes`) are the values of a recursion on the node
index (`ParamSet.nodeVal`): the root key at `0`, and at a child the half of its parent's PRG output
on its side. The recursion lets the tree be rebuilt, and its hidden paths replaced, one path at a
time.

## Main statements

* `FAEST.ParamSet.ggmNodes_eq_map` — the tree is `nodeVal` at each index.
-/

@[expose] public section

namespace FAEST

variable (p : ParamSet)

/-- **A node of the GGM tree**: the root key at `0`; at the child `α + 1` of `α / 2`, the left
half of the parent's PRG output if `α` is even, the right half if odd. -/
def ParamSet.nodeVal (rootKey iv : ByteArray) : ℕ → ByteArray
  | 0 => rootKey
  | α + 1 =>
    let out := p.prg (ParamSet.nodeVal rootKey iv (α / 2)) iv (α / 2) (2 * (p.lambda / 8))
    if α % 2 = 0 then out.extract 0 (p.lambda / 8) else out.extract (p.lambda / 8) (2 * (p.lambda / 8))
termination_by α => α
decreasing_by omega

/-- One step of the tree's loop: expand node `α` and push its two children. -/
def ParamSet.ggmStep (iv : ByteArray) (nodes : Array ByteArray) (α : ℕ) : Array ByteArray :=
  let out := p.prg nodes[α]! iv α (2 * (p.lambda / 8))
  (nodes.push (out.extract 0 (p.lambda / 8))).push (out.extract (p.lambda / 8) (2 * (p.lambda / 8)))

/-- The tree's loop as a fold of `ggmStep`. -/
theorem ParamSet.ggmNodes_eq_foldl (rootKey iv : ByteArray) :
    p.ggmNodes rootKey iv = (List.range' 0 (p.leaves - 1)).foldl (p.ggmStep iv) #[rootKey] := by
  unfold ParamSet.ggmNodes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- After `a` steps, the loop holds the first `2a + 1` nodes. -/
theorem ParamSet.foldl_ggmStep (rootKey iv : ByteArray) :
    ∀ a, (List.range' 0 a).foldl (p.ggmStep iv) #[rootKey] =
      ((List.range (2 * a + 1)).map (p.nodeVal rootKey iv)).toArray
  | 0 => by simp [ParamSet.nodeVal]
  | a + 1 => by
    rw [List.range'_concat, List.foldl_append, ParamSet.foldl_ggmStep rootKey iv a]
    simp only [List.foldl_cons, List.foldl_nil, ParamSet.ggmStep, Nat.zero_add, Nat.one_mul]
    have hget : ((List.range (2 * a + 1)).map (p.nodeVal rootKey iv)).toArray[a]! =
        p.nodeVal rootKey iv a := by
      rw [getElem!_pos _ _ (by simp; omega)]
      simp
    rw [hget]
    have hl : p.nodeVal rootKey iv (2 * a + 1) =
        (p.prg (p.nodeVal rootKey iv a) iv a (2 * (p.lambda / 8))).extract 0 (p.lambda / 8) := by
      rw [ParamSet.nodeVal]
      have h1 : 2 * a / 2 = a := by omega
      simp [h1]
    have hr : p.nodeVal rootKey iv (2 * a + 2) =
        (p.prg (p.nodeVal rootKey iv a) iv a (2 * (p.lambda / 8))).extract (p.lambda / 8)
          (2 * (p.lambda / 8)) := by
      rw [show 2 * a + 2 = (2 * a + 1) + 1 from rfl, ParamSet.nodeVal]
      have h1 : (2 * a + 1) / 2 = a := by omega
      have h2 : (2 * a + 1) % 2 = 1 := by omega
      simp [h1, h2]
    apply Array.ext'
    simp only [Array.toList_push]
    rw [show 2 * (a + 1) + 1 = (2 * a + 1 + 1) + 1 by ring, List.range_succ (n := 2 * a + 1 + 1),
      List.range_succ (n := 2 * a + 1), List.map_append, List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [hl, show 2 * a + 1 + 1 = 2 * a + 2 by ring, hr]

/-- **The tree is `nodeVal` at each index.** -/
theorem ParamSet.ggmNodes_eq_map (rootKey iv : ByteArray) :
    p.ggmNodes rootKey iv =
      ((List.range (2 * (p.leaves - 1) + 1)).map (p.nodeVal rootKey iv)).toArray := by
  rw [p.ggmNodes_eq_foldl, p.foldl_ggmStep]

/-! ## The hidden paths are closed upwards -/

/-- **Marks closed upwards**: the parent of every marked node but the root is marked. -/
def ParentClosed (s : Array Bool) : Prop :=
  ∀ β : ℕ, s[β]! = true → 0 < β → s[(β - 1) / 2]! = true

/-- **The upward climb's invariant**, with `r` steps left: marks of the tree's size, closed
upwards except at the current node, which is marked and in the tree; and the climb ends in time:
the current node is the root, its parent is marked, or it is below `2^r - 1`. -/
def ParamSet.ClimbUp (r : ℕ) (b : Array Bool × ℕ × ℕ) : Prop :=
  b.1.size = 2 * p.leaves - 1 ∧ b.2.2 < 2 * p.leaves - 1 ∧ b.1[b.2.2]! = true ∧
    (∀ β : ℕ, b.1[β]! = true → 0 < β → β ≠ b.2.2 → b.1[(β - 1) / 2]! = true) ∧
    (b.2.2 = 0 ∨ b.1[(b.2.2 - 1) / 2]! = true ∨ b.2.2 + 1 < 2 ^ r)

/-- A step of the climb keeps its invariant, with one step less. -/
theorem ParamSet.climbUp_climbStep {r : ℕ} {b : Array Bool × ℕ × ℕ} (hb : p.ClimbUp (r + 1) b)
    (x : ℕ) : p.ClimbUp r (climbStep b x) := by
  obtain ⟨hsz, hlt, hm, hcl, hend⟩ := hb
  unfold climbStep
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have hπ : (b.2.2 - 1) / 2 < b.2.2 := by omega
    refine ⟨by rw [Array.size_set!]; exact hsz, show (b.2.2 - 1) / 2 < 2 * p.leaves - 1 by omega,
      Array.getElem!_set!_self _ _ _ (by omega), ?_, ?_⟩
    · intro β hβ hpos hne
      by_cases hβα : β = b.2.2
      · subst hβα
        exact Array.getElem!_set!_self _ _ _ (by omega)
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hne)] at hβ
        exact Assay.getElem!_set!_of_eq _ (hcl β hβ hpos hβα)
    · right; right
      rcases hend with h0 | hp | hpow
      · omega
      · rw [h.2] at hp; exact absurd hp (by simp)
      · have : (b.2.2 - 1) / 2 + 1 = (b.2.2 + 1) / 2 := by omega
        rw [this, Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]
        exact hpow
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and] at h
    refine ⟨hsz, hlt, hm, hcl, ?_⟩
    by_cases h0 : b.2.2 = 0
    · exact Or.inl h0
    · right; left
      have := h (by omega)
      simpa using this

/-- After the climb's steps run out, the marks are closed upwards. -/
theorem ParamSet.climbUp_foldl :
    ∀ (l : List ℕ) (b : Array Bool × ℕ × ℕ), p.ClimbUp l.length b →
      p.ClimbUp 0 (l.foldl climbStep b)
  | [], _, hb => hb
  | x :: l, _, hb => ParamSet.climbUp_foldl l _ (p.climbUp_climbStep hb x)

/-- With no steps left, the climb's invariant closes the marks upwards. -/
theorem ParamSet.parentClosed_of_climbUp_zero {b : Array Bool × ℕ × ℕ} (hb : p.ClimbUp 0 b) :
    ParentClosed b.1 := by
  obtain ⟨_, _, _, hcl, hend⟩ := hb
  intro β hβ hpos
  by_cases hβα : β = b.2.2
  · subst hβα
    rcases hend with h0 | hp | hpow
    · omega
    · exact hp
    · simp at hpow
  · exact hcl β hβ hpos hβα

/-- The climbs from leaves in the tree keep the marks closed upwards and of the tree's size,
when the climb's `2k + 2` steps reach the root from every node. -/
theorem ParamSet.parentClosed_foldl_markStep {hidden : Array Nat}
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1)
    (hfuel : 2 * p.leaves - 1 < 2 ^ (2 * p.k + 2)) :
    ∀ (l : List ℕ), (∀ i ∈ l, i < p.tau) → ∀ b : Array Bool × ℕ, ParentClosed b.1 →
      b.1.size = 2 * p.leaves - 1 →
      ParentClosed (l.foldl (p.markStep hidden) b).1 ∧
        (l.foldl (p.markStep hidden) b).1.size = 2 * p.leaves - 1
  | [], _, _, hcl, hsz => ⟨hcl, hsz⟩
  | i :: l, hl, b, hcl, hsz => by
    have hi := hl i List.mem_cons_self
    have hlt := hvalid i hi
    have hstart : p.ClimbUp (List.range' 0 (2 * p.k + 2)).length
        (b.1.set! (p.posInTree i hidden[i]!) true, b.2 + 1, p.posInTree i hidden[i]!) := by
      refine ⟨by rw [Array.size_set!]; exact hsz, hlt,
        Array.getElem!_set!_self _ _ _ (by rw [hsz]; exact hlt), ?_, ?_⟩
      · intro β hβ hpos hne
        rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hne)] at hβ
        exact Assay.getElem!_set!_of_eq _ (hcl β hβ hpos)
      · right; right
        show p.posInTree i hidden[i]! + 1 < 2 ^ (List.range' 0 (2 * p.k + 2)).length
        rw [List.length_range']
        omega
    have hend := p.parentClosed_of_climbUp_zero (p.climbUp_foldl _ _ hstart)
    have hsz' : ((List.range' 0 (2 * p.k + 2)).foldl climbStep
        (b.1.set! (p.posInTree i hidden[i]!) true, b.2 + 1, p.posInTree i hidden[i]!)).1.size =
        2 * p.leaves - 1 := (p.climbUp_foldl _ _ hstart).1
    exact ParamSet.parentClosed_foldl_markStep hvalid hfuel l
      (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ hend hsz'

/-- **The hidden paths' marks are closed upwards**, for hidden leaves in the tree, when the
climb's `2k + 2` steps reach the root from every node. -/
theorem ParamSet.parentClosed_hiddenPaths {hidden : Array Nat}
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1)
    (hfuel : 2 * p.leaves - 1 < 2 ^ (2 * p.k + 2)) :
    ParentClosed (p.hiddenPaths hidden).1 := by
  rw [p.hiddenPaths_eq_foldl]
  refine (p.parentClosed_foldl_markStep hvalid hfuel _ (fun i hi => by simp at hi; omega) _ ?_
    (Array.size_replicate)).1
  intro i h
  exfalso
  have : (Array.replicate (2 * p.leaves - 1) false)[i]! = false := by
    by_cases hi : i < 2 * p.leaves - 1
    · rw [getElem!_pos _ _ (by simpa using hi)]; simp
    · rw [getElem!_neg _ _ (by simpa using hi)]; rfl
  simp_all

/-- In marks closed upwards, a marked node's ancestors are marked: the root is. -/
theorem ParentClosed.root {s : Array Bool} (hs : ParentClosed s) :
    ∀ β : ℕ, s[β]! = true → s[0]! = true := by
  intro β
  induction β using Nat.strong_induction_on with
  | _ β ih =>
    intro h
    rcases Nat.eq_zero_or_pos β with h0 | hpos
    · subst h0; exact h
    · exact ih _ (by omega) (hs β h hpos)

/-- On every parameter set, the climb's `2k + 2` steps reach the root from every node. -/
theorem leaves_lt_climbFuel : ∀ p ∈ allParamSets, 2 * p.leaves - 1 < 2 ^ (2 * p.k + 2) := by
  decide

/-- **A leaf of a small tree is a node of the GGM tree.** -/
theorem ParamSet.posInTree_lt {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) :
    p.posInTree i j < 2 * p.leaves - 1 := by
  -- Strategy: with `h = 2^(k-1)`, the first `h` leaves of each tree come first, `τ` per column,
  -- then the second halves of the `τ₁` deeper trees; both blocks end within `L` leaves.
  have hk : 1 ≤ p.k := by unfold ParamSet.k; exact Nat.le_add_left _ _
  have h1 : p.tau1 ≤ p.tau := by
    unfold ParamSet.tau1
    exact (Nat.mod_lt _ (by omega)).le
  set h := 2 ^ (p.k - 1) with hh
  have h2 : 2 ^ p.k = 2 * h := by
    rw [hh, ← pow_succ', Nat.sub_add_cancel hk]
  have hL : p.leaves = p.tau * h + p.tau1 * h := by
    unfold ParamSet.leaves
    rw [h2, ← hh]
    generalize ht : p.tau - p.tau1 = t0
    have : p.tau = t0 + p.tau1 := by omega
    rw [this]
    ring
  unfold ParamSet.posInTree
  simp only [← hh]
  split
  · rename_i hjh
    have : p.tau * j + i < p.tau * h := by
      calc p.tau * j + i < p.tau * j + p.tau := by omega
        _ = p.tau * (j + 1) := by ring
        _ ≤ p.tau * h := Nat.mul_le_mul_left _ hjh
    rw [hL]; omega
  · rename_i hjh
    have hdeep : i < p.tau1 := by
      by_contra hc
      unfold ParamSet.width ParamSet.depth at hj
      simp only [hc, ↓reduceIte, ← hh] at hj
      omega
    have hjw : j < 2 * h := by
      unfold ParamSet.width ParamSet.depth at hj
      simpa only [hdeep, ↓reduceIte, h2] using hj
    have hmod : j % h < h := Nat.mod_lt _ (by positivity)
    have : p.tau1 * (j % h) + i < p.tau1 * h := by
      calc p.tau1 * (j % h) + i < p.tau1 * (j % h) + p.tau1 := by omega
        _ = p.tau1 * (j % h + 1) := by ring
        _ ≤ p.tau1 * h := Nat.mul_le_mul_left _ hmod
    rw [hL]; omega

end FAEST
