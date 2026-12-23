/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.SwapConstruction
public import Assay.RandomOracle.KeyedTreeShift

/-!
# Masking the hidden outputs of the GGM tree's view

The simulator's view of the GGM tree differs from the signer's by masks on what the hidden seeds
expand to and on the masks' high bits at the root. In the hybrid view of depth `D` those outputs
are uniform strings, so masking them keeps the view's distribution.

* `xorOuts`, `idealBytes_xor_evalDistEq`: a uniform string masked by a number below its range is
  uniform.
* `ParamSet.hybridView_mapAt_exp_evalDistEq`, `ParamSet.hybridView_mapAt_root_evalDistEq`:
  masking one hidden expansion, or the root's high bits, keeps the hybrid view's distribution.
* `ParamSet.maskExps`, `ParamSet.hybridView_maskExps_evalDistEq`: so does masking a list of them.
* `ParamSet.revealLen`, `ParamSet.size_of_mem_treeViewHybrid`: what the hybrid view shows at a
  node has the length the node's outputs have.
* `ParamSet.exists_hiddenExp_of_mem_treeViewHybrid`, `ParamSet.exists_hi_of_mem_treeViewHybrid`:
  below each hidden leaf the hybrid view shows one expansion of `voleBytes` bytes, and at the
  root one string of high bits of `hiBytes` bytes.
* `ParamSet.hiddenMasks`, `ParamSet.viewExps_maskExps`: masking the hidden expansions by `x`
  moves tree `i`'s hidden entry of the leaves' expansions by `x i`; the commitments, the nodes off
  the hidden paths and the high bits stay (`ParamSet.viewLeaves_maskExps`,
  `ParamSet.viewNodes_maskExps`, `ParamSet.viewHi_maskExps`).
* `ParamSet.viewHi_mapAt_root`: masking the root moves the high bits by the mask, and leaves the
  rest (`ParamSet.viewLeaves_mapAt_root`, `ParamSet.viewExps_mapAt_root`,
  `ParamSet.viewNodes_mapAt_root`).
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp
namespace FAEST

variable (p : ParamSet)

/-- Each output masked by `A`, as little-endian numbers of the output's length. -/
def xorOuts (A : ℕ) (outs : List ByteArray) : List ByteArray :=
  outs.map fun b => bytesOf (A ^^^ bitsOf b) b.size

/-- A uniform string of `n` bytes masked by `A < 2^(8n)` is uniform. -/
theorem idealBytes_xor_evalDistEq (x : PrgPoint) {A : ℕ} (hA : A < 2 ^ (8 * x.2.2)) :
    (fun b : ByteArray => bytesOf (A ^^^ bitsOf b) b.size) <$> idealBytes x =ᵈ idealBytes x := by
  unfold idealBytes
  rw [Functor.map_map]
  have h := uniformBytes_xor_evalDistEq x.2.2 A hA
  have hf : (fun a : {b : ByteArray // b.size = x.2.2} => bytesOf (A ^^^ bitsOf a.1) a.1.size) =
      fun y => toLE (A ^^^ ofLE y.1) x.2.2 := by
    funext y
    simp only [bytesOf, bitsOf, y.2]
  rw [hf]
  exact h

/-- **Masking a hidden seed's expansion keeps the hybrid view's distribution**: at the node
`2α + 1` below a leaf `α` of the GGM tree, above depth `D`, masking the expansion by
`A < 2^(8 · voleBytes)`. -/
theorem ParamSet.hybridView_mapAt_exp_evalDistEq (iv : ByteArray) (hidden : Array ℕ) (uhash : ByteArray)
    {α D : ℕ} (hα : α < 2 * p.leaves - 1) (hα' : p.leaves - 1 ≤ α)
    (hD : Nat.log 2 (2 * α + 2) < D) {A : ℕ} (hA : A < 2 ^ (8 * p.voleBytes)) (k : p.TreeKey) :
    TreeView.mapAt (2 * α + 1) (xorOuts A) <$>
        (p.ggmTree iv hidden uhash).hybridView idealBytes D k =ᵈ
      (p.ggmTree iv hidden uhash).hybridView idealBytes D k := by
  have hβ : ¬ (2 * α + 1 < 2 * p.leaves - 1) := by omega
  have hpts : (p.ggmTree iv hidden uhash).points (2 * α + 1) =
      [(iv, p.leafTree α ^^^ 2 ^ 31, p.voleBytes)] := by
    simp only [ParamSet.ggmTree, ParamSet.treePoints, hβ, ↓reduceIte,
      show 2 * α + 1 ≠ 0 by omega, show ¬ (2 * α + 1 < p.leaves - 1) by omega,
      show (2 * α + 1 - 1) / 2 = α by omega]
  refine (p.ggmTree iv hidden uhash).hybridView_mapAt_evalDistEq idealBytes D (2 * α + 1)
    (xorOuts A) (xorOuts A) rfl ?_ (fun h => absurd h (by simpa [ParamSet.ggmTree] using hβ))
    (fun outs => ?_) k (by simpa using hD)
  · rw [hpts]
    simp only [List.mapM_cons, List.mapM_nil, bind_pure_comp, map_bind, Functor.map_map,
      xorOuts, List.map_cons]
    have h := idealBytes_xor_evalDistEq (iv, p.leafTree α ^^^ 2 ^ 31, p.voleBytes) hA
    simp only [map_pure, List.map_nil]
    have h2 := h.map fun a => [a]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] at h2 ⊢
    exact h2
  · simp [ParamSet.ggmTree, hβ, show ¬ (2 * α + 1 < p.leaves - 1) by omega]

/-- More than one leaf in every parameter set's GGM tree. -/
theorem one_lt_leaves : ∀ p ∈ allParamSets, 1 < p.leaves := by decide

/-- **Masking the masks' high bits keeps the hybrid view's distribution**: at the root, masking
its second output, the high bits, by `A < 2^(8 · hiBytes)`. -/
theorem ParamSet.hybridView_mapAt_root_evalDistEq (hp : p ∈ allParamSets) (iv : ByteArray)
    (hidden : Array ℕ) (uhash : ByteArray) {D : ℕ} (hD : 0 < D) {A : ℕ}
    (hA : A < 2 ^ (8 * p.hiBytes)) (k : p.TreeKey) :
    TreeView.mapAt 0 (xorOuts A) <$> (p.ggmTree iv hidden uhash).hybridView idealBytes D k =ᵈ
      (p.ggmTree iv hidden uhash).hybridView idealBytes D k := by
  have hl := one_lt_leaves p hp
  refine (p.ggmTree iv hidden uhash).hybridView_mapAt_evalDistEq idealBytes D 0
    (fun outs => outs.take 1 ++ xorOuts A (outs.drop 1)) (xorOuts A) rfl ?_ (fun _ outs => ?_)
    (fun outs => ?_) k (by simpa using hD)
  · simp only [ParamSet.ggmTree, ParamSet.treePoints, ↓reduceIte, List.mapM_cons, List.mapM_nil,
      bind_pure_comp, map_bind, Functor.map_map]
    refine EvalDistEq.bind_right _ fun a => ?_
    have h := idealBytes_xor_evalDistEq (iv, 2 ^ 31 - 1, p.hiBytes) hA
    have h2 := h.map fun b => [a, b]
    rw [Functor.map_map] at h2
    simpa [xorOuts] using h2
  · simp only [ParamSet.ggmTree, show 0 < p.leaves - 1 by omega, ↓reduceIte]
    cases outs <;> rfl
  · simp only [ParamSet.ggmTree, ↓reduceIte]
    cases outs <;> simp [xorOuts]

/-- The view with the expansion below each listed leaf `α` masked by its `A`. -/
def ParamSet.maskExps (l : List (ℕ × ℕ)) (V : TreeView p.TreeKey ByteArray) :
    TreeView p.TreeKey ByteArray :=
  l.foldr (fun a W => TreeView.mapAt (2 * a.1 + 1) (xorOuts a.2) W) V

/-- **Masking several hidden seeds' expansions keeps the hybrid view's distribution.** -/
theorem ParamSet.hybridView_maskExps_evalDistEq (iv : ByteArray) (hidden : Array ℕ) (uhash : ByteArray)
    {D : ℕ} (l : List (ℕ × ℕ))
    (hl : ∀ a ∈ l, a.1 < 2 * p.leaves - 1 ∧ p.leaves - 1 ≤ a.1 ∧
      Nat.log 2 (2 * a.1 + 2) < D ∧ a.2 < 2 ^ (8 * p.voleBytes)) (k : p.TreeKey) :
    p.maskExps l <$> (p.ggmTree iv hidden uhash).hybridView idealBytes D k =ᵈ
      (p.ggmTree iv hidden uhash).hybridView idealBytes D k := by
  induction l with
  | nil =>
    have : p.maskExps [] = id := rfl
    rw [this, id_map]
  | cons a l ih =>
    have ha := hl a (by simp)
    have h1 := ih fun b hb => hl b (by simp [hb])
    have h2 := p.hybridView_mapAt_exp_evalDistEq iv hidden uhash ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 k
    have h3 := h1.map (TreeView.mapAt (2 * a.1 + 1) (xorOuts a.2))
    rw [Functor.map_map] at h3
    exact h3.trans h2

/-- The length of what the GGM tree's view shows at a node: the masks' high bits at the root, a
commitment at a leaf, an expansion below a leaf. -/
def ParamSet.revealLen (β : ℕ) : ℕ :=
  if β = 0 then p.hiBytes else if β < 2 * p.leaves - 1 then 3 * (p.lambda / 8) else p.voleBytes

/-- What a marked node shows has the lengths `revealLen`, for outputs of the points' lengths. -/
theorem ParamSet.reveal_size (hp : p ∈ allParamSets) (iv : ByteArray) (hidden : Array ℕ)
    (uhash : ByteArray) (β : ℕ) (outs : List ByteArray)
    (houts : List.Forall₂ (fun b x => b.size = x.2.2) outs ((p.ggmTree iv hidden uhash).points β)) :
    ∀ b ∈ (p.ggmTree iv hidden uhash).reveal β outs, b.size = p.revealLen β := by
  have hl := one_lt_leaves p hp
  intro b hb
  simp only [ParamSet.ggmTree, ParamSet.treePoints] at houts hb
  unfold ParamSet.revealLen
  by_cases h0 : β = 0
  · subst h0
    simp only [↓reduceIte] at houts hb ⊢
    rcases houts with _ | ⟨-, _ | ⟨h2, h3⟩⟩
    cases h3
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_singleton] at hb
    subst hb; exact h2
  · simp only [h0, ↓reduceIte] at houts hb ⊢
    by_cases h1 : β < p.leaves - 1
    · simp [h1] at hb
    · simp only [h1, ↓reduceIte] at houts hb
      by_cases h2 : β < 2 * p.leaves - 1
      · simp only [h2, ↓reduceIte, List.mem_singleton] at houts hb ⊢
        subst hb
        simp [ParamSet.leafCommitOfExp, bytesOf, Assay.size_toLE]
      · simp only [h2, ↓reduceIte] at houts hb ⊢
        rcases houts with _ | ⟨h3, h4⟩
        cases h4
        simp only [List.mem_singleton] at hb
        subst hb; exact h3

/-- **What the hybrid view of the GGM tree shows has the lengths `revealLen`.** -/
theorem ParamSet.size_of_mem_treeViewHybrid (hp : p ∈ allParamSets) {D : ℕ}
    {z : ByteArray × Array ℕ × ByteArray} {V : TreeView p.TreeKey ByteArray}
    (hV : V ∈ support (p.treeViewHybrid D z)) (β : ℕ) : ∀ b ∈ (V β).2, b.size = p.revealLen β := by
  simp only [ParamSet.treeViewHybrid, support_bind, Set.mem_iUnion] at hV
  obtain ⟨k, -, hV⟩ := hV
  have h := (p.ggmTree z.1 z.2.1 z.2.2).hybridStep_revealed
    (fun β l => ∀ b ∈ l, b.size = p.revealLen β) idealBytes D
    (fun α k => pure (((p.ggmTree z.1 z.2.1 z.2.2).points α).map
      ((p.ggmTree z.1 z.2.1 z.2.2).gen k)))
    (fun β outs hout => p.reveal_size hp _ _ _ β outs
      ((forall₂_of_mem_support_mapM _ _ _ hout).imp fun b x hb => by
        simp only [idealBytes, support_map, Set.mem_image] at hb
        obtain ⟨c, -, rfl⟩ := hb; exact c.2))
    (fun β k outs hout => by
      simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact p.reveal_size hp _ _ _ β _ (List.forall₂_map_left_iff.2
        (List.forall₂_same.2 fun x _ => size_prg p _ _ _ _)))
    (fun β k => p.reveal_size hp _ _ _ β _ (List.forall₂_map_left_iff.2
        (List.forall₂_same.2 fun x _ => size_prg p _ _ _ _))) 0 0 k V hV β
  rcases h with h | h
  · rw [h]; simp
  · exact h

/-- Leaf positions are distinct across the small trees. -/
theorem ParamSet.posInTree_inj {i j i' j' : ℕ} (hi : i < p.tau) (hj : j < p.width i)
    (hi' : i' < p.tau) (hj' : j' < p.width i') (h : p.posInTree i j = p.posInTree i' j') :
    i = i' ∧ j = j' := by
  have hii : i = i' := by
    rw [← p.leafTree_posInTree hi hj, ← p.leafTree_posInTree hi' hj', h]
  subst hii
  refine ⟨rfl, ?_⟩
  have hk : 1 ≤ p.k := by unfold ParamSet.k; exact Nat.le_add_left _ _
  have hw : p.width i ≤ 2 * 2 ^ (p.k - 1) := by
    unfold ParamSet.width ParamSet.depth
    split_ifs
    · rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    · omega
  have hlt1 : ∀ {j}, j < p.width i → 2 ^ (p.k - 1) ≤ j → i < p.tau1 := by
    intro j hj hge
    by_contra hc
    unfold ParamSet.width ParamSet.depth at hj
    simp only [hc, ↓reduceIte] at hj
    omega
  have hmod : ∀ {j}, j < p.width i → 2 ^ (p.k - 1) ≤ j → j % 2 ^ (p.k - 1) = j - 2 ^ (p.k - 1) := by
    intro j hj hge
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  unfold ParamSet.posInTree at h
  simp only at h
  split_ifs at h with h1 h2 h2
  · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p.tau) (by omega : p.tau * j = p.tau * j')
  · have : p.tau * j + i < p.tau * 2 ^ (p.k - 1) := by
      calc p.tau * j + i < p.tau * (j + 1) := by rw [mul_add]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    omega
  · have : p.tau * j' + i < p.tau * 2 ^ (p.k - 1) := by
      calc p.tau * j' + i < p.tau * (j' + 1) := by rw [mul_add]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h3 := hlt1 hj (by omega)
    have h4 : j % 2 ^ (p.k - 1) = j' % 2 ^ (p.k - 1) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < p.tau1)
        (by omega : p.tau1 * (j % 2 ^ (p.k - 1)) = p.tau1 * (j' % 2 ^ (p.k - 1)))
    rw [hmod hj (by omega), hmod hj' (by omega)] at h4
    omega

/-- Marks closed upwards hold at every ancestor of a marked node. -/
theorem ParentClosed.of_isBelow {s : Array Bool} (hs : ParentClosed s) :
    ∀ (n β γ : ℕ), s[β]! = true → (β + 1) / 2 ^ n = γ + 1 → s[γ]! = true
  | 0, β, γ, hβ, h => by simp at h; subst h; exact hβ
  | n + 1, β, γ, hβ, h => by
    rcases Nat.eq_zero_or_pos β with rfl | hpos
    · rw [Nat.div_eq_of_lt (by have := Nat.one_lt_two_pow (n := n + 1) (by omega); omega)] at h
      omega
    refine ParentClosed.of_isBelow hs n ((β - 1) / 2) γ (hs β hβ hpos) ?_
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    rwa [show (β + 1) / 2 = (β - 1) / 2 + 1 by omega] at h

/-- **The hybrid view shows a hidden seed's expansion**: below a marked leaf, one string of
`voleBytes` bytes. -/
theorem ParamSet.exists_hiddenExp_of_mem_treeViewHybrid (hp : p ∈ allParamSets) {D : ℕ}
    {iv uhash : ByteArray} {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    {V : TreeView p.TreeKey ByteArray} (hV : V ∈ support (p.treeViewHybrid D (iv, hidden, uhash)))
    {α : ℕ} (hα : α < 2 * p.leaves - 1) (hα' : p.leaves - 1 ≤ α)
    (hm : (p.hiddenPaths hidden).1[α]! = true) :
    ∃ b, (V (2 * α + 1)).2 = [b] ∧ b.size = p.voleBytes := by
  simp only [ParamSet.treeViewHybrid, support_bind, Set.mem_iUnion] at hV
  obtain ⟨k, -, hV⟩ := hV
  let T := p.ggmTree iv hidden uhash
  let G : ℕ → List ByteArray → Prop := fun β l =>
    (∀ b ∈ l, b.size = p.revealLen β) ∧ (2 * p.leaves - 1 ≤ β → l.length = 1)
  have hG : ∀ β outs, List.Forall₂ (fun b x => b.size = x.2.2) outs (T.points β) →
      G β (T.reveal β outs) := fun β outs h => by
    refine ⟨p.reveal_size hp iv hidden uhash β outs h, fun hβ => ?_⟩
    have hl := h.length_eq
    have h0 : β ≠ 0 := by omega
    simp only [T, ParamSet.ggmTree, ParamSet.treePoints, h0, ↓reduceIte,
      show ¬ β < p.leaves - 1 by omega, show ¬ β < 2 * p.leaves - 1 by omega] at hl ⊢
    simpa using hl
  have hβ := T.hybridStep_marked G idealBytes D (fun α k => pure ((T.points α).map (T.gen k)))
    (fun β outs hout => hG β outs ((forall₂_of_mem_support_mapM _ _ _ hout).imp fun b x hb => by
        simp only [idealBytes, support_map, Set.mem_image] at hb
        obtain ⟨c, -, rfl⟩ := hb; exact c.2))
    (fun β k outs hout => by
      simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact hG β _ (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun x _ => size_prg p _ _ _ _)))
    (fun β k => hG β _ (List.forall₂_map_left_iff.2
        (List.forall₂_same.2 fun x _ => size_prg p _ _ _ _))) 0 0 k V hV
    (β := 2 * α + 1) (KeyedTree.isBelow_zero _) ?_ ?_
  · obtain ⟨hs, hl⟩ := hβ
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (hl (by omega))
    refine ⟨b, hb, ?_⟩
    have := hs b (by simp [hb])
    simpa [ParamSet.revealLen, show 2 * α + 1 ≠ 0 by omega,
      show ¬ 2 * α + 1 < 2 * p.leaves - 1 by omega] using this
  · intro γ _ hγ
    rcases KeyedTree.isBelow_two_mul_add_one hγ with rfl | ⟨n, hn⟩
    · simp only [T, ParamSet.ggmTree, ParamSet.treeMarks, show ¬ 2 * α + 1 < 2 * p.leaves - 1 by
        omega, ↓reduceIte, show (2 * α + 1) % 2 = 1 by omega, show (2 * α + 1 - 1) / 2 = α by omega,
        hm]
      rfl
    · have hle : γ ≤ α := by have := Nat.div_le_self (α + 1) (2 ^ n); omega
      simp only [T, ParamSet.ggmTree]
      rw [p.treeMarks_of_lt hidden (by omega)]
      exact hpc.of_isBelow n α γ hm hn
  · intro γ _ hγ hne
    rcases KeyedTree.isBelow_two_mul_add_one hγ with rfl | ⟨n, hn⟩
    · exact absurd rfl hne
    · have := Nat.div_le_self (α + 1) (2 ^ n)
      simp only [T, ParamSet.ggmTree]; omega
/-- **The hybrid view shows the masks' high bits at the root**: one string of `hiBytes` bytes. -/
theorem ParamSet.exists_hi_of_mem_treeViewHybrid (hp : p ∈ allParamSets) {D : ℕ}
    {iv uhash : ByteArray} {hidden : Array ℕ} (hpc : ParentClosed (p.hiddenPaths hidden).1)
    {V : TreeView p.TreeKey ByteArray} (hV : V ∈ support (p.treeViewHybrid D (iv, hidden, uhash)))
    (hvalid : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1) :
    ∃ b, (V 0).2 = [b] ∧ b.size = p.hiBytes := by
  simp only [ParamSet.treeViewHybrid, support_bind, Set.mem_iUnion] at hV
  obtain ⟨k, -, hV⟩ := hV
  have hL := tau_pos_two_le_leaves p hp
  let T := p.ggmTree iv hidden uhash
  let G : ℕ → List ByteArray → Prop := fun β l =>
    (∀ b ∈ l, b.size = p.revealLen β) ∧ (β = 0 → l.length = 1)
  have hG : ∀ β outs, List.Forall₂ (fun b x => b.size = x.2.2) outs (T.points β) →
      G β (T.reveal β outs) := fun β outs h => by
    refine ⟨p.reveal_size hp iv hidden uhash β outs h, fun hβ => ?_⟩
    subst hβ
    have hl := h.length_eq
    simp only [T, ParamSet.ggmTree, ParamSet.treePoints, ↓reduceIte] at hl ⊢
    simp [hl]
  have hβ := T.hybridStep_marked G idealBytes D (fun α k => pure ((T.points α).map (T.gen k)))
    (fun β outs hout => hG β outs ((forall₂_of_mem_support_mapM _ _ _ hout).imp fun b x hb => by
        simp only [idealBytes, support_map, Set.mem_image] at hb
        obtain ⟨c, -, rfl⟩ := hb; exact c.2))
    (fun β k outs hout => by
      simp only [support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact hG β _ (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun x _ => size_prg p _ _ _ _)))
    (fun β k => hG β _ (List.forall₂_map_left_iff.2
        (List.forall₂_same.2 fun x _ => size_prg p _ _ _ _))) 0 0 k V hV
    (β := 0) (KeyedTree.isBelow_zero _) ?_ ?_
  · obtain ⟨hs, hl⟩ := hβ
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (hl rfl)
    refine ⟨b, hb, ?_⟩
    simpa [ParamSet.revealLen] using hs b (by simp [hb])
  · intro γ _ hγ
    obtain rfl : γ = 0 := by
      obtain ⟨n, hn⟩ := KeyedTree.isBelow_iff.1 hγ
      have := Nat.div_le_self (0 + 1) (2 ^ n); omega
    simp only [T, ParamSet.ggmTree]
    rw [p.treeMarks_of_lt hidden (by omega)]
    exact p.hiddenPaths_root hp hvalid hpc
  · intro γ _ hγ hne
    obtain ⟨n, hn⟩ := KeyedTree.isBelow_iff.1 hγ
    have := Nat.div_le_self (0 + 1) (2 ^ n); omega

/-- Masking keeps the keys a view shows. -/
theorem ParamSet.maskExps_fst (l : List (ℕ × ℕ)) (V : TreeView p.TreeKey ByteArray) (β : ℕ) :
    (p.maskExps l V β).1 = (V β).1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [ParamSet.maskExps, List.foldr_cons] at ih ⊢
    unfold TreeView.mapAt
    split_ifs <;> exact ih

/-- Masking leaves the nodes it does not name. -/
theorem ParamSet.maskExps_of_forall_ne (l : List (ℕ × ℕ)) (V : TreeView p.TreeKey ByteArray)
    {β : ℕ} (h : ∀ a ∈ l, 2 * a.1 + 1 ≠ β) : p.maskExps l V β = V β := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [ParamSet.maskExps, List.foldr_cons] at ih ⊢
    unfold TreeView.mapAt
    simp only [Ne.symm (h a (by simp)), ↓reduceIte]
    exact ih fun b hb => h b (by simp [hb])

/-- Masking a node it names once masks what the node shows. -/
theorem ParamSet.maskExps_of_mem {l : List (ℕ × ℕ)} (hl : (l.map Prod.fst).Nodup)
    (V : TreeView p.TreeKey ByteArray) {a : ℕ × ℕ} (ha : a ∈ l) :
    (p.maskExps l V (2 * a.1 + 1)).2 = xorOuts a.2 (V (2 * a.1 + 1)).2 := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    simp only [ParamSet.maskExps, List.foldr_cons] at ih ⊢
    unfold TreeView.mapAt
    rcases List.mem_cons.1 ha with rfl | ha
    · simp only [↓reduceIte]
      congr 1
      exact congrArg Prod.snd (p.maskExps_of_forall_ne l V fun b hb h => hl.1 ⟨b, hb, by omega⟩)
    · have hne : 2 * a.1 + 1 ≠ 2 * c.1 + 1 := fun h => hl.1 ⟨a, ha, by omega⟩
      simp only [hne, ↓reduceIte]
      exact ih hl.2 ha

/-- The nodes off the hidden paths depend only on the keys a view shows. -/
theorem ParamSet.viewKey_congr (iv : ByteArray) (hidden : Array ℕ)
    {V V' : TreeView p.TreeKey ByteArray} (h : ∀ β, (V β).1 = (V' β).1) :
    ∀ β, p.viewKey iv hidden V β = p.viewKey iv hidden V' β := by
  intro β
  induction β using Nat.strong_induction_on with
  | _ β ih =>
    rcases β with _ | α
    · simp only [ParamSet.viewKey, h]
    · simp only [ParamSet.viewKey, h, ih (α / 2) (by omega)]

/-- The masks of the hidden seeds' expansions: tree `i`'s by `x i`. -/
def ParamSet.hiddenMasks (hidden : Array ℕ) (x : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range p.tau).map fun i => (p.posInTree i hidden[i]!, x i)

/-- Entry `j` of the leaves' expansions from a view. -/
theorem ParamSet.viewExps_getElem! (iv : ByteArray) (hidden : Array ℕ)
    (V : TreeView p.TreeKey ByteArray) {i j : ℕ} (hj : j < p.width i) :
    (p.viewExps iv hidden V i)[j]! =
      if (p.hiddenPaths hidden).1[p.posInTree i j]! then
        bitsOf ((V (2 * p.posInTree i j + 1)).2.headD ByteArray.empty)
      else bitsOf (p.prg ((p.leafExpansion (p.viewKey iv hidden V (p.posInTree i j)) iv i).extract 0
        (p.lambda / 8)) iv (i ^^^ 2 ^ 31) p.voleBytes) := by
  rw [getElem!_pos _ j (by simpa [ParamSet.viewExps] using hj)]
  simp [ParamSet.viewExps]

/-- **Masking the hidden expansions shifts the leaves' expansions**: in tree `i`, the hidden
leaf's moves by `x i`, the others stay. -/
theorem ParamSet.viewExps_maskExps (iv : ByteArray) {hidden : Array ℕ}
    (hvalid : ∀ i < p.tau, hidden[i]! < p.width i) (x : ℕ → ℕ)
    {V : TreeView p.TreeKey ByteArray}
    (hsize : ∀ i < p.tau, ∃ b, (V (2 * p.posInTree i hidden[i]! + 1)).2 = [b] ∧
      b.size = p.voleBytes)
    (hx : ∀ i < p.tau, x i < 2 ^ (8 * p.voleBytes)) {i : ℕ} (hi : i < p.tau) :
    p.viewExps iv hidden (p.maskExps (p.hiddenMasks hidden x) V) i =
      (p.viewExps iv hidden V i).setIfInBounds hidden[i]!
        ((p.viewExps iv hidden V i)[hidden[i]!]! ^^^ x i) := by
  have hnd : ((p.hiddenMasks hidden x).map Prod.fst).Nodup := by
    simp only [ParamSet.hiddenMasks, List.map_map]
    refine List.nodup_range.map_on fun a ha b hb h => ?_
    have ha := List.mem_range.1 ha
    have hb := List.mem_range.1 hb
    exact (p.posInTree_inj ha (hvalid a ha) hb (hvalid b hb) h).1
  have hkey := p.viewKey_congr iv hidden (p.maskExps_fst (p.hiddenMasks hidden x) V)
  apply Array.ext
  · simp [ParamSet.viewExps]
  · intro j hj hj'
    have hw : j < p.width i := by simpa [ParamSet.viewExps] using hj
    have hs : j < (p.viewExps iv hidden V i).size := by simpa [ParamSet.viewExps] using hw
    rw [Array.getElem_setIfInBounds, ← getElem!_pos _ j hj, ← getElem!_pos _ j hs,
      p.viewExps_getElem! iv hidden _ hw, p.viewExps_getElem! iv hidden _ hw, hkey]
    on_goal 2 => exact hs
    by_cases hjk : hidden[i]! = j
    · subst hjk
      have hm := p.hiddenPaths_leaf (fun i hi => p.posInTree_lt hi (hvalid i hi)) hi
      obtain ⟨b, hb, hbs⟩ := hsize i hi
      have hmem : (p.posInTree i hidden[i]!, x i) ∈ p.hiddenMasks hidden x :=
        List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      have h1 := p.maskExps_of_mem hnd V hmem
      simp only at h1
      simp only [hm, ↓reduceIte, h1, hb, xorOuts, List.map_cons, List.map_nil, List.headD_cons,
        bitsOf, bytesOf, hbs]
      rw [Assay.ofLE_toLE (Nat.xor_lt_two_pow (hx i hi) (hbs ▸ Assay.ofLE_lt b)), Nat.xor_comm,
        p.viewExps_getElem! iv hidden V hw]
      simp [hm, hb, bitsOf]
    · simp only [hjk, ↓reduceIte]
      split_ifs with hm
      · rw [p.maskExps_of_forall_ne _ V]
        intro a ha heq
        obtain ⟨i', hi', rfl⟩ := List.mem_map.1 ha
        have hi' := List.mem_range.1 hi'
        obtain ⟨rfl, rfl⟩ := p.posInTree_inj hi hw hi' (hvalid i' hi') (by simp only at heq; omega)
        exact hjk rfl
      · rfl

/-- Masking the hidden expansions leaves the leaves' commitments. -/
theorem ParamSet.viewLeaves_maskExps (iv : ByteArray) (hidden : Array ℕ) (x : ℕ → ℕ)
    (V : TreeView p.TreeKey ByteArray) (uhash : ByteArray) {i : ℕ} (hi : i < p.tau) :
    p.viewLeaves iv hidden (p.maskExps (p.hiddenMasks hidden x) V) uhash i =
      p.viewLeaves iv hidden V uhash i := by
  have hkey := p.viewKey_congr iv hidden (p.maskExps_fst (p.hiddenMasks hidden x) V)
  simp only [ParamSet.viewLeaves, hkey]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  split_ifs
  · rw [p.maskExps_of_forall_ne _ V]
    intro a ha heq
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 ha
    have := p.posInTree_lt hi hj
    have := p.posInTree_ge i' hidden[i']!
    simp only at heq; omega
  · rfl

/-- Masking the hidden expansions leaves the nodes off the hidden paths. -/
theorem ParamSet.viewNodes_maskExps (iv : ByteArray) (hidden : Array ℕ) (x : ℕ → ℕ)
    (V : TreeView p.TreeKey ByteArray) :
    p.viewNodes iv hidden (p.maskExps (p.hiddenMasks hidden x) V) = p.viewNodes iv hidden V := by
  simp only [ParamSet.viewNodes,
    funext (p.viewKey_congr iv hidden (p.maskExps_fst (p.hiddenMasks hidden x) V))]

/-- Masking the hidden expansions leaves the root's high bits. -/
theorem ParamSet.viewHi_maskExps (hidden : Array ℕ) (x : ℕ → ℕ)
    (V : TreeView p.TreeKey ByteArray) :
    p.viewHi (p.maskExps (p.hiddenMasks hidden x) V) = p.viewHi V := by
  simp only [ParamSet.viewHi, p.maskExps_of_forall_ne _ V (β := 0) fun a _ h => by omega]

/-- **Masking the root's high bits** by `A` below `2^(8 · hiBytes)`: the view's high bits move by
`A`, when the view shows one string of `hiBytes` bytes there. -/
theorem ParamSet.viewHi_mapAt_root {V : TreeView p.TreeKey ByteArray} {b : ByteArray}
    (hb : (V 0).2 = [b]) (hbs : b.size = p.hiBytes) (A : ℕ) :
    p.viewHi (TreeView.mapAt 0 (xorOuts A) V) = bytesOf (bitsOf (p.viewHi V) ^^^ A) p.hiBytes := by
  simp [ParamSet.viewHi, TreeView.mapAt, hb, xorOuts, hbs, Nat.xor_comm]

/-- Masking the root leaves the leaves' commitments. -/
theorem ParamSet.viewLeaves_mapAt_root (hp : p ∈ allParamSets) (iv : ByteArray)
    (hidden : Array ℕ) (A : ℕ) (V : TreeView p.TreeKey ByteArray) (uhash : ByteArray) (i : ℕ) :
    p.viewLeaves iv hidden (TreeView.mapAt 0 (xorOuts A) V) uhash i =
      p.viewLeaves iv hidden V uhash i := by
  have hl := one_lt_leaves p hp
  have hkey := p.viewKey_congr iv hidden (TreeView.mapAt_fst 0 (xorOuts A) V)
  simp only [ParamSet.viewLeaves, hkey]
  refine List.map_congr_left fun j _ => ?_
  have := p.posInTree_ge i j
  simp only [TreeView.mapAt, show p.posInTree i j ≠ 0 by omega, ↓reduceIte]

/-- Masking the root leaves the leaves' expansions. -/
theorem ParamSet.viewExps_mapAt_root (iv : ByteArray) (hidden : Array ℕ) (A : ℕ)
    (V : TreeView p.TreeKey ByteArray) (i : ℕ) :
    p.viewExps iv hidden (TreeView.mapAt 0 (xorOuts A) V) i = p.viewExps iv hidden V i := by
  have hkey := p.viewKey_congr iv hidden (TreeView.mapAt_fst 0 (xorOuts A) V)
  simp only [ParamSet.viewExps, hkey, TreeView.mapAt, show ∀ n, 2 * n + 1 ≠ 0 by omega, ↓reduceIte]

/-- Masking the root leaves the nodes off the hidden paths. -/
theorem ParamSet.viewNodes_mapAt_root (iv : ByteArray) (hidden : Array ℕ) (A : ℕ)
    (V : TreeView p.TreeKey ByteArray) :
    p.viewNodes iv hidden (TreeView.mapAt 0 (xorOuts A) V) = p.viewNodes iv hidden V := by
  simp only [ParamSet.viewNodes, funext (p.viewKey_congr iv hidden (TreeView.mapAt_fst 0 (xorOuts A) V))]

end FAEST

end
