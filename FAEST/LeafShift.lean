/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.MaskCorrelation

/-!
# Shifting the hidden leaves

The verifier never sees the expansion of a tree's hidden leaf. Moving that expansion by `δ_i`
moves the prover's `u_i` by `δ_i` and row `d` of the tree by `δ_i` where bit `d` of the hidden
leaf is set (`convertToVoleExp_setIfInBounds`), and the verifier's rows stay correlated with the
moved small VOLEs (`rowsCorrelated_smallVolesOf_shift`). Correlated rows are a function of the
prover's small VOLEs and corrections, `qRowsOf` (`eq_qRowsOf_of_rowsCorrelated`), which a
simulator can compute. The signing simulator uses this to
trade the witness for a dummy one.
-/

@[expose] public section

namespace FAEST

open Finset Assay Assay.Vole


/-- `convertToVoleExp` as a fold of `halveStep` over the levels. -/
theorem convertToVoleExp_eq (p : ParamSet) (r : Array ℕ) (i : ℕ) :
    p.convertToVoleExp r i =
      let s := (List.range (p.depth i)).foldl (fun s _ => halveStep s) (r, #[])
      (s.1[0]!, s.2) := by
  unfold ParamSet.convertToVoleExp
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, map_pure,
    List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- Shifting one leaf's expansion by `δ` shifts `u` by `δ` and row `d` by `δ` where bit `d`
of the leaf's index is set. -/
theorem convertToVoleExp_setIfInBounds (p : ParamSet) (r : Array ℕ) (i : ℕ)
    (hr : r.size = 2 ^ p.depth i) (y : ℕ) (hy : y < 2 ^ p.depth i) (δ : ℕ) :
    (p.convertToVoleExp (r.setIfInBounds y (r[y]! ^^^ δ)) i).1 =
        (p.convertToVoleExp r i).1 ^^^ δ ∧
      (p.convertToVoleExp (r.setIfInBounds y (r[y]! ^^^ δ)) i).2.size = p.depth i ∧
      ∀ d < p.depth i, (p.convertToVoleExp (r.setIfInBounds y (r[y]! ^^^ δ)) i).2[d]! =
        (p.convertToVoleExp r i).2[d]! ^^^ (if y.testBit d then δ else 0) := by
  -- Both sides as Assay's VOLE of the leaf strings; the sums differ in one term.
  have hr' : (r.setIfInBounds y (r[y]! ^^^ δ)).size = 2 ^ p.depth i := by simp [hr]
  obtain ⟨a1, a2, a3⟩ := halving_eq_vole _ _ hr'
  obtain ⟨b1, -, b3⟩ := halving_eq_vole _ _ hr
  rw [convertToVoleExp_eq, convertToVoleExp_eq]
  have hleaf : (fun x : Fin (2 ^ p.depth i) => natBits (r.setIfInBounds y (r[y]! ^^^ δ))[(x : ℕ)]!)
      = Function.update (fun x : Fin (2 ^ p.depth i) => natBits r[(x : ℕ)]!) ⟨y, hy⟩
          (natBits r[y]! + natBits δ) := by
    funext x
    by_cases hx : (x : ℕ) = y
    · have : x = ⟨y, hy⟩ := Fin.ext hx
      subst this
      have hyr : y < r.size := by rw [hr]; exact hy
      simp [Array.getElem!_eq_getD, hyr, natBits_xor]
    · have hne : x ≠ ⟨y, hy⟩ := fun h => hx (by rw [h])
      rw [Function.update_of_ne hne]
      simp [Array.getElem!_eq_getD, Ne.symm hx]
  rw [hleaf] at a1 a3
  refine ⟨natBits_injective ?_, a2, fun d hd => natBits_injective ?_⟩
  · rw [a1, natBits_xor, b1, voleU, voleU, Finset.sum_update_of_mem (mem_univ _)]
    rw [← Finset.add_sum_erase _ _ (mem_univ (⟨y, hy⟩ : Fin (2 ^ p.depth i))),
      Finset.sdiff_singleton_eq_erase]
    abel
  · rw [a3 ⟨d, hd⟩, natBits_xor, b3 ⟨d, hd⟩, voleV, voleV]
    rw [← Finset.add_sum_erase _ _ (mem_univ (⟨y, hy⟩ : Fin (2 ^ p.depth i))),
      ← Finset.add_sum_erase _ (fun x : Fin (2 ^ p.depth i) => bitCoeff (leafLabel _ x ⟨d, hd⟩) •
        natBits r[(x : ℕ)]!) (mem_univ (⟨y, hy⟩ : Fin (2 ^ p.depth i)))]
    have hrest : ∑ x ∈ univ.erase (⟨y, hy⟩ : Fin (2 ^ p.depth i)), bitCoeff (leafLabel _ x ⟨d, hd⟩) •
        Function.update (fun x : Fin (2 ^ p.depth i) => natBits r[(x : ℕ)]!) ⟨y, hy⟩
          (natBits r[y]! + natBits δ) x =
        ∑ x ∈ univ.erase (⟨y, hy⟩ : Fin (2 ^ p.depth i)), bitCoeff (leafLabel _ x ⟨d, hd⟩) •
          natBits r[(x : ℕ)]! :=
      sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
    rw [hrest, Function.update_self]
    by_cases hb : y.testBit d
    · simp [leafLabel, hb, bitCoeff]; abel
    · simp [leafLabel, hb, bitCoeff, natBits_zero]

/-- The rows of `convertToVoleExp` number `depth i` on `2 ^ depth i` leaves. -/
theorem size_convertToVoleExp (p : ParamSet) (r : Array ℕ) (i : ℕ) (hr : r.size = 2 ^ p.depth i) :
    (p.convertToVoleExp r i).2.size = p.depth i := by
  rw [convertToVoleExp_eq]
  exact (halving_eq_vole _ _ hr).2.1

/-- `smallVolesOf` tree by tree: tree `i`'s `u_i`, and its rows from position
`Σ_{t<i} depth t` on. -/
theorem smallVolesOf_spec (p : ParamSet) (r : ℕ → Array ℕ)
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) :
    (p.smallVolesOf r).2.size = ∑ t ∈ range p.tau, p.depth t ∧
      (∀ i < p.tau, (p.smallVolesOf r).1[i]! = (p.convertToVoleExp (r i) i).1) ∧
      ∀ i < p.tau, ∀ d < p.depth i, (p.smallVolesOf r).2[∑ t ∈ range i, p.depth t + d]! =
        (p.convertToVoleExp (r i) i).2[d]! := by
  -- The loop as a fold pushing each tree's `u_i` and appending its rows.
  have heq : p.smallVolesOf r = (List.range p.tau).foldl (fun acc i =>
      (acc.1.push (p.convertToVoleExp (r i) i).1, acc.2 ++ (p.convertToVoleExp (r i) i).2))
      (#[], #[]) := by
    unfold ParamSet.smallVolesOf
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, map_pure,
      List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rfl
  have hsz : ∀ t < p.tau, (p.convertToVoleExp (r t) t).2.size = p.depth t := fun t ht =>
    size_convertToVoleExp p _ t (hr t ht)
  rw [heq, foldl_push_append]
  refine ⟨?_, fun i hi => by simp [hi], fun i hi d hd => ?_⟩
  · rw [size_foldl_append]
    simp only [Array.size_empty, zero_add]
    exact sum_congr rfl fun t ht => hsz t (mem_range.1 ht)
  · have hoff : ∑ t ∈ range i, p.depth t = (#[] : Array ℕ).size +
        ∑ t ∈ range i, (p.convertToVoleExp (r t) t).2.size := by
      simp only [Array.size_empty, zero_add]
      exact sum_congr rfl fun t ht => (hsz t (by have := mem_range.1 ht; omega)).symm
    rw [hoff]
    exact getElem!_foldl_append _ _ _ i hi d (by rw [hsz i hi]; exact hd)

/-- Shifting the prover's small VOLEs keeps the rows correlated: `u_i` moved by `δ_i` and row
`d` of tree `i` by `δ_i` where `chall_3`'s bit is set. -/
theorem ParamSet.RowsCorrelated.shift {p : ParamSet} {chall3 c : ByteArray} {Q : Array ℕ}
    {sv : Array ℕ × Array ℕ} (hQ : p.RowsCorrelated chall3 c Q sv) (sv' : Array ℕ × Array ℕ)
    (δ : ℕ → ℕ) (hsize : sv'.2.size = ∑ t ∈ range p.tau, p.depth t)
    (hu : ∀ i < p.tau, sv'.1[i]! = sv.1[i]! ^^^ δ i)
    (hv : ∀ i < p.tau, ∀ d < p.depth i, sv'.2[∑ t ∈ range i, p.depth t + d]! =
      sv.2[∑ t ∈ range i, p.depth t + d]! ^^^
        (if (bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) then δ i else 0)) :
    p.RowsCorrelated chall3 c Q sv' where
  size_Q := hQ.size_Q
  size_sv := hsize
  testBit i hi d hd x := by
    rw [hQ.testBit i hi d hd x, hu i hi, hv i hi d hd]
    by_cases hb : (bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d)
    · simp only [hb, ↓reduceIte, Nat.testBit_xor, Bool.true_and]
      cases (sv.2[∑ t ∈ range i, p.depth t + d]!).testBit x <;> cases (sv.1[i]!).testBit x <;>
        cases (δ i).testBit x <;> simp
    · simp [hb]

/-- **Shifting the hidden leaves keeps the rows correlated**: with tree `i`'s expansion at its
hidden leaf (named by `chall_3`) moved by `δ_i`, the small VOLEs are still correlated with the
same verifier rows. -/
theorem rowsCorrelated_smallVolesOf_shift {p : ParamSet} {chall3 c : ByteArray} {Q : Array ℕ}
    (r : ℕ → Array ℕ) (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i)
    (hQ : p.RowsCorrelated chall3 c Q (p.smallVolesOf r)) (δ : ℕ → ℕ) :
    p.RowsCorrelated chall3 c Q (p.smallVolesOf fun i =>
      (r i).setIfInBounds (p.decodeChallenge chall3)[i]!
        ((r i)[(p.decodeChallenge chall3)[i]!]! ^^^ δ i)) := by
  -- Tree by tree, `convertToVoleExp_setIfInBounds`; the hidden leaf's bits are `chall_3`'s.
  have hr' : ∀ i < p.tau, ((r i).setIfInBounds (p.decodeChallenge chall3)[i]!
      ((r i)[(p.decodeChallenge chall3)[i]!]! ^^^ δ i)).size = 2 ^ p.depth i := fun i hi => by
    simp [hr i hi]
  obtain ⟨-, hu, hv⟩ := smallVolesOf_spec p r hr
  obtain ⟨hs', hu', hv'⟩ := smallVolesOf_spec p _ hr'
  refine hQ.shift _ δ hs' (fun i hi => ?_) (fun i hi d hd => ?_)
  · rw [hu' i hi, hu i hi]
    exact (convertToVoleExp_setIfInBounds p _ i (hr i hi) _ (decodeChallenge_lt p chall3 i hi) _).1
  · rw [hv' i hi d hd, hv i hi d hd, ← testBit_decodeChallenge p chall3 i d hi hd]
    exact (convertToVoleExp_setIfInBounds p _ i (hr i hi) _
      (decodeChallenge_lt p chall3 i hi) _).2.2 d hd

/-- The verifier's rows that a prover's small VOLEs `sv` and corrections `c` determine at
`chall_3`: row `d` of tree `i` is the prover's, plus `u_i + c_i` where `chall_3`'s bit is set. -/
def ParamSet.qRowsOf (p : ParamSet) (chall3 c : ByteArray) (sv : Array ℕ × Array ℕ) : Array ℕ :=
  (List.range p.tau).foldl (fun acc i => acc ++ (Array.range (p.depth i)).map fun d =>
    sv.2[∑ t ∈ range i, p.depth t + d]! ^^^
      (if (bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) then
        sv.1[i]! ^^^ (if i = 0 then 0
          else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))
      else 0)) #[]

/-- The rows `qRowsOf` determines, tree by tree. -/
theorem qRowsOf_spec (p : ParamSet) (chall3 c : ByteArray) (sv : Array ℕ × Array ℕ) :
    (p.qRowsOf chall3 c sv).size = ∑ t ∈ range p.tau, p.depth t ∧
      ∀ i < p.tau, ∀ d < p.depth i, (p.qRowsOf chall3 c sv)[∑ t ∈ range i, p.depth t + d]! =
        sv.2[∑ t ∈ range i, p.depth t + d]! ^^^
          (if (bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) then
            sv.1[i]! ^^^ (if i = 0 then 0
              else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))
          else 0) := by
  have hsz : ∀ i, ((Array.range (p.depth i)).map fun d =>
      sv.2[∑ t ∈ range i, p.depth t + d]! ^^^
        (if (bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) then
          sv.1[i]! ^^^ (if i = 0 then 0
            else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))
        else 0)).size = p.depth i := fun i => by simp
  refine ⟨?_, fun i hi d hd => ?_⟩
  · unfold ParamSet.qRowsOf
    rw [size_foldl_append]
    simp [hsz]
  · have hoff : ∑ t ∈ range i, p.depth t = (#[] : Array ℕ).size + ∑ t ∈ range i,
        ((Array.range (p.depth t)).map fun d =>
          sv.2[∑ t' ∈ range t, p.depth t' + d]! ^^^
            (if (bitsOf chall3).testBit (∑ t' ∈ range t, p.depth t' + d) then
              sv.1[t]! ^^^ (if t = 0 then 0
                else bitsOf (c.extract ((t - 1) * (p.ell / 8)) (t * (p.ell / 8))))
            else 0)).size := by simp [hsz]
    unfold ParamSet.qRowsOf
    conv_lhs => rw [hoff]
    rw [getElem!_foldl_append _ _ _ i hi d (by rw [hsz]; exact hd)]
    exact Assay.getElem!_map_range _ hd

/-- The rows `qRowsOf` determines are correlated with the prover's small VOLEs, when those have
`Σ_t depth t` rows. -/
theorem rowsCorrelated_qRowsOf (p : ParamSet) (chall3 c : ByteArray) (sv : Array ℕ × Array ℕ)
    (hsv : sv.2.size = ∑ t ∈ range p.tau, p.depth t) :
    p.RowsCorrelated chall3 c (p.qRowsOf chall3 c sv) sv where
  size_Q := (qRowsOf_spec p chall3 c sv).1
  size_sv := hsv
  testBit i hi d hd x := by
    rw [(qRowsOf_spec p chall3 c sv).2 i hi d hd, Nat.testBit_xor]
    split_ifs with hb <;> simp [hb]

/-- **Correlated rows are the ones `qRowsOf` determines.** -/
theorem eq_qRowsOf_of_rowsCorrelated {p : ParamSet} {chall3 c : ByteArray} {Q : Array ℕ}
    {sv : Array ℕ × Array ℕ} (hQ : p.RowsCorrelated chall3 c Q sv) :
    Q = p.qRowsOf chall3 c sv := by
  -- Entry by entry: each lies in some tree, where both satisfy the row correlation.
  have h2 := rowsCorrelated_qRowsOf p chall3 c sv hQ.size_sv
  refine Array.ext (by rw [hQ.size_Q, h2.size_Q]) fun r h1 _ => ?_
  rw [hQ.size_Q] at h1
  obtain ⟨i, hi, d, hd, rfl⟩ := exists_block _ _ _ h1
  rw [← getElem!_pos Q _ (by rw [hQ.size_Q]; exact h1),
    ← getElem!_pos (p.qRowsOf chall3 c sv) _ (by rw [h2.size_Q]; exact h1)]
  apply Nat.eq_of_testBit_eq; intro x
  rw [hQ.testBit i hi d hd x, h2.testBit i hi d hd x]


/-- The small VOLEs with tree `i`'s hidden leaf moved by `δ_i`: `u_i` moves by `δ_i`, and row `d`
of tree `i` by `δ_i` where `chall_3`'s bit is set. -/
theorem smallVolesOf_shift (p : ParamSet) (chall3 : ByteArray) (r : ℕ → Array ℕ)
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) (δ : ℕ → ℕ) :
    let r' := fun i => (r i).setIfInBounds (p.decodeChallenge chall3)[i]!
      ((r i)[(p.decodeChallenge chall3)[i]!]! ^^^ δ i)
    (p.smallVolesOf r').2.size = ∑ t ∈ range p.tau, p.depth t ∧
      (∀ i < p.tau, (p.smallVolesOf r').1[i]! = (p.smallVolesOf r).1[i]! ^^^ δ i) ∧
      ∀ i < p.tau, ∀ d < p.depth i,
        (p.smallVolesOf r').2[∑ t ∈ range i, p.depth t + d]! =
          (p.smallVolesOf r).2[∑ t ∈ range i, p.depth t + d]! ^^^
            (if (bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) then δ i else 0) := by
  intro r'
  have hr' : ∀ i < p.tau, (r' i).size = 2 ^ p.depth i := fun i hi => by simp [r', hr i hi]
  obtain ⟨-, hu, hv⟩ := smallVolesOf_spec p r hr
  obtain ⟨hs', hu', hv'⟩ := smallVolesOf_spec p r' hr'
  refine ⟨hs', fun i hi => ?_, fun i hi d hd => ?_⟩
  · rw [hu' i hi, hu i hi]
    exact (convertToVoleExp_setIfInBounds p _ i (hr i hi) _ (decodeChallenge_lt p chall3 i hi) _).1
  · rw [hv' i hi d hd, hv i hi d hd, ← testBit_decodeChallenge p chall3 i d hi hd]
    exact (convertToVoleExp_setIfInBounds p _ i (hr i hi) _
      (decodeChallenge_lt p chall3 i hi) _).2.2 d hd



/-- **The lifted rows read only the first `ℓ` bits of the rows**: rows agreeing there lift alike. -/
theorem liftColumns_congr_low (p : ParamSet) (t : Crt.Tables) (rows rows' : Array ℕ)
    (hsize : rows'.size = rows.size)
    (hbits : ∀ k < rows.size, ∀ x < p.ell, rows'[k]!.testBit x = rows[k]!.testBit x) :
    p.liftColumns t (columnsOf rows' p.ellHat) = p.liftColumns t (columnsOf rows p.ellHat) := by
  have hcol : ∀ x < p.ell, (columnsOf rows' p.ellHat)[x]! = (columnsOf rows p.ellHat)[x]! :=
    fun x hx => by
      apply Nat.eq_of_testBit_eq; intro k
      rw [(columnsOf_spec _ _).2, (columnsOf_spec _ _).2, hsize]
      by_cases hk : k < rows.size
      · simp [hk, hbits k hk x hx]
      · simp [hk]
  unfold ParamSet.liftColumns
  have he : (columnsOf rows' p.ellHat).extract 0 p.ell = (columnsOf rows p.ellHat).extract 0 p.ell := by
    have h1 : ((columnsOf rows' p.ellHat).extract 0 p.ell).size = p.ell := by
      rw [Array.size_extract, (columnsOf_spec _ _).1]; unfold ParamSet.ellHat; omega
    have h2 : ((columnsOf rows p.ellHat).extract 0 p.ell).size = p.ell := by
      rw [Array.size_extract, (columnsOf_spec _ _).1]; unfold ParamSet.ellHat; omega
    refine Array.ext (by rw [h1, h2]) fun x hx1 hx2 => ?_
    rw [h1] at hx1
    have hx3 : x < (columnsOf rows' p.ellHat).size := by
      rw [(columnsOf_spec _ _).1]; unfold ParamSet.ellHat; omega
    have hx4 : x < (columnsOf rows p.ellHat).size := by
      rw [(columnsOf_spec _ _).1]; unfold ParamSet.ellHat; omega
    simp only [Array.getElem_extract, Nat.zero_add]
    rw [← getElem!_pos _ x hx3, ← getElem!_pos _ x hx4, hcol x hx1]
  rw [he]

end FAEST
