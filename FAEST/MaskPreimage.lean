/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.HonestTranscript
import Batteries.Data.Nat.Bitwise.Lemmas

/-!
# Every key-sized value is a lifted mask plus a multiple of the tree moduli

The masks' rows are lifted by `W_CRT` and padded by multiples of `M_TREE`, the product of the tree
moduli. Lifting is injective on `λ - w_grind` bits and `M_TREE` has degree `λ - w_grind`, so every
`x < 2^λ` is `W_CRT · ρ ⊕ η · M_TREE` for some `ρ < 2^(λ - w_grind)` and `η < 2^w_grind`
(`exists_uBar_preimage`). The signing simulator uses it to shift a mask by any target value.
-/

open Polynomial Assay Finset

@[expose] public section

namespace FAEST

/-- The tree moduli's product is a nonzero polynomial of degree `λ - w_grind`. -/
theorem toPoly_mTree (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hshape : p.tableShapeHolds t = true) :
    toPoly t.mTree ≠ 0 ∧ (toPoly t.mTree).natDegree = p.lambda - p.wGrind := by
  have hms := tables_moduli_ne_zero htab
  obtain ⟨-, hsize, hdeg⟩ := shape_facts hshape hms
  rw [tables_mTree htab, Crt.mTree, ← Array.foldl_toList, toPoly_foldl_pmul, toPoly_one, one_mul,
    toList_eq_map_range, hsize, List.map_map, ← sum_depth_tau p hp]
  have key : ∀ n ≤ p.tau, ((List.range n).map (toPoly ∘ fun x => t.moduli[x]!)).prod ≠ 0 ∧
      ((List.range n).map (toPoly ∘ fun x => t.moduli[x]!)).prod.natDegree =
        ∑ k ∈ range n, p.depth k := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h0, h1⟩ := ih (by omega)
      have hk : toPoly t.moduli[n]! ≠ 0 := fun h =>
        (hdeg n (by omega)).2 (toPoly_injective (by rw [h, toPoly_zero]))
      rw [List.range_succ, List.map_append, List.prod_append, sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Function.comp_apply]
      refine ⟨mul_ne_zero h0 hk, ?_⟩
      rw [Polynomial.natDegree_mul h0 hk, h1,
        (natDegree_toPoly (hdeg n (by omega)).2).trans (hdeg n (by omega)).1]
  exact key p.tau le_rfl

/-- **The masks' CRT is onto**: every `x < 2^λ` is `W_CRT · ρ + η · M_tree` for some
`ρ < 2^(λ - w_grind)` and `η < 2^w_grind`. -/
theorem exists_uBar_preimage (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t)
    (hshape : p.tableShapeHolds t = true) {x : ℕ} (hx : x < 2 ^ p.lambda) :
    ∃ ρ < 2 ^ (p.lambda - p.wGrind), ∃ η < 2 ^ p.wGrind,
      matMulTbl t.wCrt ρ p.lambda ^^^ Crt.pmul η t.mTree = x := by
  have hcrt := ParamSet.crtLiftHolds_tables htab
  -- Strategy: the map is injective on the box (the `M_tree` part has degree at least
  -- `λ - w_grind` unless `η` vanishes, the `W_CRT` part less), and the box has `2^λ` points.
  obtain ⟨hlam, hnd⟩ := tables_dims htab
  have hw := wGrind_le_lambda p hp
  let F : ℕ × ℕ → ℕ := fun z => matMulTbl t.wCrt z.1 p.lambda ^^^ Crt.pmul z.2 t.mTree
  let S := range (2 ^ (p.lambda - p.wGrind)) ×ˢ range (2 ^ p.wGrind)
  have hmaps : ∀ z ∈ S, F z ∈ range (2 ^ p.lambda) := fun z hz => by
    simp only [S, mem_product, mem_range] at hz
    exact mem_range.2 (uBar_lt p hp htab hshape _ _ hz.2)
  have hinj : Set.InjOn F S := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [S, coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hab hab'
    simp only [F] at heq
    have hx1 : matMulTbl t.wCrt (a ^^^ a') p.lambda = Crt.pmul (b ^^^ b') t.mTree := by
      rw [matMulTbl_xor, Crt.pmul_xor_left]
      have := congrArg (· ^^^ (matMulTbl t.wCrt a' p.lambda ^^^ Crt.pmul b t.mTree)) heq
      apply Nat.eq_of_testBit_eq; intro i
      have := congrArg (fun z => z.testBit i) this
      simp only [Nat.testBit_xor] at this ⊢
      revert this
      cases (matMulTbl t.wCrt a p.lambda).testBit i <;> cases (matMulTbl t.wCrt a' p.lambda).testBit i <;>
        cases (Crt.pmul b t.mTree).testBit i <;> cases (Crt.pmul b' t.mTree).testBit i <;> simp
    have hlt : matMulTbl t.wCrt (a ^^^ a') p.lambda < 2 ^ (p.lambda - p.wGrind) := by
      have := matMulTbl_wCrt_lt hcrt (d := a ^^^ a') (by rw [hnd]; exact Nat.xor_lt_two_pow hab.1 hab'.1)
      rwa [hlam, hnd] at this
    have hb : b = b' := by
      by_contra hne
      have hne' : b ^^^ b' ≠ 0 := fun h => hne (Nat.eq_of_xor_eq_zero h)
      rw [hx1, lt_two_pow_iff_degree_lt, Crt.toPoly_pmul] at hlt
      have hbp : toPoly (b ^^^ b') ≠ 0 := fun h => hne' (toPoly_injective (by rw [h, toPoly_zero]))
      obtain ⟨hm0, hmd⟩ := toPoly_mTree p hp htab hshape
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hbp,
        Polynomial.degree_eq_natDegree hm0, hmd] at hlt
      have h2 : (toPoly (b ^^^ b')).natDegree + (p.lambda - p.wGrind) < p.lambda - p.wGrind := by
        exact_mod_cast hlt
      omega
    subst hb
    rw [Nat.xor_self, show Crt.pmul 0 t.mTree = 0 from toPoly_injective (by
      rw [Crt.toPoly_pmul, toPoly_zero, zero_mul])] at hx1
    have := matMulTbl_wCrt_injective hcrt (a := a ^^^ a') (b := 0)
      (by rw [hnd]; exact Nat.xor_lt_two_pow hab.1 hab'.1) (by positivity)
      (by rw [hlam, hx1, matMulTbl_zero])
    rw [Nat.eq_of_xor_eq_zero this]
  have hcard : (range (2 ^ p.lambda)).card ≤ S.card := by
    simp only [S, card_product, card_range, ← pow_add, Nat.sub_add_cancel hw, le_refl]
  obtain ⟨z, hz, hzx⟩ := Finset.surj_on_of_inj_on_of_card_le (fun z hz => F z) (fun z hz => hmaps z hz)
    (fun a b ha hb h => hinj ha hb h) hcard x (mem_range.2 hx)
  simp only [S, mem_product, mem_range] at hz
  exact ⟨z.1, hz.1, z.2, hz.2, hzx.symm⟩

end FAEST
