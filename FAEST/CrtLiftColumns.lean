/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Sign
public import FAEST.CrtModuli
import Mathlib.Tactic.LinearCombination

/-!
# The derived CRT lift is the CRT basis

For pairwise distinct irreducible tree moduli, the columns `crtLiftCols` computes are the CRT
basis of `F₂[x] / (M_tree)`: the column for residue bit `b` of modulus `M` is `x^b` modulo `M`
and `0` modulo every other tree modulus, and has degree below `deg M_tree`. With the tree
moduli of every parameter set, this proves the lift check `Tables.crtLiftHolds` on the derived
tables.

## Main results

* `FAEST.Crt.pmod_liftCol` — the residues of a lift column.
* `FAEST.Crt.Tables.crtLiftHolds_of` — the lift check for distinct irreducible moduli.
* `FAEST.ParamSet.crtLiftHolds_tables` — the derived tables pass the lift check.
-/

@[expose] public section

namespace FAEST

open Polynomial Assay

namespace Crt

/-- The lift column for residue bit `b` of modulus `m`, with tree product `mt`: the CRT
idempotent `e = q · (q⁻¹ mod m) mod mt` of `m`, where `q = mt / m`, times `x^b`. -/
def liftCol (mt m b : ℕ) : ℕ :=
  pmulmod (pmulmod (pdivmod mt m).1 (pinvmod (pdivmod mt m).1 m) mt) (1 <<< b) mt

/-- `crtLiftCols` lists the lift columns modulus by modulus, bit by bit. -/
theorem crtLiftCols_eq (moduli : Array ℕ) : crtLiftCols moduli =
    (moduli.toList.flatMap fun m =>
      (List.range (pdeg m)).map (liftCol (mTree moduli) m)).toArray := by
  -- Two nested folds that push: a concatenation of the inner lists.
  unfold crtLiftCols
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', List.forIn_pure_yield_eq_foldl,
    ← Array.forIn_toList, pure_bind]
  have hin : ∀ (L : List ℕ) (g : ℕ → ℕ) (acc : Array ℕ),
      L.foldl (fun b a => b.push (g a)) acc = acc ++ (L.map g).toArray := by
    intro L g
    induction L with
    | nil => intro acc; simp
    | cons x L ih => intro acc; rw [List.foldl_cons, ih]; simp
  have hout : ∀ (l : List ℕ) (acc : Array ℕ), l.foldl (fun b a =>
      (List.range (pdeg a)).foldl (fun b a_1 => b.push (liftCol (mTree moduli) a a_1)) b) acc =
      acc ++ (l.flatMap fun m => (List.range (pdeg m)).map (liftCol (mTree moduli) m)).toArray := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih => intro acc; rw [List.foldl_cons, ih, hin]; simp
  exact (hout _ #[]).trans (by simp)

/-! ## The residues of a lift column -/

/-- **The residues of a lift column**: for pairwise distinct irreducible moduli `ms` with
product `mt`, the lift column for bit `b < deg m` of `m ∈ ms` is `x^b` modulo `m` and `0`
modulo every other `m' ∈ ms`. The quotient `q = mt / m` is the product of the other moduli, so
it is coprime to `m` and divisible by each other modulus; `q · (q⁻¹ mod m)` is then `1` modulo
`m` and `0` modulo the others, and reducing modulo `mt` keeps these residues. -/
theorem pmod_liftCol {ms : List ℕ} (hirr : ∀ m ∈ ms, Irreducible (toPoly m)) (hnd : ms.Nodup)
    {m m' b : ℕ} (hm : m ∈ ms) (hm' : m' ∈ ms) (hb : b < pdeg m) :
    pmod (liftCol (ms.foldl pmul 1) m b) m' = if m' = m then 1 <<< b else 0 := by
  have hne : ∀ x ∈ ms, x ≠ 0 := by
    rintro x hx rfl; have := hirr 0 hx; rw [toPoly_zero] at this; exact not_irreducible_zero this
  have hm0 := hne m hm
  have hm'0 := hne m' hm'
  set mt := ms.foldl pmul 1 with hmt_def
  set R := ((ms.erase m).map toPoly).prod
  have hmt : toPoly mt = toPoly m * R := by
    rw [hmt_def, toPoly_foldl_pmul, toPoly_one, one_mul, List.prod_map_erase toPoly hm]
  have hmt0 : mt ≠ 0 := by
    rintro h
    have : toPoly m * R = 0 := by rw [← hmt, h, toPoly_zero]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact (monic_toPoly hm0).ne_zero h1
    · obtain ⟨y, hy, hy0⟩ := List.prod_eq_zero_iff.1 h1 |> fun h => by
        rw [List.mem_map] at h; exact h
      exact (monic_toPoly (hne y (List.mem_of_mem_erase hy))).ne_zero hy0
  have hM := monic_toPoly hmt0
  have hq : toPoly (pdivmod mt m).1 = R := by
    rw [toPoly_pdivmod_fst _ hm0, hmt, mul_divByMonic_cancel_left _ (monic_toPoly hm0)]
  have hcop : IsCoprime (toPoly (pdivmod mt m).1) (toPoly m) := by
    rw [hq]
    refine isCoprime_list_prod_left fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact isCoprime_toPoly_of_irreducible_ne (hirr x (List.mem_of_mem_erase hx)) (hirr m hm)
      (fun h => by subst h; exact (hnd.mem_erase_iff.1 hx).1 rfl)
  have hinv := dvd_toPoly_pinvmod hm0 hcop
  rw [hq] at hinv
  set I := toPoly (pinvmod (pdivmod mt m).1 m)
  have hdvd : toPoly m' ∣ toPoly mt := by
    rw [hmt_def, toPoly_foldl_pmul, toPoly_one, one_mul]
    exact List.dvd_prod (List.mem_map.2 ⟨m', hm', rfl⟩)
  have hM' := monic_toPoly hm'0
  -- The column modulo `m'` is `R · I · x^b` modulo `m'`.
  have hcol : toPoly (pmod (liftCol mt m b) m') = (R * I * X ^ b) %ₘ toPoly m' := by
    unfold liftCol pmulmod
    rw [toPoly_pmod hm'0, toPoly_pmod hmt0, modByMonic_modByMonic_of_dvd hM' hdvd, toPoly_pmul,
      toPoly_pmod hmt0, toPoly_pmul, hq, toPoly_shiftLeft, toPoly_one, mul_one]
    refine Polynomial.modByMonic_eq_of_dvd_sub hM' (hdvd.trans ?_)
    obtain ⟨c, hc⟩ := Polynomial.dvd_modByMonic_sub (R * I) (toPoly mt)
    exact ⟨c * X ^ b, by linear_combination X ^ b * hc⟩
  apply toPoly_injective
  rw [hcol]
  split_ifs with h
  · subst h
    rw [toPoly_shiftLeft, toPoly_one, mul_one]
    have h2 : ∀ x : (ZMod 2)[X], x + x = 0 := fun x => CharTwo.add_self_eq_zero x
    rw [Polynomial.modByMonic_eq_of_dvd_sub hM' (p₂ := X ^ b) ?_,
      Polynomial.modByMonic_eq_self_iff hM']
    · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hM'.ne_zero, natDegree_toPoly hm0]
      exact_mod_cast hb
    · obtain ⟨c, hc⟩ := hinv
      exact ⟨c * X ^ b, by linear_combination X ^ b * hc - h2 (X ^ b)⟩
  · rw [toPoly_zero, Polynomial.modByMonic_eq_zero_iff_dvd hM']
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
    exact List.dvd_prod (List.mem_map.2 ⟨m', List.mem_erase_of_ne h |>.2 hm', rfl⟩)

/-! ## The lift check -/

/-- Column `j` of `W_CRT`, read back from its rows `wcrtRows`, is lift column `j`, when that
column fits in `λ` bits. -/
theorem Tables.crtCols_getElem! {t : Tables} (hw : t.wCrt = wcrtRows t.moduli t.lam) {j : ℕ}
    (hjn : j < t.nDelta) (hj : j < (crtLiftCols t.moduli).size)
    (hlt : (crtLiftCols t.moduli)[j]! < 2 ^ t.lam) :
    t.crtCols[j]! = (crtLiftCols t.moduli)[j]! := by
  apply Nat.eq_of_testBit_eq
  intro r
  unfold Tables.crtCols
  rw [getElem!_pos _ j (by simpa using hjn)]
  simp only [Array.getElem_map, Array.getElem_range]
  rw [testBit_foldl_setBits]
  by_cases hr : r < t.lam
  · rw [hw, wcrtRows, getElem!_pos _ r (by simpa using hr)]
    simp only [Array.getElem_map, Array.getElem_range, decide_true, Bool.true_and, hr]
    rw [testBit_foldl_setBits]
    simp [hj]
  · simp only [hr, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- **The lift check holds** for tables whose `W_CRT` is `wcrtRows` of pairwise distinct
irreducible tree moduli, whose degrees sum to the residue width `nDelta ≤ λ`. Each lift column
is `x^b` modulo its own modulus and `0` modulo the others (`pmod_liftCol`), which is the residue
vector `e_j`, and has degree below `deg M_tree = nDelta`. -/
theorem Tables.crtLiftHolds_of {t : Tables} (hw : t.wCrt = wcrtRows t.moduli t.lam)
    (hirr : ∀ m ∈ t.moduli.toList, Irreducible (toPoly m)) (hnd : t.moduli.toList.Nodup)
    (hdeg : t.moduli.foldl (fun off m => off + pdeg m) 0 = t.nDelta) (hle : t.nDelta ≤ t.lam) :
    t.crtLiftHolds = true := by
  set l := t.moduli.toList with hl
  set w : ℕ → ℕ := fun i => pdeg l[i]! with hw_def
  have hne : ∀ x ∈ l, x ≠ 0 := by
    rintro x hx rfl; have := hirr 0 hx; rw [toPoly_zero] at this; exact not_irreducible_zero this
  have hsum : bitBlockOff w l.length = t.nDelta := by
    rw [← hdeg, ← Array.foldl_toList, foldl_add_eq_bitBlockOff, Nat.zero_add]
  have hmt : Crt.mTree t.moduli = l.foldl pmul 1 := by rw [Crt.mTree, ← Array.foldl_toList]
  have hmt0 : Crt.mTree t.moduli ≠ 0 := by
    intro h
    have := (natDegree_prod_toPoly hne).1.ne_zero
    rw [← one_mul (l.map toPoly).prod, ← toPoly_one, ← toPoly_foldl_pmul, ← hmt, h,
      toPoly_zero] at this
    exact this rfl
  have hdegmt : pdeg (Crt.mTree t.moduli) = t.nDelta := by
    unfold pdeg
    rw [← natDegree_toPoly hmt0, hmt, toPoly_foldl_pmul, toPoly_one, one_mul,
      (natDegree_prod_toPoly hne).2, ← hsum, sum_map_eq_bitBlockOff]
    rfl
  have hcols := crtLiftCols_eq t.moduli
  have hsize : (crtLiftCols t.moduli).size = t.nDelta := by
    rw [hcols, List.size_toArray, length_flatMap_range, ← hsum]
  -- Column `j = off k + b` is the lift column for bit `b` of modulus `k`.
  have hcol : ∀ k < l.length, ∀ b < w k, (crtLiftCols t.moduli)[bitBlockOff w k + b]! =
      liftCol (Crt.mTree t.moduli) l[k]! b := by
    intro k hk b hb
    have := getElem?_flatMap_bitBlockOff pdeg (liftCol (Crt.mTree t.moduli)) l hk hb
    rw [hcols, getElem!_def, List.getElem?_toArray, this]
  unfold Tables.crtLiftHolds
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨by rw [hw, wcrtRows, Array.size_map, Array.size_range], hdeg⟩, fun j hj => ?_⟩
  rw [← hsum] at hj
  obtain ⟨k, hk, b, hb, rfl⟩ := exists_bitBlockOff w hj
  rw [hsum] at hj
  have hlt : liftCol (Crt.mTree t.moduli) l[k]! b < 2 ^ t.nDelta := by
    rw [← hdegmt]; exact pmulmod_lt hmt0
  rw [Tables.crtCols_getElem! hw hj (by rw [hsize]; exact hj)
    (by rw [hcol k hk b hb]; exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hle)),
    hcol k hk b hb]
  refine ⟨hlt, ?_⟩
  have hmk : l[k]! ∈ l := by rw [getElem!_pos l k hk]; exact List.getElem_mem hk
  unfold residues
  rw [residuesFrom_bitBlocks, Nat.shiftLeft_zero, ← hl]
  rw [bitBlocks_congr (G := fun i => if i = k then 1 <<< b else 0) fun i hi => ?_,
    bitBlocks_single _ hk, ← Nat.shiftLeft_add, Nat.add_comm]
  have hmi : l[i]! ∈ l := by rw [getElem!_pos l i hi]; exact List.getElem_mem hi
  rw [hmt, pmod_liftCol hirr hnd hmk hmi hb]
  congr 1
  rw [getElem!_pos l i hi, getElem!_pos l k hk, hnd.getElem_inj_iff]

end Crt

/-- **The derived tables pass the lift check**, on every parameter set: the tree moduli are
irreducible (Rabin's test, `irreducible_of_isIrreducible`), pairwise distinct and of total
degree `λ - w_grind` (`treeModuliK_facts`), so `Tables.crtLiftHolds_of` applies. -/
theorem ParamSet.crtLiftHolds_tables {p : ParamSet} {t : Crt.Tables} (h : p.tables = some t) :
    t.crtLiftHolds = true := by
  unfold ParamSet.tables at h
  obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hcount, hnd, hsum⟩ := Crt.treeModuliK_facts s (List.mem_of_find?_eq_some hs)
  unfold Crt.deriveTables Crt.deriveTablesWith at ht
  simp only at ht
  split at ht
  · exact absurd ht (by simp)
  · obtain rfl := Option.some.inj ht
    have hmod := Crt.treeModuli_eq_treeModuliK hcount
    refine Crt.Tables.crtLiftHolds_of rfl (fun m hm => ?_) ?_ ?_ (Nat.sub_le _ _)
    · exact Crt.irreducible_of_isIrreducible
        (Crt.isIrreducible_of_mem_treeModuli (Array.mem_toList_iff.1 hm))
    · simpa [hmod] using hnd
    · simp only
      rw [hmod, List.foldl_toArray', foldl_add_eq_bitBlockOff, Nat.zero_add, ← hsum,
        sum_map_eq_bitBlockOff]
      rfl

end FAEST
