/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtPrune
public import FAEST.CrtLiftColumns
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The derived CRT tables compute the product of `F_{2^λ}`

The basis identity, proved for every derived table set: `Tables.mul u Δ'` is `u · Δ` reduced
modulo the field polynomial, with `Δ = W_CRT · Δ'`. Also the derived tree moduli's shape: one
per small tree, of the tree's depth.

## Main results

* `FAEST.Crt.deriveTables_mul` — the identity on the derived tables of every table set.
* `FAEST.elem_tables_mul` — the identity in `F_{2^λ}` for every parameter set.
* `FAEST.tables_moduli_shape` — the tree moduli's count and degrees.
-/

@[expose] public section

namespace FAEST.Crt
open Assay

/-- Each tree modulus is an irreducible of one of the specified degrees. -/
theorem mem_treeModuli {spec : List (ℕ × ℕ)} {m : ℕ} (h : m ∈ treeModuli spec) :
    ∃ dc ∈ spec, m ∈ irreduciblesOfDegree dc.1 := by
  unfold treeModuli at h
  suffices hs : ∀ (spec : List (ℕ × ℕ)) (acc : Array ℕ),
      ∀ m ∈ spec.foldl (fun acc (d, c) => acc ++ (irreduciblesOfDegree d).extract 0 c) acc,
        m ∈ acc ∨ ∃ dc ∈ spec, m ∈ irreduciblesOfDegree dc.1 by
    simpa using hs spec #[] m h
  intro spec
  induction spec with
  | nil => exact fun acc m hm => Or.inl hm
  | cons dc spec ih =>
    intro acc m hm
    rw [List.foldl_cons] at hm
    rcases ih _ m hm with hm | ⟨dc', hdc', hm⟩
    · rcases Array.mem_append.1 hm with hm | hm
      · exact Or.inl hm
      · refine Or.inr ⟨dc, List.mem_cons_self, ?_⟩
        rw [← Array.mem_toList_iff, Array.toList_extract] at hm
        rw [← Array.mem_toList_iff]
        exact List.mem_of_mem_drop (List.mem_of_mem_take hm)
    · exact Or.inr ⟨dc', List.mem_cons_of_mem _ hdc', hm⟩

/-- The tree depths are at least 2, and the residue width holds the largest place. -/
theorem tableSpecs_dims : ∀ s ∈ tableSpecs,
    (∀ dc ∈ treeSpec s.lam s.tau s.wgrind, 2 ≤ dc.1) ∧ placeBound ≤ s.lam - s.wgrind := by
  decide

/-- The irreducibles of a degree are listed without repeats. -/
theorem nodup_irreduciblesOfDegree (d : ℕ) : (irreduciblesOfDegree d).toList.Nodup := by
  unfold irreduciblesOfDegree
  rw [Array.toList_filter]
  refine List.Nodup.filter _ ?_
  exact (List.nodup_range).map (fun a b h => by omega)

open Polynomial in
/-- The lift columns: one per residue bit, each of degree below that of the tree product. -/
theorem crtLiftCols_facts {moduli : Array ℕ} (hirr : ∀ m ∈ moduli.toList, Irreducible (toPoly m)) :
    (crtLiftCols moduli).size = moduli.foldl (fun o m => o + pdeg m) 0 ∧
      ∀ c ∈ crtLiftCols moduli, c < 2 ^ moduli.foldl (fun o m => o + pdeg m) 0 := by
  set l := moduli.toList with hl
  have hne : ∀ x ∈ l, x ≠ 0 := by
    rintro x hx rfl; have := hirr 0 hx; rw [toPoly_zero] at this; exact not_irreducible_zero this
  have hsum : moduli.foldl (fun o m => o + pdeg m) 0 = (l.map pdeg).sum := by
    rw [← Array.foldl_toList, foldl_add_eq_bitBlockOff, Nat.zero_add, sum_map_eq_bitBlockOff]
  have hmt : mTree moduli = l.foldl pmul 1 := by rw [mTree, ← Array.foldl_toList]
  have hmt0 : mTree moduli ≠ 0 := by
    intro h
    have := (natDegree_prod_toPoly hne).1.ne_zero
    rw [← one_mul (l.map toPoly).prod, ← toPoly_one, ← toPoly_foldl_pmul, ← hmt, h,
      toPoly_zero] at this
    exact this rfl
  have hdegmt : pdeg (mTree moduli) = (l.map pdeg).sum := by
    unfold pdeg
    rw [← natDegree_toPoly hmt0, hmt, toPoly_foldl_pmul, toPoly_one, one_mul,
      (natDegree_prod_toPoly hne).2]
  rw [hsum]
  refine ⟨?_, fun c hc => ?_⟩
  · rw [crtLiftCols_eq, List.size_toArray, List.length_flatMap]
    simp [hl]
  · rw [crtLiftCols_eq] at hc
    simp only [List.mem_toArray, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨m, -, b, -, rfl⟩ := hc
    rw [← hdegmt]
    exact pmulmod_lt hmt0

/-- The `G` form of a gate on `Δ'`: the gate's form `fb` read through the columns. -/
theorem parity_gForm (cols : Array ℕ) {n : ℕ} (hn : cols.size = n) (fb d : ℕ) :
    parity ((List.range n).foldl (fun acc j => if parity (fb &&& cols[j]!) then acc ||| (1 <<< j)
      else acc) 0 &&& d) = parity (fb &&& combine d cols) := by
  have : (List.range n).foldl (fun acc j => if parity (fb &&& cols[j]!) then acc ||| (1 <<< j)
      else acc) 0 = applyRows cols fb := by
    unfold applyRows
    rw [hn]
    congr 1
    funext acc j
    rw [Nat.and_comm]
  rw [this, Nat.and_comm, ← parity_combine_and, Nat.and_comm]

/-- The tables' gate mask, before pruning, is the assembled algorithm's gate values on `u` and
the lift of `Δ'`. -/
theorem gateMaskOf_assembled (G : Array (ℕ × ℕ)) (cols : Array ℕ) {n : ℕ} (hn : cols.size = n)
    (na nb : ℕ) (outs : Array ℕ) (u d : ℕ) :
    gateMaskOf (G.map (·.1)) (G.map fun (_, fb) => (List.range n).foldl
      (fun acc j => if parity (fb &&& cols[j]!) then acc ||| (1 <<< j) else acc) 0) u d =
      (⟨na, nb, G, outs⟩ : Alg).gateValues u (combine d cols) := by
  unfold gateMaskOf Alg.gateValues
  rw [Array.size_map]
  apply List.foldl_ext
  intro gm i hi
  rw [List.mem_range] at hi
  rw [getElem!_pos (G.map (·.1)) i (by simpa using hi), getElem!_pos _ i (by simpa using hi),
    getElem!_pos G i hi, Array.getElem_map, Array.getElem_map, parity_gForm cols hn]

/-- Rows that agree on the first `n` indices combine the same under masks below `2^n`. -/
theorem combine_congr {rows rows' : Array ℕ} {n d : ℕ} (hd : d < 2 ^ n)
    (h : ∀ j < n, rows[j]! = rows'[j]!) : combine d rows = combine d rows' := by
  unfold combine
  apply List.foldl_ext
  intro acc j hj
  rw [h j (lt_of_testBit_of_lt_two_pow hd ((mem_bits d j).1 hj))]

/-- The search pools have distinct degrees. -/
theorem nodup_map_fst_pools (moduli : Array ℕ) :
    (((List.range (placeBound + 1)).filterMap fun d =>
      if 2 ≤ d then some (d, (irreduciblesOfDegree d).filter (!moduli.contains ·)) else none).map
        (·.1)).Nodup := by
  rw [List.map_filterMap]
  refine List.Nodup.filterMap ?_ List.nodup_range
  intro a a' b hb hb'
  split_ifs at hb hb' <;> simp_all

/-- Every search pool holds irreducibles of its degree that are not tree moduli. -/
theorem poolGood_pools {moduli : Array ℕ} {p : ℕ × Array ℕ}
    (hp : p ∈ (List.range (placeBound + 1)).filterMap fun d =>
      if 2 ≤ d then some (d, (irreduciblesOfDegree d).filter (!moduli.contains ·)) else none) :
    PoolGood moduli p := by
  rw [List.mem_filterMap] at hp
  obtain ⟨d, hd, hdp⟩ := hp
  rw [List.mem_range] at hd
  split_ifs at hdp with h2
  obtain rfl := Option.some.inj hdp
  refine ⟨h2, by omega, ?_, fun q hq => ?_⟩
  · rw [Array.toList_filter]; exact (nodup_irreduciblesOfDegree d).filter _
  · rw [Array.mem_filter] at hq
    refine ⟨hq.1, fun hm => ?_⟩
    have := hq.2
    simp [hm] at this

/-- The field modulus of each table set has degree `λ`. A kernel computation. -/
theorem fieldModulus_facts : ∀ s ∈ tableSpecs,
    (fieldModulus s.lam).testBit s.lam = true ∧ fieldModulus s.lam < 2 * 2 ^ s.lam := by
  decide

/-- **The derived tables multiply in `F_{2^λ}`**: on every table set, `Tables.mul u Δ'` is the
remainder of `u · (W_CRT Δ')` modulo the field polynomial, for `u` below `2^λ` and `Δ'` below
`2^(λ - w_grind)`. -/
theorem deriveTables_mul {s : TableSpec} (hs : s ∈ tableSpecs) {t : Tables}
    (ht : deriveTables s = some t) {u d : ℕ} (hu : u < 2 ^ t.lam) (hd : d < 2 ^ t.nDelta) :
    t.mul u d = pmod (pmul u (combine d t.crtCols)) (fieldModulus t.lam) := by
  unfold deriveTables deriveTablesWith at ht
  simp only at ht
  split at ht
  · exact absurd ht (by simp)
  rename_i c picks hcs
  rcases hB : buildTables (buildAlgs placeBound) s.lam s.wgrind (fieldModulus s.lam)
    (treeModuli (treeSpec s.lam s.tau s.wgrind)) picks with ⟨f0, g0, wt, wg0⟩
  rcases hP : prune f0 g0 wg0 with ⟨f, g, wg⟩
  simp only [hB, hP] at ht
  obtain rfl := Option.some.inj ht
  simp only at hu hd ⊢
  set moduli := treeModuli (treeSpec s.lam s.tau s.wgrind) with hmoduli
  set n2 := s.lam + (s.lam - s.wgrind) - 1
  -- The tree moduli: irreducible, distinct, of degree at least 2, degrees summing to `λ - w`.
  obtain ⟨hcount, hnd, hsum⟩ := treeModuliK_facts s hs
  obtain ⟨hdeg2s, hbound⟩ := tableSpecs_dims s hs
  have hmod := treeModuli_eq_treeModuliK hcount
  have hirr : ∀ m ∈ moduli, Irreducible (toPoly m) := fun m hm =>
    irreducible_of_isIrreducible (isIrreducible_of_mem_treeModuli hm)
  have hdeg2 : ∀ m ∈ moduli, 2 ≤ pdeg m := fun m hm => by
    obtain ⟨dc, hdc, hm⟩ := mem_treeModuli hm
    rw [pdeg_of_mem_irreduciblesOfDegree hm]; exact hdeg2s dc hdc
  have hms : ∀ m ∈ moduli, 2 ≤ m := fun m hm => two_le_of_pdeg_pos (by have := hdeg2 m hm; omega)
  have hnd' : moduli.toList.Nodup := by rw [hmoduli, hmod]; simpa using hnd
  have hsum' : (moduli.toList.map pdeg).sum = s.lam - s.wgrind := by
    rw [hmoduli, hmod]; simpa using hsum
  have hnt : moduli.foldl (fun o m => o + pdeg m) 0 = s.lam - s.wgrind := by
    rw [← Array.foldl_toList, foldl_add_eq_bitBlockOff, Nat.zero_add, ← sum_map_eq_bitBlockOff,
      hsum']
  -- The search's picks.
  obtain ⟨hgood, hkeys, hcover⟩ := crtSearch_spec (na := s.lam) (nb := s.lam - s.wgrind)
    (by omega) hbound (nodup_map_fst_pools moduli) (fun _ h => poolGood_pools h) hcs
  have hinj := rowsInjective_assembled (w := s.wgrind) hirr hdeg2 hnd' hgood hkeys hsum' hcover
  -- The field polynomial.
  obtain ⟨hpbit, hplt⟩ := fieldModulus_facts s hs
  have hp0 : fieldModulus s.lam ≠ 0 := by rintro h; rw [h] at hpbit; simp at hpbit
  have hpdeg : pdeg (fieldModulus s.lam) = s.lam := by
    unfold pdeg
    rw [Nat.log2_eq_iff hp0]
    exact ⟨Nat.ge_two_pow_of_testBit hpbit, by rw [pow_succ]; omega⟩
  have hlam10 : 10 ≤ s.lam - s.wgrind := hbound
  have hp2 : 2 ≤ fieldModulus s.lam := two_le_of_pdeg_pos (by rw [hpdeg]; omega)
  -- The lift columns.
  obtain ⟨hcsize, hclt⟩ := crtLiftCols_facts (moduli := moduli) (fun m hm => hirr m (by simpa using
      hm))
  rw [hnt] at hcsize hclt
  -- `Δ = W_CRT Δ'` is the combination of the lift columns.
  have hcols : combine d (Tables.crtCols ⟨s.lam, s.lam - s.wgrind, f, g, wt, wg,
      wcrtRows moduli s.lam, moduli, mTree moduli⟩) = combine d (crtLiftCols moduli) := by
    refine combine_congr hd fun j hj => ?_
    have hjs : j < (crtLiftCols moduli).size := by rw [hcsize]; exact hj
    refine Tables.crtCols_getElem! rfl hj hjs (lt_of_lt_of_le ?_
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le s.lam s.wgrind)))
    rw [getElem!_pos _ j hjs]
    exact hclt _ (Array.getElem_mem hjs)
  have hb : combine d (crtLiftCols moduli) < 2 ^ (s.lam - s.wgrind) :=
    combine_lt_two_pow _ _ hclt
  obtain ⟨hf0, hg0, -, -, -⟩ := buildTables_spec (buildAlgs placeBound) s.lam s.wgrind
    (fieldModulus s.lam) moduli picks
  rw [hB] at hf0 hg0
  simp only at hf0 hg0
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Tables.mul_eq, Tables.testBit_recombine, hcols]
  simp only
  by_cases hr : r < s.lam
  · have key := buildTables_testBit (w := s.wgrind) hms (fun pk h => (hgood pk h).1) hinj hp2
      (by omega) hu hb hr
    rw [hB] at key
    simp only at key
    rw [decide_eq_true hr, Bool.true_and, key, (treeVec_eq_treeProd
      (fun m hm => by have := hms m hm; omega) _ _).1, treeProd_eq_residuesFrom _ _ _
      (fun m hm => by have := hms m (by simpa using hm); omega)]
    have hgm := parity_prune f0 g0 wg0 u d r
    rw [hP] at hgm
    simp only at hgm
    rw [show Tables.gateMask ⟨s.lam, s.lam - s.wgrind, f, g, wt, wg, wcrtRows moduli s.lam,
      moduli, mTree moduli⟩ u d = gateMaskOf f g u d from rfl, hgm, hf0, hg0,
      gateMaskOf_assembled _ _ hcsize]
    unfold residues
    cases parity (wt[r]! &&& residuesFrom moduli.toList 0 _) <;> cases parity (wg0[r]! &&& _) <;>
        rfl
  · rw [decide_eq_false hr, Bool.false_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le (pmod_lt hp0)
      (Nat.pow_le_pow_right (by omega) (by rw [hpdeg]; omega)))]

/-- The remainder of a product modulo the field polynomial is the product in the field. -/
theorem elem_pmod_pmul (F : BinaryField) (h0 : F.modulusNat ≠ 0) (a b : ℕ) :
    F.elem (pmod (pmul a b) F.modulusNat) = F.elem a * F.elem b := by
  rw [BinaryField.elem, toPoly_pmod h0, BinaryField.toPoly_modulusNat, F.mk_modByMonic,
    toPoly_pmul, map_mul]
  rfl

end FAEST.Crt

namespace FAEST

/-- **The CRT tables compute the product of `F_{2^λ}`**: for `u` below `2^λ` and `Δ'` below
`2^(λ - w_grind)`, `Tables.mul u Δ'` is `u · Δ` with `Δ = W_CRT · Δ'`, on the tables derived
for every parameter set (`Crt.deriveTables_mul`). -/
theorem elem_tables_mul {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) {u d : ℕ} (hu : u < 2 ^ p.lambda)
    (hd : d < 2 ^ (p.lambda - p.wGrind)) :
    p.field.elem (t.mul u d) = p.field.elem u * p.field.elem (matMulTbl t.wCrt d p.lambda) := by
  obtain ⟨hlam, hnd⟩ := tables_dims htab
  obtain ⟨hmod, -, hbit, -⟩ := field_modulusNat p hp
  have h0 : p.field.modulusNat ≠ 0 := by rw [hmod]; rintro h; rw [h] at hbit; simp at hbit
  unfold ParamSet.tables at htab
  obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.1 htab
  rw [← hnd] at hd
  rw [← hlam] at hu ⊢
  rw [Crt.deriveTables_mul (List.mem_of_find?_eq_some hs) ht hu hd, t.combine_crtCols hd, hlam,
    ← hmod, Crt.elem_pmod_pmul _ h0]

/-- The tree moduli of every parameter set, from the first candidates: one per small tree, of
the tree's depth. A kernel computation. -/
theorem treeModuliK_shape : ∀ p ∈ allParamSets,
    (Crt.treeModuliK (Crt.treeSpec p.lambda p.tau p.wGrind)).length = p.tau ∧
      ∀ k < p.tau, Crt.pdeg (Crt.treeModuliK (Crt.treeSpec p.lambda p.tau p.wGrind))[k]! =
        p.depth k := by
  decide +kernel

/-- **The derived tables' tree moduli**: one per small tree, of the tree's depth. -/
theorem tables_moduli_shape {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) :
    t.moduli.size = p.tau ∧ ∀ k < p.tau, Crt.pdeg t.moduli[k]! = p.depth k := by
  unfold ParamSet.tables at htab
  obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.1 htab
  have hfind := List.find?_some hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hfind
  obtain ⟨⟨hl, ht'⟩, hw⟩ := hfind
  have hmod : t.moduli = Crt.treeModuli (Crt.treeSpec s.lam s.tau s.wgrind) := by
    unfold Crt.deriveTables Crt.deriveTablesWith at ht
    simp only at ht
    split at ht
    · exact absurd ht (by simp)
    · obtain rfl := Option.some.inj ht; rfl
  rw [hmod, Crt.treeModuli_eq_treeModuliK
    (Crt.treeModuliK_facts s (List.mem_of_find?_eq_some hs)).1, hl, ht', hw]
  obtain ⟨hlen, hdeg⟩ := treeModuliK_shape p hp
  refine ⟨by simpa using hlen, fun k hk => ?_⟩
  rw [← hdeg k hk]
  simp [hlen ▸ hk]

end FAEST
