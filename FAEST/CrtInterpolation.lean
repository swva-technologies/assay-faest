/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtPlaceAlgs
public import FAEST.CrtTowers.Six
public import FAEST.CrtTowers.Eight0
public import FAEST.CrtTowers.Eight5
public import FAEST.CrtTowers.Eight10
public import FAEST.CrtTowers.Eight15
public import FAEST.CrtTowers.Eight20
public import FAEST.CrtTowers.Eight25
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# Tower cores and CRT injectivity

The tower cores (`towerCoreAlg`) of degree 6 and 8 multiply modulo their irreducible: the kernel
checks of `FAEST.CrtTowers` cover every irreducible of those degrees. A number below the
product's degree whose residues vanish at every place is zero.

## Main results

* `FAEST.Crt.towerCore_correct` — each tower core multiplies basis elements modulo its
  irreducible.
* `FAEST.Crt.residue_eq_zero` — the residue rows of a place vanish exactly on multiples of its
  modulus.
* `FAEST.Crt.eq_zero_of_residues` — CRT injectivity: residues vanishing modulo the tree moduli
  and every picked place force zero.
-/

@[expose] public section

namespace FAEST.Crt
open Assay Polynomial

/-- What the kernel check establishes for one tower core: its output count, that its outputs
name only its gates, and its products of basis monomials. -/
def TowerCoreOk (q : ℕ) : Prop :=
  (towerCoreAlg q).outputs.size = pdeg q ∧
    (∀ o ∈ (towerCoreAlg q).outputs, o < 2 ^ (towerCoreAlg q).gates.size) ∧
    ∀ i < pdeg q, ∀ j < pdeg q,
      (towerCoreAlg q).eval (2 ^ i) (2 ^ j) = pmulmod (2 ^ i) (2 ^ j) q

/-- A tower core passes `TowerCoreOk` once the check passes for it on the literal `b` that its
degree's fixed part `towerBase (pdeg q / 2)` equals. -/
theorem towerCoreOk_of_check {b : TowerBase} {q : ℕ} (hb : towerBase (pdeg q / 2) = b)
    (h : towerCheck b [q] = true) : TowerCoreOk q := by
  unfold towerCheck at h
  unfold TowerCoreOk towerCoreAlg
  rw [hb]
  simp only [List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, h3⟩

/-- Every tower core of degree 6 or 8 passes its check (`CrtTowers`). -/
theorem towerCoreOk_of_mem (q : ℕ) (hd : pdeg q = 6 ∨ pdeg q = 8)
    (hmem : q ∈ irreduciblesOfDegree (pdeg q)) : TowerCoreOk q := by
  rw [← irreduciblesOfDegreeK_eq] at hmem
  rcases hd with h | h <;> rw [h] at hmem
  · have hb : towerBase (pdeg q / 2) = towerBaseThree := by rw [h]; exact towerBase_three
    rw [irreduciblesOfDegreeK_six] at hmem
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [towerCoreOk_of_check hb towerCheck_67, towerCoreOk_of_check hb towerCheck_73,
      towerCoreOk_of_check hb towerCheck_87, towerCoreOk_of_check hb towerCheck_91,
      towerCoreOk_of_check hb towerCheck_97, towerCoreOk_of_check hb towerCheck_103,
      towerCoreOk_of_check hb towerCheck_109, towerCoreOk_of_check hb towerCheck_115,
      towerCoreOk_of_check hb towerCheck_117]
  · have hb : towerBase (pdeg q / 2) = towerBaseFour := by rw [h]; exact towerBase_four
    rw [irreduciblesOfDegreeK_eight] at hmem
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    exacts [towerCoreOk_of_check hb towerCheck_283, towerCoreOk_of_check hb towerCheck_285,
      towerCoreOk_of_check hb towerCheck_299, towerCoreOk_of_check hb towerCheck_301,
      towerCoreOk_of_check hb towerCheck_313, towerCoreOk_of_check hb towerCheck_319,
      towerCoreOk_of_check hb towerCheck_333, towerCoreOk_of_check hb towerCheck_351,
      towerCoreOk_of_check hb towerCheck_355, towerCoreOk_of_check hb towerCheck_357,
      towerCoreOk_of_check hb towerCheck_361, towerCoreOk_of_check hb towerCheck_369,
      towerCoreOk_of_check hb towerCheck_375, towerCoreOk_of_check hb towerCheck_379,
      towerCoreOk_of_check hb towerCheck_391, towerCoreOk_of_check hb towerCheck_395,
      towerCoreOk_of_check hb towerCheck_397, towerCoreOk_of_check hb towerCheck_415,
      towerCoreOk_of_check hb towerCheck_419, towerCoreOk_of_check hb towerCheck_425,
      towerCoreOk_of_check hb towerCheck_433, towerCoreOk_of_check hb towerCheck_445,
      towerCoreOk_of_check hb towerCheck_451, towerCoreOk_of_check hb towerCheck_463,
      towerCoreOk_of_check hb towerCheck_471, towerCoreOk_of_check hb towerCheck_477,
      towerCoreOk_of_check hb towerCheck_487, towerCoreOk_of_check hb towerCheck_499,
      towerCoreOk_of_check hb towerCheck_501, towerCoreOk_of_check hb towerCheck_505]

/-- A tower core multiplies basis elements modulo its irreducible. -/
theorem towerCore_correct (q : ℕ) (hd : pdeg q = 6 ∨ pdeg q = 8)
    (hmem : q ∈ irreduciblesOfDegree (pdeg q)) : ∀ i < pdeg q, ∀ j < pdeg q,
    (towerCoreAlg q).eval (2 ^ i) (2 ^ j) = pmulmod (2 ^ i) (2 ^ j) q :=
  (towerCoreOk_of_mem q hd hmem).2.2

/-- The modulus of a pick: `poly ^ e`, and `1` at infinity. -/
def pickModulus (pk : Pick) : ℕ :=
  match pk.kind with
  | .inf => 1
  | _ => ppow pk.poly pk.e

/-- The order of a pick at infinity: `e` at infinity, `0` elsewhere. -/
def pickInfOrder (pk : Pick) : ℕ :=
  match pk.kind with
  | .inf => pk.e
  | _ => 0

/-- Applying rows gives zero exactly when every row has even parity on the input. -/
theorem applyRows_eq_zero_iff (rows : Array ℕ) (c : ℕ) :
    applyRows rows c = 0 ↔ ∀ i < rows.size, parity (rows[i]! &&& c) = false := by
  constructor
  · intro h i hi
    have := congrArg (Nat.testBit · i) h
    simpa [testBit_applyRows, hi] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_applyRows, Nat.zero_testBit]
    by_cases hi : i < rows.size
    · have := h i hi
      rw [getElem!_pos rows i hi] at this
      simp [hi, this]
    · simp [hi]

/-- An input whose residue rows vanish is divisible by the modulus. -/
theorem dvd_of_applyRows_reductionRows_eq_zero {q n c : ℕ} (hq : 2 ≤ q) (hc : c < 2 ^ n)
    (h : applyRows (reductionRows q n) c = 0) : toPoly q ∣ toPoly c := by
  rw [applyRows_reductionRows hq hc] at h
  have hq0 : q ≠ 0 := by omega
  have := congrArg toPoly h
  rw [toPoly_pmod hq0, toPoly_zero] at this
  exact (modByMonic_eq_zero_iff_dvd (monic_toPoly hq0)).1 this


/-- The first power of a polynomial is itself. -/
theorem ppow_one (p : ℕ) : ppow p 1 = p :=
  toPoly_injective (by rw [toPoly_ppow, pow_one])

/-- A pick's residue rows vanish on `c` only if its modulus divides `c` and, at infinity, the
top coefficients of `c` vanish. -/
theorem residue_eq_zero {pk : Pick} {na nb c : ℕ} (hpk : PickOk pk na nb)
    (hc : c < 2 ^ (na + nb - 1))
    (h : applyRows (placeAlg (buildAlgs placeBound) pk na nb).2 c = 0) :
    toPoly (pickModulus pk) ∣ toPoly c ∧ c < 2 ^ (na + nb - 1 - pickInfOrder pk) := by
  obtain ⟨kind, poly, e⟩ := pk
  obtain ⟨he1, hk⟩ := hpk
  dsimp only at he1
  cases kind with
  | inf =>
    obtain ⟨he, hea, heb⟩ := hk
    refine ⟨by simp [pickModulus, toPoly_one], ?_⟩
    simp only [pickInfOrder]
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hin : i < na + nb - 1
    · have := congrArg (Nat.testBit · (na + nb - 1 - 1 - i)) h
      simp only [placeAlg, testBit_applyRows_rev, Nat.zero_testBit] at this
      rw [show na + nb - 1 - 1 - (na + nb - 1 - 1 - i) = i by omega] at this
      simpa [show na + nb - 1 - 1 - i < e by omega] using this
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
  | lin =>
    obtain ⟨he, hp | hp⟩ := hk <;> subst hp <;> simp only [pickInfOrder, Nat.sub_zero]
    · refine ⟨?_, hc⟩
      simp only [placeAlg] at h
      have hq : 2 ≤ ppow 2 e := by
        rw [ppow_two]; calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he1
      exact dvd_of_applyRows_reductionRows_eq_zero hq hc h
    · refine ⟨?_, hc⟩
      simp only [placeAlg, show (0b11 : ℕ) ≠ 0b10 by decide, ite_false] at h
      have hdeg := pdeg_ppow_three e
      have hq2 : 2 ≤ ppow 3 e := two_le_of_pdeg_pos (by omega)
      rw [applyRows_combine _ _ (size_pascalRows e).symm] at h
      have hr : applyRows (reductionRows (ppow 3 e) (na + nb - 1)) c < 2 ^ e := by
        have := applyRows_lt (reductionRows (ppow 3 e) (na + nb - 1)) c
        rwa [size_reductionRows hq2, hdeg] at this
      have h0 := congrArg toPoly h
      rw [toPoly_applyRows_pascal he1 he hr, toPoly_zero] at h0
      have h1 := eq_zero_of_comp_X_add_one h0
      rw [← toPoly_zero] at h1
      exact dvd_of_applyRows_reductionRows_eq_zero hq2 hc (toPoly_injective h1)
  | irr =>
    obtain ⟨hmem, hde⟩ := hk
    dsimp only at hmem hde
    simp only [pickInfOrder, Nat.sub_zero, pickModulus]
    refine ⟨?_, hc⟩
    have hq := (mem_irreduciblesOfDegree.1 hmem)
    have hp0 : poly ≠ 0 := by have := Nat.one_le_two_pow (n := pdeg poly); omega
    have hd1 : 1 ≤ pdeg poly := by
      by_contra h
      have h0 : pdeg poly = 0 := by omega
      rw [h0] at hq
      obtain rfl : poly = 1 := by omega
      exact absurd hq.2.2 (by decide)
    simp only [placeAlg] at h
    split at h
    · rename_i huse
      have hd : pdeg poly = 6 ∨ pdeg poly = 8 := by
        unfold towerCost at huse
        split_ifs at huse with h6 h8 <;> simp_all
      have he : e = 1 := by
        unfold placeBound at hde; rcases hd with h | h <;> rw [h] at hde <;> omega
      subst he
      rw [ppow_one] at h ⊢
      split_ifs at h <;> exact dvd_of_applyRows_reductionRows_eq_zero (two_le_of_pdeg_pos hd1) hc h
    · have hdeg := pdeg_ppow (e := e) hp0
      exact dvd_of_applyRows_reductionRows_eq_zero
        (two_le_of_pdeg_pos (by rw [hdeg]; nlinarith)) hc h

/-- `pdeg` is the degree of the polynomial a number stands for. -/
theorem pdeg_eq_natDegree (q : ℕ) : pdeg q = (toPoly q).natDegree := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [pdeg, toPoly_zero]
  · rw [natDegree_toPoly hq.ne', pdeg]

/-- Powers of a nonzero polynomial are nonzero. -/
theorem ppow_ne_zero {p : ℕ} (hp : p ≠ 0) (e : ℕ) : ppow p e ≠ 0 := by
  intro h
  have hP : toPoly p ≠ 0 := fun h' => hp (toPoly_injective (by rw [h', toPoly_zero]))
  have := congrArg toPoly h
  rw [toPoly_ppow, toPoly_zero] at this
  exact pow_ne_zero _ hP this

/-- The modulus of a valid place is nonzero. -/
theorem pickModulus_ne_zero {pk : Pick} {na nb : ℕ} (hpk : PickOk pk na nb) :
    pickModulus pk ≠ 0 := by
  obtain ⟨kind, poly, e⟩ := pk
  obtain ⟨-, hk⟩ := hpk
  cases kind with
  | inf => simp [pickModulus]
  | lin =>
    obtain ⟨-, hp | hp⟩ := hk <;> dsimp only at hp <;> subst hp <;> exact ppow_ne_zero (by simp) e
  | irr =>
    obtain ⟨hmem, -⟩ := hk
    have := (mem_irreduciblesOfDegree.1 hmem).1
    exact ppow_ne_zero (by have := Nat.one_le_two_pow (n := pdeg poly); dsimp only at *; omega) e

/-- **Residues determine the product**: if the tree moduli and the picks' moduli are pairwise
coprime, at most one pick is at infinity, and their degrees cover the `na + nb - 1`
coefficients, then a product whose residues all vanish is zero. -/
theorem eq_zero_of_residues {ms : List ℕ} {picks : List Pick} {na nb c : ℕ}
    (hms : ∀ m ∈ ms, 2 ≤ m) (hpk : ∀ pk ∈ picks, PickOk pk na nb)
    (hco : ((ms ++ picks.map pickModulus).map toPoly).Pairwise IsCoprime)
    (hinf : ((picks.map pickInfOrder).filter (· ≠ 0)).length ≤ 1)
    (hdeg : na + nb - 1 ≤ ((ms ++ picks.map pickModulus).map pdeg).sum +
      (picks.map pickInfOrder).sum)
    (hc : c < 2 ^ (na + nb - 1))
    (htree : ∀ m ∈ ms, applyRows (reductionRows m (na + nb - 1)) c = 0)
    (hres : ∀ pk ∈ picks, applyRows (placeAlg (buildAlgs placeBound) pk na nb).2 c = 0) :
    c = 0 := by
  -- Every modulus divides `c`, so their product does; it has larger degree than `c`.
  have hdvd : ((ms ++ picks.map pickModulus).map toPoly).prod ∣ toPoly c := by
    apply list_prod_dvd_of_pairwise _ hco
    intro x hx
    simp only [List.map_append, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨m, hm, rfl⟩ | ⟨_, ⟨pk, hpk', rfl⟩, rfl⟩
    · exact dvd_of_applyRows_reductionRows_eq_zero (hms m hm) hc (htree m hm)
    · exact (residue_eq_zero (hpk pk hpk') hc (hres pk hpk')).1
  have hne : ∀ x ∈ ms ++ picks.map pickModulus, x ≠ 0 := by
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with hm | ⟨pk, hpk', rfl⟩
    · have := hms x hm; omega
    · exact pickModulus_ne_zero (hpk pk hpk')
  have hcI : c < 2 ^ (na + nb - 1 - (picks.map pickInfOrder).sum) := by
    rcases sum_eq_zero_or_mem_of_filter_length_le_one _ hinf with h0 | hmem
    · rw [h0, Nat.sub_zero]; exact hc
    · obtain ⟨pk, hpk', heq⟩ := List.mem_map.1 hmem
      rw [← heq]
      exact (residue_eq_zero (hpk pk hpk') hc (hres pk hpk')).2
  by_contra hc0
  have hC : toPoly c ≠ 0 := fun h => hc0 (toPoly_injective (by rw [h, toPoly_zero]))
  have h1 := natDegree_le_of_dvd hdvd hC
  rw [(natDegree_prod_toPoly hne).2, show List.map Nat.log2 _ = List.map pdeg _ from rfl] at h1
  have h2 := natDegree_toPoly_le hcI
  have hpos : 0 < na + nb - 1 - (picks.map pickInfOrder).sum := by
    by_contra h0
    rw [show na + nb - 1 - (picks.map pickInfOrder).sum = 0 by omega, pow_zero] at hcI
    omega
  omega
end FAEST.Crt
