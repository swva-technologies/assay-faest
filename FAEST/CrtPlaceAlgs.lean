/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/
module

public import FAEST.CrtSmallAlgs
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The residue algorithms at the places

`placeAlg` computes the residue of a product at one place of the CRT multiplication: the top
coefficients (infinity), the remainder modulo `x^e` or `(x + 1)^e` (the latter in the basis of
powers of `x + 1`), or the remainder modulo a power of an irreducible polynomial, by a short or
full product on the reduced inputs or, for degree 6 and 8, by an `F₄` tower. This file proves
each of them correct, given the small product algorithms (`FAEST.CrtSmallAlgs`) and, for the
towers, their cores on basis pairs.

## Main results

* `FAEST.Crt.eval_inf`, `FAEST.Crt.eval_linX`, `FAEST.Crt.eval_linXPlusOne`,
  `FAEST.Crt.eval_fullResidue`, `FAEST.Crt.eval_towerPlaceAlg` — the residue algorithms of each
  kind compute their residue maps on the product.
* `FAEST.Crt.eval_placeAlg` — for a pick that satisfies `PickOk`, `placeAlg` computes its residue
  rows applied to the product.
-/

@[expose] public section

namespace FAEST.Crt
open Assay Polynomial

/-- A product of inputs below `2^na` and `2^nb` is below `2^(na + nb - 1)`. -/
theorem pmul_lt {a b na nb : ℕ} (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    pmul a b < 2 ^ (na + nb - 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have : pmul 0 b = 0 := toPoly_injective (by rw [toPoly_pmul, toPoly_zero, zero_mul])
    rw [this]; positivity
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have : pmul a 0 = 0 := toPoly_injective (by rw [toPoly_pmul, toPoly_zero, mul_zero])
    rw [this]; positivity
  rw [lt_two_pow_iff_degree_lt, toPoly_pmul]
  have hA := natDegree_toPoly ha0.ne'
  have hB := natDegree_toPoly hb0.ne'
  have ha' := (Nat.log2_lt ha0.ne').2 ha
  have hb' := (Nat.log2_lt hb0.ne').2 hb
  refine lt_of_le_of_lt degree_le_natDegree ?_
  have := natDegree_mul_le (p := toPoly a) (q := toPoly b)
  exact_mod_cast (show (toPoly a * toPoly b).natDegree < na + nb - 1 by omega)

/-- Combining an algorithm's outputs by rows applies the rows to its value. -/
theorem eval_mapOutputs (alg : Alg) (rout : Array ℕ) {d : ℕ} (hd : d = rout.size) (na nb a b : ℕ) :
    (⟨na, nb, alg.gates, (Array.range d).map fun i => combine rout[i]! alg.outputs⟩ : Alg).eval
      a b = applyRows rout (alg.eval a b) := by
  subst hd
  rw [Alg.eval_eq, Alg.eval_eq]
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_applyRows, testBit_applyRows]
  dsimp only
  simp only [Array.size_map, Array.size_range]
  by_cases hr : r < rout.size
  · simp only [hr, decide_true, Bool.true_and]
    rw [getElem!_pos _ r (by simpa using hr), Array.getElem_map, Array.getElem_range,
      parity_combine_and]
    rfl
  · simp [hr]

/-- Reducing the factors first does not change the product modulo `q`. -/
theorem pmulmod_pmod_pmod {q : ℕ} (hq : q ≠ 0) (a b : ℕ) :
    pmulmod (pmod a q) (pmod b q) q = pmulmod a b q := by
  apply toPoly_injective
  simp only [pmulmod, toPoly_pmod hq, toPoly_pmul]
  apply modByMonic_eq_of_dvd_sub (monic_toPoly hq)
  have ha := modByMonic_add_div (toPoly a) (toPoly q)
  have hb := modByMonic_add_div (toPoly b) (toPoly q)
  refine ⟨-(toPoly a /ₘ toPoly q * (toPoly b %ₘ toPoly q) + toPoly b /ₘ toPoly q * toPoly a
    ), ?_⟩
  linear_combination (toPoly b %ₘ toPoly q) * ha + toPoly a * hb

/-- The residue modulo `q` (of degree `d`, `1 ≤ d ≤ 10`) by the full product of size `d` on
the reduced inputs. -/
theorem eval_fullResidue {q : ℕ} (hq : 2 ≤ q) (hd : pdeg q ≤ placeBound) {na nb a b : ℕ}
    (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    (⟨na, nb, (precompose (buildAlgs placeBound).full[pdeg q]! (reductionRows q na)
        (reductionRows q nb) na nb).gates,
      (Array.range (pdeg q)).map fun i => combine (reductionRows q (2 * pdeg q - 1))[i]!
        (precompose (buildAlgs placeBound).full[pdeg q]! (reductionRows q na)
          (reductionRows q nb) na nb).outputs⟩ : Alg).eval a b =
      applyRows (reductionRows q (na + nb - 1)) (pmul a b) := by
  have hq0 : q ≠ 0 := by omega
  have hd1 : 1 ≤ pdeg q := by
    unfold pdeg; exact (Nat.le_log2 hq0).2 (by simpa using hq)
  rw [eval_mapOutputs _ _ (size_reductionRows hq _).symm, eval_precompose,
    applyRows_reductionRows hq ha, applyRows_reductionRows hq hb,
    eval_full_buildAlgs hd1 hd (pmod_lt hq0) (pmod_lt hq0),
    show 2 * pdeg q - 1 = pdeg q + pdeg q - 1 by omega,
    applyRows_reductionRows hq (pmul_lt (pmod_lt hq0) (pmod_lt hq0)),
    applyRows_reductionRows hq (pmul_lt ha hb)]
  exact pmulmod_pmod_pmod hq0 a b

/-- `ppow` as a fold. -/
theorem ppow_eq_foldl (p e : ℕ) : ppow p e = (List.range' 0 e).foldl (fun r _ => pmul r p) 1 := by
  unfold ppow
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, bind_pure]
  rfl

/-- `ppow p e` is the `e`-th power of `p` in `F₂[x]`. -/
theorem toPoly_ppow (p e : ℕ) : toPoly (ppow p e) = toPoly p ^ e := by
  rw [ppow_eq_foldl, ← List.range_eq_range']
  induction e with
  | zero => simp [toPoly_one]
  | succ e ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toPoly_pmul, ih, pow_succ]

/-- The rows of `pascalRows e` substitute `x + 1` for `x`, on basis vectors below `2^e`
(kernel computation for `e ≤ 10`). -/
@[irreducible] def pascalCheck : Bool :=
  (List.range' 1 placeBound).all fun e => (List.range e).all fun j =>
    applyRows (pascalRows e) (2 ^ j) == ppow 3 j

/-- The rows of `pascalRows e` substitute `x + 1` for `x` on basis vectors (kernel
computation). -/
theorem pascalCheck_eq : pascalCheck = true := by
  decide +kernel

/-- The rows of `pascalRows e` send `x^j` to `(x + 1)^j`. -/
theorem pascalCheck_of {e j : ℕ} (he1 : 1 ≤ e) (he : e ≤ placeBound) (hj : j < e) :
    applyRows (pascalRows e) (2 ^ j) = ppow 3 j := by
  have h := pascalCheck_eq
  unfold pascalCheck at h
  unfold placeBound at he h
  simp only [List.all_eq_true, List.mem_range'_1, List.mem_range, beq_iff_eq] at h
  exact h e ⟨he1, by omega⟩ j hj

/-- `pascalRows e` has `e` rows. -/
theorem size_pascalRows (e : ℕ) : (pascalRows e).size = e := by
  simp [pascalRows]

/-- The remainder modulo `x^e` is the low `e` bits. -/
theorem pmod_two_pow (c e : ℕ) : pmod c (2 ^ e) = c % 2 ^ e := by
  apply toPoly_injective
  rw [toPoly_pmod (by positivity), toPoly_two_pow, toPoly_mod_two_pow]

/-- `ppow 2 e` is `x^e`. -/
theorem ppow_two (e : ℕ) : ppow 2 e = 2 ^ e :=
  toPoly_injective (by rw [toPoly_ppow, BinaryField.toPoly_two, toPoly_two_pow])

/-- `x^e` has degree `e`. -/
theorem pdeg_two_pow (e : ℕ) : pdeg (2 ^ e) = e := by
  unfold pdeg; exact Nat.log2_two_pow

/-- `(x + 1)^e` has degree `e`. -/
theorem pdeg_ppow_three (e : ℕ) : pdeg (ppow 3 e) = e := by
  have h0 : ppow 3 e ≠ 0 := by
    intro h
    have := congrArg toPoly h
    rw [toPoly_ppow, toPoly_three, toPoly_zero] at this
    exact pow_ne_zero _ (X_add_C_ne_zero (1 : ZMod 2)) (by simpa using this)
  unfold pdeg
  rw [← natDegree_toPoly h0, toPoly_ppow, toPoly_three, natDegree_pow,
    show (X + 1 : (ZMod 2)[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]

/-- Applying rows gives one bit per row. -/
theorem applyRows_lt (rows : Array ℕ) (c : ℕ) : applyRows rows c < 2 ^ rows.size := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [testBit_applyRows, show ¬ i < rows.size by omega]

/-- Applying rows combined from other rows applies the other rows first. -/
theorem applyRows_combine (pr rows : Array ℕ) {d : ℕ} (hd : d = pr.size) (c : ℕ) :
    applyRows ((Array.range d).map fun i => combine pr[i]! rows) c =
      applyRows pr (applyRows rows c) := by
  subst hd
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_applyRows, testBit_applyRows]
  simp only [Array.size_map, Array.size_range]
  by_cases hr : r < pr.size
  · simp only [hr, decide_true, Bool.true_and]
    rw [getElem!_pos _ r (by simpa using hr), Array.getElem_map, Array.getElem_range,
      parity_combine_and]
  · simp [hr]

/-- The rows of `pascalRows e` substitute `x + 1` for `x` on inputs below `2^e`. -/
theorem toPoly_applyRows_pascal {e c : ℕ} (he1 : 1 ≤ e) (he : e ≤ placeBound) (hc : c < 2 ^ e) :
    toPoly (applyRows (pascalRows e) c) = (toPoly c).comp (X + 1) :=
  eq_of_basis_add (fun c => toPoly (applyRows (pascalRows e) c)) (fun c => (toPoly c).comp (X + 1))
    (fun x y => by simp only [applyRows_xor, toPoly_xor])
    (fun x y => by simp only [toPoly_xor, add_comp])
    (fun j hj => by
      rw [pascalCheck_of he1 he hj, toPoly_ppow, toPoly_three, toPoly_two_pow, X_pow_comp]) hc

/-- The residue modulo `x^e` by the short product of size `e`. -/
theorem eval_linX {e : ℕ} (he1 : 1 ≤ e) (he : e ≤ placeBound) {na nb a b : ℕ}
    (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    (precompose (buildAlgs placeBound).short[e]! (reductionRows (ppow 2 e) na)
        (reductionRows (ppow 2 e) nb) na nb).eval a b =
      applyRows (reductionRows (ppow 2 e) (na + nb - 1)) (pmul a b) := by
  have hq : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he1
  rw [ppow_two, eval_precompose, applyRows_reductionRows hq ha, applyRows_reductionRows hq hb,
    applyRows_reductionRows hq (pmul_lt ha hb), pmod_two_pow, pmod_two_pow, pmod_two_pow,
    eval_short_buildAlgs he1 he (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))]
  have := pmulmod_pmod_pmod (q := 2 ^ e) (by positivity) a b
  simpa only [pmulmod, pmod_two_pow] using this

/-- The residue modulo `(x + 1)^e`, read in the basis of powers of `x + 1`, by the short
product of size `e` after substituting `x + 1` for `x`. -/
theorem eval_linXPlusOne {e : ℕ} (he1 : 1 ≤ e) (he : e ≤ placeBound) {na nb a b : ℕ}
    (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    (precompose (buildAlgs placeBound).short[e]!
        ((Array.range e).map fun i => combine (pascalRows e)[i]! (reductionRows (ppow 3 e) na))
        ((Array.range e).map fun i => combine (pascalRows e)[i]! (reductionRows (ppow 3 e) nb))
        na nb).eval a b =
      applyRows ((Array.range e).map fun i =>
        combine (pascalRows e)[i]! (reductionRows (ppow 3 e) (na + nb - 1))) (pmul a b) := by
  have hdeg := pdeg_ppow_three e
  have hq0 : ppow 3 e ≠ 0 := by
    intro h; rw [h] at hdeg; simp [pdeg] at hdeg; omega
  have hq : 2 ≤ ppow 3 e := by
    by_contra h
    interval_cases hx : ppow 3 e
    · exact hq0 rfl
    · simp [pdeg] at hdeg; omega
  have hs := (size_pascalRows e).symm
  have hlt : ∀ c, pmod c (ppow 3 e) < 2 ^ e := fun c => by
    have := pmod_lt (a := c) hq0; rwa [hdeg] at this
  rw [eval_precompose, applyRows_combine _ _ hs, applyRows_combine _ _ hs, applyRows_combine _ _ hs,
    applyRows_reductionRows hq ha, applyRows_reductionRows hq hb,
    applyRows_reductionRows hq (pmul_lt ha hb)]
  have hP := applyRows_lt (pascalRows e)
  rw [size_pascalRows] at hP
  rw [eval_short_buildAlgs he1 he (hP _) (hP _)]
  have hR := degree_toPoly_lt (hP (pmod (pmul a b) (ppow 3 e)))
  apply toPoly_injective
  rw [toPoly_mod_two_pow, toPoly_pmul, toPoly_applyRows_pascal he1 he (hlt _),
    toPoly_applyRows_pascal he1 he (hlt _)]
  rw [toPoly_applyRows_pascal he1 he (hlt _)] at hR ⊢
  rw [← (modByMonic_eq_self_iff (monic_X_pow e)
    (p := (toPoly (pmod (pmul a b) (ppow 3 e))).comp (X + 1))).2 (by rw [degree_X_pow]; exact hR)]
  apply modByMonic_eq_of_dvd_sub (monic_X_pow e)
  -- `(x + 1)^e` divides the difference before substituting, and becomes `x^e` after.
  have hQ : toPoly (ppow 3 e) = (X + 1) ^ e := by rw [toPoly_ppow, toPoly_three]
  have hQX : ((X + 1) ^ e : (ZMod 2)[X]).comp (X + 1) = X ^ e := by
    rw [pow_comp, add_comp, X_comp, one_comp, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [toPoly_pmod hq0, toPoly_pmod hq0, toPoly_pmod hq0, toPoly_pmul, ← mul_comp, ← sub_comp]
  obtain ⟨t, ht⟩ : toPoly (ppow 3 e) ∣ toPoly a %ₘ toPoly (ppow 3 e) *
      (toPoly b %ₘ toPoly (ppow 3 e)) - toPoly a * toPoly b %ₘ toPoly (ppow 3 e) := by
    have ha' := modByMonic_add_div (toPoly a) (toPoly (ppow 3 e))
    have hb' := modByMonic_add_div (toPoly b) (toPoly (ppow 3 e))
    have hab := modByMonic_add_div (toPoly a * toPoly b) (toPoly (ppow 3 e))
    refine ⟨toPoly a * toPoly b /ₘ toPoly (ppow 3 e) - toPoly a * (toPoly b /ₘ toPoly (ppow 3 e))
      - toPoly a /ₘ toPoly (ppow 3 e) * (toPoly b %ₘ toPoly (ppow 3 e)), ?_⟩
    linear_combination (toPoly b %ₘ toPoly (ppow 3 e)) * ha' + toPoly a * hb' - hab
  rw [ht, mul_comp, hQ, hQX]
  exact dvd_mul_right _ _

/-- Bit `i` of the reversed top coefficients: coefficient `n - 1 - i`, for `i < e`. -/
theorem testBit_applyRows_rev (n e c i : ℕ) :
    (applyRows ((Array.range e).map fun i => 1 <<< (n - 1 - i)) c).testBit i =
      (decide (i < e) && c.testBit (n - 1 - i)) := by
  rw [testBit_applyRows]
  simp only [Array.size_map, Array.size_range]
  by_cases hi : i < e
  · simp only [hi, decide_true, Bool.true_and]
    rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, Array.getElem_range,
      Nat.one_shiftLeft, Nat.and_comm, parity_and_two_pow]
  · simp [hi]

/-- The top `e` coefficients reversed are the low `e` bits of the full reversal. -/
theorem applyRows_rev_mod {n e : ℕ} (he : e ≤ n) (c : ℕ) :
    applyRows ((Array.range e).map fun i => 1 <<< (n - 1 - i)) c =
      applyRows ((Array.range n).map fun i => 1 <<< (n - 1 - i)) c % 2 ^ e := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, testBit_applyRows_rev, testBit_applyRows_rev]
  by_cases hi : i < e
  · simp [hi, show i < n by omega]
  · simp [hi]

/-- The full reversal of an input below `2^n` is its reflection at `n - 1`. -/
theorem toPoly_applyRows_rev {n c : ℕ} (hc : c < 2 ^ n) :
    toPoly (applyRows ((Array.range n).map fun i => 1 <<< (n - 1 - i)) c) =
      reflect (n - 1) (toPoly c) := by
  ext i
  rw [coeff_toPoly, coeff_reflect, coeff_toPoly, testBit_applyRows_rev]
  by_cases hi : i < n
  · rw [revAt_le (by omega)]; simp [hi]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : c = 0 := by simpa using hc
      simp
    have hci : c < 2 ^ i := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← revAtFun_eq, revAtFun, ite_eq_right (by omega), Nat.testBit_lt_two_pow hci]
    simp [hi]

/-- The residue at infinity of order `e`: the top `e` coefficients, reversed, by the short
product of size `e` on the inputs' reversed top coefficients. -/
theorem eval_inf {e : ℕ} (he1 : 1 ≤ e) (he : e ≤ placeBound) {na nb a b : ℕ} (hea : e ≤ na)
    (heb : e ≤ nb) (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    (precompose (buildAlgs placeBound).short[e]!
        ((Array.range e).map fun i => 1 <<< (na - 1 - i))
        ((Array.range e).map fun i => 1 <<< (nb - 1 - i)) na nb).eval a b =
      applyRows ((Array.range e).map fun i => 1 <<< (na + nb - 1 - 1 - i)) (pmul a b) := by
  have hs : ∀ n, ((Array.range e).map fun i => 1 <<< (n - 1 - i)).size = e := by simp
  have hP := fun n c => (hs n) ▸ applyRows_lt ((Array.range e).map fun i => 1 <<< (n - 1 - i)) c
  rw [eval_precompose, eval_short_buildAlgs he1 he (hP _ _) (hP _ _), applyRows_rev_mod hea,
    applyRows_rev_mod heb, applyRows_rev_mod (show e ≤ na + nb - 1 by omega)]
  have hrev : applyRows ((Array.range (na + nb - 1)).map fun i => 1 <<< (na + nb - 1 - 1 - i))
      (pmul a b) = pmul (applyRows ((Array.range na).map fun i => 1 <<< (na - 1 - i)) a)
        (applyRows ((Array.range nb).map fun i => 1 <<< (nb - 1 - i)) b) := by
    apply toPoly_injective
    rw [toPoly_applyRows_rev (pmul_lt ha hb), toPoly_pmul, toPoly_pmul, toPoly_applyRows_rev ha,
      toPoly_applyRows_rev hb, show na + nb - 1 - 1 = (na - 1) + (nb - 1) by omega,
      reflect_mul _ _ (natDegree_toPoly_le ha) (natDegree_toPoly_le hb)]
  rw [hrev]
  have := pmulmod_pmod_pmod (q := 2 ^ e) (by positivity)
    (applyRows ((Array.range na).map fun i => 1 <<< (na - 1 - i)) a)
    (applyRows ((Array.range nb).map fun i => 1 <<< (nb - 1 - i)) b)
  simpa only [pmulmod, pmod_two_pow] using this

/-- The conditions under which a pick's residue algorithm is correct: a multiplicity between
1 and `placeBound`, at most the input sizes at infinity, `x` or `x + 1` for a linear place, an
irreducible polynomial whose power has degree at most `placeBound` otherwise. -/
def PickOk (pk : Pick) (na nb : ℕ) : Prop :=
  1 ≤ pk.e ∧ match pk.kind with
  | .inf => pk.e ≤ placeBound ∧ pk.e ≤ na ∧ pk.e ≤ nb
  | .lin => pk.e ≤ placeBound ∧ (pk.poly = 0b10 ∨ pk.poly = 0b11)
  | .irr => pk.poly ∈ irreduciblesOfDegree (pdeg pk.poly) ∧ pdeg pk.poly * pk.e ≤ placeBound

/-- Membership in `irreduciblesOfDegree d`: degree `d` and irreducible. -/
theorem mem_irreduciblesOfDegree {q d : ℕ} :
    q ∈ irreduciblesOfDegree d ↔ 2 ^ d ≤ q ∧ q < 2 ^ (d + 1) ∧ isIrreducible q = true := by
  simp only [irreduciblesOfDegree, Array.mem_filter, List.mem_toArray, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h⟩; exact ⟨by omega, by rw [pow_succ]; omega, h⟩
  · rintro ⟨h1, h2, h⟩; exact ⟨⟨q - 2 ^ d, by rw [pow_succ] at h2; omega, by omega⟩, h⟩

/-- The elements of `irreduciblesOfDegree d` have degree `d`. -/
theorem pdeg_of_mem_irreduciblesOfDegree {q d : ℕ} (h : q ∈ irreduciblesOfDegree d) :
    pdeg q = d := by
  obtain ⟨h1, h2, -⟩ := mem_irreduciblesOfDegree.1 h
  unfold pdeg
  have hq : q ≠ 0 := by have := Nat.one_le_two_pow (n := d); omega
  apply le_antisymm
  · exact Nat.lt_succ_iff.1 ((Nat.log2_lt hq).2 h2)
  · exact (Nat.le_log2 hq).2 h1

/-- The degree of a power is the degree times the exponent. -/
theorem pdeg_ppow {p e : ℕ} (hp : p ≠ 0) : pdeg (ppow p e) = pdeg p * e := by
  have hP : toPoly p ≠ 0 := fun h => hp (toPoly_injective (by rw [h, toPoly_zero]))
  have h0 : ppow p e ≠ 0 := fun h => by
    have := congrArg toPoly h
    rw [toPoly_ppow, toPoly_zero] at this
    exact pow_ne_zero _ hP this
  unfold pdeg
  rw [← natDegree_toPoly h0, ← natDegree_toPoly hp, toPoly_ppow, natDegree_pow, mul_comm]

/-- The tower residue algorithm computes the product modulo `q`, given that its core does so
on basis pairs. -/
theorem eval_towerPlaceAlg {q : ℕ} (hq : 2 ≤ q)
    (hcheck : ∀ i < pdeg q, ∀ j < pdeg q,
      (towerCoreAlg q).eval (2 ^ i) (2 ^ j) = pmulmod (2 ^ i) (2 ^ j) q)
    {na nb a b : ℕ} (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    (towerPlaceAlg q na nb).1.eval a b = pmulmod a b q := by
  have hq0 : q ≠ 0 := by omega
  rw [towerPlaceAlg, eval_precompose, applyRows_reductionRows hq ha,
    applyRows_reductionRows hq hb,
    Alg.eval_eq_of_basis _ (fun a b => pmulmod a b q) (fun a a' b => pmulmod_xor_left a a' b q)
      (fun a b b' => pmulmod_xor_right a b b' q) hcheck (pmod_lt hq0) (pmod_lt hq0),
    pmulmod_pmod_pmod hq0]

/-- A polynomial of positive degree is at least `2`. -/
theorem two_le_of_pdeg_pos {q : ℕ} (h : 1 ≤ pdeg q) : 2 ≤ q := by
  unfold pdeg at h
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at h
  · have := (Nat.le_log2 hq.ne').1 h; simpa using this

/-- **The residue algorithms are correct**: the algorithm of a pick computes its residue map
on the product. -/
theorem eval_placeAlg {pk : Pick} {na nb : ℕ} (hpk : PickOk pk na nb)
    (htower : ∀ q, (pdeg q = 6 ∨ pdeg q = 8) → q ∈ irreduciblesOfDegree (pdeg q) →
      ∀ i < pdeg q, ∀ j < pdeg q,
        (towerCoreAlg q).eval (2 ^ i) (2 ^ j) = pmulmod (2 ^ i) (2 ^ j) q)
    {a b : ℕ} (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    (placeAlg (buildAlgs placeBound) pk na nb).1.eval a b =
      applyRows (placeAlg (buildAlgs placeBound) pk na nb).2 (pmul a b) := by
  obtain ⟨kind, poly, e⟩ := pk
  obtain ⟨he1, hk⟩ := hpk
  dsimp only at he1
  cases kind with
  | inf =>
    obtain ⟨he, hea, heb⟩ := hk
    exact eval_inf he1 he hea heb ha hb
  | lin =>
    obtain ⟨he, hp | hp⟩ := hk <;> subst hp
    · exact eval_linX he1 he ha hb
    · exact eval_linXPlusOne he1 he ha hb
  | irr =>
    obtain ⟨hmem, hde⟩ := hk
    dsimp only at hmem hde
    have hq := (mem_irreduciblesOfDegree.1 hmem)
    have hp0 : poly ≠ 0 := by have := Nat.one_le_two_pow (n := pdeg poly); omega
    have hd1 : 1 ≤ pdeg poly := by
      by_contra h
      have h0 : pdeg poly = 0 := by omega
      rw [h0] at hq
      obtain rfl : poly = 1 := by omega
      exact absurd hq.2.2 (by decide)
    dsimp only [placeAlg]
    split
    · rename_i huse
      have hd : pdeg poly = 6 ∨ pdeg poly = 8 := by
        unfold towerCost at huse
        split_ifs at huse with h6 h8 <;> simp_all
      have hq2 := two_le_of_pdeg_pos hd1
      rw [eval_towerPlaceAlg hq2 (htower poly hd hmem) ha hb, towerPlaceAlg,
        applyRows_reductionRows hq2 (pmul_lt ha hb)]
      rfl
    · have hdeg := pdeg_ppow (e := e) hp0
      exact eval_fullResidue (two_le_of_pdeg_pos (by rw [hdeg]; nlinarith)) (by omega) ha hb
end FAEST.Crt
