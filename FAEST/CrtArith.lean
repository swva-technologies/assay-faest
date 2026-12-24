/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Crt.Tables
public import Assay.BinaryField.Algebra
public import Assay.BinaryField.Words
import Mathlib.Tactic.Ring

/-!
# Polynomial arithmetic of the table code

The table code's remainder `pmod` and product `pmul` (`FAEST.Crt`) are the remainder and the
product in `F₂[x]`, on numbers read as bit vectors of coefficients (`Assay.toPoly`). Both are
XOR-linear; the residues modulo a list of moduli are their concatenation; the tree moduli pass
the table code's irreducibility test.

## Main results

* `FAEST.Crt.toPoly_pmod` — `pmod a m` is the remainder of `a` modulo `m` in `F₂[x]`.
* `FAEST.Crt.toPoly_pmul` — `pmul` is the product in `F₂[x]`.
-/

@[expose] public section

namespace FAEST

open Polynomial Assay

namespace Crt

/-! ## `pmod` is the remainder in `F₂[x]` -/

/-- One step of `pmod`'s loop: cancel the leading term against a shift of `m`. -/
def pmodStep (m a : ℕ) : ℕ :=
  if a != 0 && pdeg a ≥ pdeg m then a ^^^ (m <<< (pdeg a - pdeg m)) else a

/-- `pmod`'s loop is `pmodStep`, iterated once per bit of `a`. -/
theorem pmod_eq_iterate (a m : ℕ) : pmod a m = (pmodStep m)^[a.log2 + 1] a := by
  have hstep : ∀ l : List ℕ, ∀ a, l.foldl (fun s _ => pmodStep m s) a =
      (pmodStep m)^[l.length] a := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ l ih => intro a; simp [ih, Function.iterate_succ_apply]
  unfold pmod
  have hb : (fun (_ : ℕ) (s : ℕ) => (if (s != 0 && decide (pdeg s ≥ pdeg m)) = true then
      (pure (ForInStep.yield (s ^^^ m <<< (pdeg s - pdeg m))) : Id (ForInStep ℕ))
      else pure (ForInStep.yield s))) = fun _ s => pure (ForInStep.yield (pmodStep m s)) := by
    funext _ s; unfold pmodStep; split <;> rfl
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run, hb, List.forIn_pure_yield_eq_foldl,
    hstep, List.length_range', bind_pure]
  simp [Std.Legacy.Range.size]; rfl

/-- A step either shortens a value below `2^(k+1)` to below `2^k`, or the value is already
below `x^deg m`. -/
theorem pmodStep_lt {m : ℕ} (hm : m ≠ 0) {a k : ℕ} (h : a < 2 ^ (k + 1)) :
    pmodStep m a < 2 ^ k ∨ pmodStep m a < 2 ^ pdeg m := by
  unfold pmodStep
  split_ifs with hc
  · left
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    -- The shifted modulus has `a`'s bit length, so the top bits cancel.
    have hb : m <<< (pdeg a - pdeg m) ≠ 0 := by rw [Nat.shiftLeft_eq]; positivity
    have hs : (m <<< (pdeg a - pdeg m)).log2 = a.log2 := by
      rw [Nat.log2_eq_iff hb, Nat.shiftLeft_eq]
      unfold pdeg at hc ⊢
      have h1 := Nat.mul_le_mul_right (2 ^ (a.log2 - m.log2)) ((Nat.le_log2 hm).1 le_rfl)
      have h2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := m))
        (show 0 < 2 ^ (a.log2 - m.log2) by positivity)
      rw [← pow_add, show m.log2 + (a.log2 - m.log2) = a.log2 by omega] at h1
      rw [← pow_add, show m.log2 + 1 + (a.log2 - m.log2) = a.log2 + 1 by omega] at h2
      exact ⟨h1, h2⟩
    have hx : a ^^^ m <<< (pdeg a - pdeg m) < 2 ^ a.log2 := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_xor]
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
            (Nat.pow_le_pow_right two_pos hi)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
            (Nat.pow_le_pow_right two_pos (hs ▸ hi)))]
        rfl
      · rw [Nat.testBit_log2 hc.1, ← hs, Nat.testBit_log2 hb]; rfl
    refine lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos ?_)
    have := (Nat.log2_lt hc.1).2 h
    omega
  · right
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and, not_le] at hc
    by_cases ha : a = 0
    · subst ha; positivity
    · exact (Nat.log2_lt ha).1 (hc ha)

/-- A value below `x^deg m` is left alone. -/
theorem pmodStep_of_lt {m a : ℕ} (h : a < 2 ^ pdeg m) : pmodStep m a = a := by
  unfold pmodStep
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    exact absurd ((Nat.log2_lt hc.1).2 h) (not_lt.2 hc.2)
  · rfl

/-- After `n` steps a value below `2^k` is below `2^(k-n)` or below `x^deg m`. -/
theorem iterate_pmodStep_lt {m : ℕ} (hm : m ≠ 0) :
    ∀ n a k, a < 2 ^ k → n ≤ k →
      (pmodStep m)^[n] a < 2 ^ (k - n) ∨ (pmodStep m)^[n] a < 2 ^ pdeg m
  | 0, a, k, h, _ => Or.inl (by simpa using h)
  | n + 1, a, k, h, hn => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    rcases pmodStep_lt hm h with h' | h'
    · simpa [Nat.add_sub_add_right] using iterate_pmodStep_lt hm n _ k h' (by omega)
    · right
      rw [Function.iterate_fixed (pmodStep_of_lt h')]
      exact h'

/-- The remainder has degree below the modulus's. -/
theorem pmod_lt {a m : ℕ} (hm : m ≠ 0) : pmod a m < 2 ^ pdeg m := by
  rw [pmod_eq_iterate]
  rcases iterate_pmodStep_lt hm (a.log2 + 1) a (a.log2 + 1) Nat.lt_log2_self le_rfl with h | h
  · simp only [Nat.sub_self, pow_zero, Nat.lt_one_iff] at h; rw [h]; positivity
  · exact h

/-- Each step subtracts a multiple of `m`. -/
theorem toPoly_pmodStep (m a : ℕ) : ∃ q, toPoly a = toPoly (pmodStep m a) + q * toPoly m := by
  unfold pmodStep
  split
  · exact ⟨X ^ (pdeg a - pdeg m), by
      rw [toPoly_xor, toPoly_shiftLeft, add_assoc, mul_comm, CharTwo.add_self_eq_zero, add_zero]⟩
  · exact ⟨0, by simp⟩

/-- So do `n` steps. -/
theorem exists_iterate_pmodStep (m : ℕ) :
    ∀ n a, ∃ q, toPoly a = toPoly ((pmodStep m)^[n] a) + q * toPoly m
  | 0, a => ⟨0, by simp⟩
  | n + 1, a => by
    obtain ⟨q₁, h₁⟩ := toPoly_pmodStep m a
    obtain ⟨q₂, h₂⟩ := exists_iterate_pmodStep m n (pmodStep m a)
    exact ⟨q₂ + q₁, by rw [Function.iterate_succ_apply, h₁, h₂]; ring⟩

/-- **`pmod` is the remainder in `F₂[x]`**: for a nonzero `m`, `pmod a m` is `a %ₘ m`. -/
theorem toPoly_pmod {a m : ℕ} (hm : m ≠ 0) : toPoly (pmod a m) = toPoly a %ₘ toPoly m := by
  -- The result is below `x^deg m` and differs from `a` by a multiple of `m`.
  have hM0 : toPoly m ≠ 0 := fun h => hm (toPoly_injective (by rw [h, toPoly_zero]))
  have hmonic : (toPoly m).Monic := by
    have := Polynomial.leadingCoeff_ne_zero.2 hM0
    unfold Polynomial.Monic
    generalize (toPoly m).leadingCoeff = c at this
    fin_cases c
    · exact absurd rfl this
    · rfl
  have hdeg : (toPoly (pmod a m)).degree < (toPoly m).degree := by
    have h1 := (lt_two_pow_iff_degree_lt (pmod a m) (pdeg m)).1 (pmod_lt hm)
    have h2 : ¬ (toPoly m).degree < (pdeg m : WithBot ℕ) := fun h =>
      absurd ((lt_two_pow_iff_degree_lt m (pdeg m)).2 h) (not_lt.2 ((Nat.le_log2 hm).1 le_rfl))
    exact lt_of_lt_of_le h1 (not_lt.1 h2)
  obtain ⟨q, hq⟩ := exists_iterate_pmodStep m (a.log2 + 1) a
  rw [← pmod_eq_iterate] at hq
  exact ((Polynomial.div_modByMonic_unique q _ hmonic ⟨by rw [hq, mul_comm], hdeg⟩).2).symm

/-- `pmod` by zero changes nothing. -/
theorem pmod_zero_right (a : ℕ) : pmod a 0 = a := by
  rw [pmod_eq_iterate]
  exact Function.iterate_fixed (by unfold pmodStep; split <;> simp) _

/-- `pmod` is XOR-linear. -/
theorem pmod_xor (a b m : ℕ) : pmod (a ^^^ b) m = pmod a m ^^^ pmod b m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [pmod_zero_right]
  · apply toPoly_injective
    rw [toPoly_pmod hm, toPoly_xor, toPoly_xor, toPoly_pmod hm, toPoly_pmod hm,
      Polynomial.add_modByMonic]

/-- The residues are XOR-linear. -/
theorem residuesFrom_xor (a b : ℕ) :
    ∀ ms off, residuesFrom ms off (a ^^^ b) = residuesFrom ms off a ^^^ residuesFrom ms off b
  | [], _ => by simp [residuesFrom]
  | m :: ms, off => by
    simp only [residuesFrom, pmod_xor, Nat.shiftLeft_xor_distrib, residuesFrom_xor a b ms]
    ac_rfl

/-- `pmul` as a fold over the bits of its second argument. -/
theorem pmul_eq_foldl (a b : ℕ) : pmul a b =
    (List.range' 0 (b.log2 + 1)).foldl (fun r i => if b >>> i % 2 = 1 then r ^^^ a <<< i else r)
      0 := by
  unfold pmul
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Assay.ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, bind_pure, ← Assay.shiftRight_mod_two_eq_one_iff]
  rfl

/-- `pmul` is the product in `F₂[x]`. -/
theorem toPoly_pmul (a b : ℕ) : toPoly (pmul a b) = toPoly a * toPoly b := by
  rw [pmul_eq_foldl, toPoly_foldl_partial, Nat.mod_eq_of_lt Nat.lt_log2_self]

/-- `pmul` is XOR-linear in its first argument. -/
theorem pmul_xor_left (a a' b : ℕ) : pmul (a ^^^ a') b = pmul a b ^^^ pmul a' b := by
  apply toPoly_injective
  rw [toPoly_xor, toPoly_pmul, toPoly_pmul, toPoly_pmul, toPoly_xor, add_mul]

/-- `pmul` is XOR-linear in its second argument. -/
theorem pmul_xor_right (a b b' : ℕ) : pmul a (b ^^^ b') = pmul a b ^^^ pmul a b' := by
  apply toPoly_injective
  rw [toPoly_xor, toPoly_pmul, toPoly_pmul, toPoly_pmul, toPoly_xor, mul_add]

/-- `pmulmod` is XOR-linear in its first argument. -/
theorem pmulmod_xor_left (a a' b m : ℕ) :
    pmulmod (a ^^^ a') b m = pmulmod a b m ^^^ pmulmod a' b m := by
  simp only [pmulmod, pmul_xor_left, pmod_xor]

/-- `pmulmod` is XOR-linear in its second argument. -/
theorem pmulmod_xor_right (a b b' m : ℕ) :
    pmulmod a (b ^^^ b') m = pmulmod a b m ^^^ pmulmod a b' m := by
  simp only [pmulmod, pmul_xor_right, pmod_xor]

/-- `pmulmod a b m` has degree below that of a nonzero `m`. -/
theorem pmulmod_lt {a b m : ℕ} (hm : m ≠ 0) : pmulmod a b m < 2 ^ pdeg m := pmod_lt hm

/-- An irreducible polynomial is nonzero. -/
theorem isIrreducible_ne_zero {m : ℕ} (h : isIrreducible m = true) : m ≠ 0 := by
  rintro rfl; simp [isIrreducible] at h

/-- The tree moduli are irreducible. -/
theorem isIrreducible_of_mem_treeModuli {spec : List (ℕ × ℕ)} {m : ℕ}
    (h : m ∈ treeModuli spec) : isIrreducible m = true := by
  unfold treeModuli at h
  suffices hs : ∀ acc : Array ℕ, (∀ m ∈ acc, isIrreducible m = true) →
      ∀ m ∈ spec.foldl (fun acc (d, c) => acc ++ (irreduciblesOfDegree d).extract 0 c) acc,
        isIrreducible m = true from hs #[] (by simp) m h
  clear h m
  induction spec with
  | nil => exact fun acc hacc => hacc
  | cons dc spec ih =>
    intro acc hacc
    rw [List.foldl_cons]
    apply ih
    intro m hm
    rcases dc with ⟨d, c⟩
    rcases Array.mem_append.1 hm with hm | hm
    · exact hacc m hm
    · have : m ∈ irreduciblesOfDegree d := by
        rw [← Array.mem_toList_iff, Array.toList_extract] at hm
        rw [← Array.mem_toList_iff]
        exact List.mem_of_mem_drop (List.mem_of_mem_take hm)
      unfold irreduciblesOfDegree at this
      exact (Array.mem_filter.1 this).2

end Crt

/-- `residuesFrom` is a concatenation of residues. -/
theorem residuesFrom_bitBlocks (l : List ℕ) (off c : ℕ) :
    Crt.residuesFrom l off c =
      bitBlocks (fun k => Crt.pdeg l[k]!) (fun k => Crt.pmod c l[k]!) l.length <<< off := by
  induction l generalizing off with
  | nil => simp [Crt.residuesFrom, bitBlocks]
  | cons m l ih =>
    rw [Crt.residuesFrom, ih, List.length_cons, bitBlocks_cons]
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.shiftLeft_xor_distrib,
      ← Nat.shiftLeft_add, Nat.add_comm off]

/-- A fold of `pmul` is the product in `F₂[x]`. -/
theorem toPoly_foldl_pmul (l : List ℕ) (a : ℕ) :
    toPoly (l.foldl Crt.pmul a) = toPoly a * (l.map toPoly).prod := by
  induction l generalizing a with
  | nil => simp
  | cons m l ih =>
    rw [List.foldl_cons, ih, Crt.toPoly_pmul, List.map_cons, List.prod_cons, mul_assoc]

/-- A polynomial of degree below the modulus's is its own residue. -/
theorem pmod_eq_self_of_lt {a m : ℕ} (hm : m ≠ 0) (ha : a < 2 ^ Crt.pdeg m) : Crt.pmod a m = a := by
  apply toPoly_injective
  rw [Crt.toPoly_pmod hm, Polynomial.modByMonic_eq_self_iff (monic_toPoly hm)]
  have hd := degree_toPoly_lt ha
  have hm' : ((Crt.pdeg m : ℕ) : WithBot ℕ) ≤ (toPoly m).degree := by
    by_contra h
    have := (lt_two_pow_iff_degree_lt m (Crt.pdeg m)).2 (not_le.1 h)
    exact absurd (Nat.log2_self_le hm) (by unfold Crt.pdeg at this; omega)
  exact lt_of_lt_of_le hd hm'

end FAEST
