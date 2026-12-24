/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtBilinear

/-!
# The residue maps of the CRT places

`Crt.reductionRows q n` are the rows of the linear map that sends a polynomial with `n`
coefficients to its remainder modulo `q`. The table derivation builds every residue map of a
place from them.

## Main results

* `FAEST.Crt.testBit_reductionRows`, `FAEST.Crt.size_reductionRows` — the rows: bit `j` of row
  `i` is coefficient `i` of `x^j mod q`.
* `FAEST.Crt.applyRows_reductionRows` — the rows compute the remainder modulo `q`.
-/

@[expose] public section

namespace FAEST.Crt
open Assay

/-- `reductionRows` as a fold over the columns, carrying `x^j mod q`. -/
theorem reductionRows_eq (q n : ℕ) : reductionRows q n =
    ((List.range n).foldl (fun (st : Array ℕ × ℕ) j =>
      ((bits st.2).foldl (fun rows i => rows.set! i (rows[i]! ||| 1 <<< j)) st.1,
        pmod (st.2 <<< 1) q)) (Array.replicate (pdeg q) 0, 1)).1 := by
  unfold reductionRows
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', List.forIn_pure_yield_eq_foldl,
    pure_bind]
  rfl

/-- Reducing before a shift does not change the remainder after it. -/
theorem pmod_shiftLeft_pmod {q : ℕ} (hq : q ≠ 0) (a k : ℕ) :
    pmod (pmod a q <<< k) q = pmod (a <<< k) q := by
  apply toPoly_injective
  rw [toPoly_pmod hq, toPoly_pmod hq, toPoly_shiftLeft, toPoly_shiftLeft, toPoly_pmod hq]
  apply Polynomial.modByMonic_eq_of_dvd_sub (monic_toPoly hq)
  rw [← mul_sub]
  exact Dvd.dvd.mul_left (Polynomial.dvd_modByMonic_sub _ _) _

/-- **The reduction rows**: for `q` of degree at least one, `reductionRows q n` has one row per
coefficient below `deg q`, and bit `j` of row `i` is coefficient `i` of `x^j mod q`, for
`j < n`. -/
theorem reductionRows_spec {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : (reductionRows q n).size = pdeg q ∧
    ∀ i j, (reductionRows q n)[i]!.testBit j = (decide (j < n) && (pmod (2 ^ j) q).testBit i) := by
  have hq0 : q ≠ 0 := by omega
  rw [reductionRows_eq]
  suffices ∀ k, ((List.range k).foldl (fun (st : Array ℕ × ℕ) j =>
      ((bits st.2).foldl (fun rows i => rows.set! i (rows[i]! ||| 1 <<< j)) st.1,
        pmod (st.2 <<< 1) q)) (Array.replicate (pdeg q) 0, 1)) |> fun st =>
      st.1.size = pdeg q ∧ st.2 = pmod (2 ^ k) q ∧
        ∀ i j, st.1[i]!.testBit j = (decide (j < k) && (pmod (2 ^ j) q).testBit i) from
    ⟨(this n).1, (this n).2.2⟩
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, ?_, fun i j => ?_⟩
    · rw [pow_zero, pmod_eq_self_of_lt hq0]
      · rfl
      have : 1 ≤ pdeg q := by unfold pdeg; exact Nat.le_log2 (by omega) |>.2 (by omega)
      exact Nat.one_lt_two_pow (by omega)
    · simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, decide_false,
        Bool.false_and]
      by_cases hi : i < pdeg q <;> simp [hi]
  | succ k ih =>
    obtain ⟨hs, hc, hb⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl _ _ = st at hs hc hb ⊢
    refine ⟨?_, ?_, fun i j => ?_⟩
    · have hsz : ∀ (L : List ℕ) (r : Array ℕ),
          (L.foldl (fun rows i => rows.set! i (rows[i]! ||| 1 <<< k)) r).size = r.size := by
        intro L
        induction L with
        | nil => intro r; rfl
        | cons a L ih => intro r; rw [List.foldl_cons, ih, Array.size_set!]
      exact (hsz _ _).trans hs
    · show pmod (st.2 <<< 1) q = _
      rw [hc, pmod_shiftLeft_pmod hq0, Nat.shiftLeft_eq, pow_one, ← pow_succ]
    · show ((bits st.2).foldl (fun rows i => rows.set! i (rows[i]! ||| 1 <<< k)) st.1)[i]!.testBit
        j =
        _
      erw [foldl_set!_getElem! (fun _ x => x ||| 1 <<< k) _ (bits_nodup _)]
      simp only [mem_bits, hc, hs]
      have hlt : pmod (2 ^ k) q < 2 ^ pdeg q := pmod_lt hq0
      split
      · rename_i h
        rw [Nat.testBit_or, hb, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hjk : j = k
        · subst hjk; simp [h.1]
        · have : j < k + 1 ↔ j < k := by omega
          simp [Ne.symm hjk, this]
      · rename_i h
        rw [hb]
        by_cases hjk : j = k
        · subst hjk
          have hfalse : (pmod (2 ^ j) q).testBit i = false := by
            by_contra hne
            rw [Bool.not_eq_false] at hne
            refine h ⟨hne, ?_⟩
            by_contra hi
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
              (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hne
            exact Bool.false_ne_true hne
          simp [hfalse]
        · have : j < k + 1 ↔ j < k := by omega
          simp [this]

/-- Bit `j` of row `i` of the reduction rows is coefficient `i` of `x^j mod q`, for `j < n`. -/
theorem testBit_reductionRows {q : ℕ} (hq : 2 ≤ q) (n i j : ℕ) :
    (reductionRows q n)[i]!.testBit j = (decide (j < n) && (pmod (2 ^ j) q).testBit i) :=
  (reductionRows_spec hq n).2 i j

/-- The reduction rows have one row per coefficient below `deg q`. -/
theorem size_reductionRows {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : (reductionRows q n).size = pdeg q :=
  (reductionRows_spec hq n).1

/-- The remainder of an exclusive or over a list is the exclusive or of the remainders. -/
theorem pmod_foldl_xor (q : ℕ) (L : List ℕ) (f : ℕ → ℕ) (a : ℕ) :
    pmod (L.foldl (fun acc b => acc ^^^ f b) a) q =
      L.foldl (fun acc b => acc ^^^ pmod (f b) q) (pmod a q) := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih => rw [List.foldl_cons, ih, pmod_xor, List.foldl_cons]

/-- **The reduction rows reduce**: on an input below `2^n`, they compute the remainder modulo
`q`. -/
theorem applyRows_reductionRows {q : ℕ} (hq : 2 ≤ q) {n c : ℕ} (hc : c < 2 ^ n) :
    applyRows (reductionRows q n) c = pmod c q := by
  have hq0 : q ≠ 0 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_applyRows, size_reductionRows hq, parity_and_eq_foldl]
  conv_rhs => rw [← foldl_xor_two_pow_bits c, pmod_foldl_xor, foldl_xor_testBit]
  rw [show pmod 0 q = 0 from pmod_eq_self_of_lt hq0 (by positivity), Nat.zero_testBit,
    Bool.false_xor]
  have hcong : (bits c).foldl (fun acc b => acc ^^ (reductionRows q n)[i]!.testBit b) false =
      (bits c).foldl (fun acc b => acc ^^ (pmod (2 ^ b) q).testBit i) false := by
    apply List.foldl_ext
    intro acc b hb
    rw [testBit_reductionRows hq, decide_eq_true (lt_of_mem_bits hc hb), Bool.true_and]
  rw [hcong]
  by_cases hi : i < pdeg q
  · simp [hi]
  · have hz : ∀ b, (pmod (2 ^ b) q).testBit i = false := fun b =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (pmod_lt hq0)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, hz]
end FAEST.Crt
