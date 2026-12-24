/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtArith
import Mathlib.Tactic.Ring

/-!
# Division, inverses, gcds and irreducibility in `F₂[x]` on naturals

The table code's long division `pdivmod`, extended Euclidean inverse `pinvmod`, gcd `pgcd` and
repeated squaring `xPow2k` (`FAEST.Crt`) compute, in `F₂[x]`, the quotient and remainder, the
inverse modulo a coprime modulus, a gcd, and `x^(2^k)` modulo `f`. So its Rabin test
`isIrreducible` accepts only irreducible polynomials.

## Main results

* `FAEST.Crt.toPoly_pdivmod_fst`, `FAEST.Crt.pdivmod_snd` — `pdivmod a b` is
  `(a /ₘ b, a %ₘ b)`.
* `FAEST.Crt.dvd_toPoly_pinvmod` — for `a` coprime to `m`, `a · pinvmod a m ≡ -1 = 1` modulo `m`.
* `FAEST.Crt.isCoprime_of_pgcd_eq_one` — a `pgcd` of one certifies coprimality.
* `FAEST.Crt.toPoly_xPow2k` — `xPow2k f k` is `x^(2^k) mod f`.
* `FAEST.Crt.irreducible_of_isIrreducible` — `isIrreducible` is sound.
-/

@[expose] public section

namespace FAEST

open Polynomial Assay

namespace Crt

/-! ## Long division -/

/-- One step of `pdivmod`'s loop on (quotient, remainder): cancel the leading term against a
shift of `b`, recording the shift in the quotient. -/
def pdivStep (b : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 != 0 && pdeg s.2 ≥ pdeg b then
    (s.1 ||| 1 <<< (pdeg s.2 - pdeg b), s.2 ^^^ b <<< (pdeg s.2 - pdeg b))
  else s

/-- `pdivmod`'s loop is `pdivStep`, iterated once per bit of `a`. -/
theorem pdivmod_eq_iterate (a b : ℕ) : pdivmod a b = (pdivStep b)^[a.log2 + 1] (0, a) := by
  rw [show (pdivStep b)^[a.log2 + 1] (0, a) =
      List.foldl (fun s _ => pdivStep b s) (0, a) (List.range (a.log2 + 1)) by
    rw [List.foldl_const, List.length_range]]
  unfold pdivmod
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl

/-- The remainder part of `pdivStep` is `pmodStep`. -/
theorem pdivStep_snd (b : ℕ) (s : ℕ × ℕ) : (pdivStep b s).2 = pmodStep b s.2 := by
  unfold pdivStep pmodStep; split <;> rfl

/-- The remainder part of iterated `pdivStep` is iterated `pmodStep`. -/
theorem iterate_pdivStep_snd (b : ℕ) : ∀ n (s : ℕ × ℕ),
    ((pdivStep b)^[n] s).2 = (pmodStep b)^[n] s.2
  | 0, _ => rfl
  | n + 1, s => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iterate_pdivStep_snd b n,
      pdivStep_snd]

/-- **`pdivmod`'s remainder is `pmod`.** -/
theorem pdivmod_snd (a b : ℕ) : (pdivmod a b).2 = pmod a b := by
  rw [pdivmod_eq_iterate, iterate_pdivStep_snd, pmod_eq_iterate]

/-- A step that fires lowers the remainder below `x^deg`. -/
theorem pmodStep_lt_log2 {m a : ℕ} (hm : m ≠ 0) (ha : a ≠ 0) (hd : pdeg m ≤ pdeg a) :
    a ^^^ m <<< (pdeg a - pdeg m) < 2 ^ pdeg a := by
  have h := pmodStep_lt hm (a := a) (k := a.log2) Nat.lt_log2_self
  have hc : (a != 0 && decide (pdeg a ≥ pdeg m)) = true := by simp [ha, hd]
  unfold pmodStep at h
  simp only [hc, ↓reduceIte] at h
  rcases h with h | h
  · exact h
  · exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hd)

/-- The invariant of long division: every quotient bit `i` already bounds the remainder below
`x^(i + deg b)`, and `a = q b + r`. -/
def DivInv (a b : ℕ) (s : ℕ × ℕ) : Prop :=
  (∀ i, s.1.testBit i = true → s.2 < 2 ^ (i + pdeg b)) ∧
    toPoly a = toPoly s.1 * toPoly b + toPoly s.2

/-- `pdivStep` keeps the invariant. -/
theorem divInv_pdivStep {a b : ℕ} (hb : b ≠ 0) {s : ℕ × ℕ} (h : DivInv a b s) :
    DivInv a b (pdivStep b s) := by
  obtain ⟨hbits, hpoly⟩ := h
  unfold pdivStep
  split_ifs with hc
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨hs0, hd⟩ := hc
    have hlt := pmodStep_lt_log2 hb hs0 hd
    -- The new quotient bit is not set yet: the remainder is at least `x^deg`.
    have hge : 2 ^ pdeg s.2 ≤ s.2 := (Nat.le_log2 hs0).1 le_rfl
    have hfree : s.1.testBit (pdeg s.2 - pdeg b) = false := by
      by_contra hc
      have := hbits _ (Bool.not_eq_false _ ▸ hc)
      rw [Nat.sub_add_cancel hd] at this
      omega
    have hor : s.1 ||| 1 <<< (pdeg s.2 - pdeg b) = s.1 ^^^ 1 <<< (pdeg s.2 - pdeg b) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hi : pdeg s.2 - pdeg b = i
      · subst hi; simp [hfree]
      · simp [hi]
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq] at hi
      rcases hi with hi | hi
      · exact lt_trans hlt (lt_of_le_of_lt hge (hbits i hi))
      · subst hi; rwa [Nat.sub_add_cancel hd]
    · rw [hor, hpoly, toPoly_xor, toPoly_xor, toPoly_shiftLeft, toPoly_shiftLeft, toPoly_one]
      have h2 : ∀ x : (ZMod 2)[X], x + x = 0 := fun x => CharTwo.add_self_eq_zero x
      linear_combination -(h2 (X ^ (pdeg s.2 - pdeg b) * toPoly b))
  · exact ⟨hbits, hpoly⟩

/-- Iterated `pdivStep` keeps the invariant. -/
theorem divInv_iterate {a b : ℕ} (hb : b ≠ 0) : ∀ n (s : ℕ × ℕ), DivInv a b s →
    DivInv a b ((pdivStep b)^[n] s)
  | 0, _, h => h
  | n + 1, s, h => by
    rw [Function.iterate_succ_apply]; exact divInv_iterate hb n _ (divInv_pdivStep hb h)

/-- **`pdivmod` divides**: for a nonzero `b`, `a = q b + r` with `r = pmod a b`. -/
theorem toPoly_pdivmod (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    toPoly a = toPoly (pdivmod a b).1 * toPoly b + toPoly (pdivmod a b).2 := by
  rw [pdivmod_eq_iterate]
  exact (divInv_iterate hb _ _ ⟨fun i h => by simp at h, by simp [toPoly_zero]⟩).2

/-- **`pdivmod`'s quotient is `a /ₘ b`.** -/
theorem toPoly_pdivmod_fst (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    toPoly (pdivmod a b).1 = toPoly a /ₘ toPoly b := by
  have hmonic := monic_toPoly hb
  have h := toPoly_pdivmod a hb
  rw [pdivmod_snd] at h
  have hdeg : (toPoly (pmod a b)).degree < (toPoly b).degree := by
    rw [toPoly_pmod hb]; exact Polynomial.degree_modByMonic_lt _ hmonic
  exact ((Polynomial.div_modByMonic_unique _ _ hmonic ⟨by rw [h, add_comm, mul_comm], hdeg⟩).1).symm

/-! ## The extended Euclidean inverse -/

/-- One step of `pinvmod`'s loop on `(r₀, r₁, s₀, s₁)`: divide `r₀` by a nonzero `r₁`, shift
the remainders and update the coefficients `s₀ ← s₁`, `s₁ ← s₀ + q s₁`. -/
def pinvStep (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if st.2.1 != 0 then
    (st.2.1, (pdivmod st.1 st.2.1).2, st.2.2.2,
      st.2.2.1 ^^^ pmul (pdivmod st.1 st.2.1).1 st.2.2.2)
  else st

/-- `pinvmod`'s loop is `pinvStep`, iterated `deg m + 2` times. -/
theorem pinvmod_eq_iterate (a m : ℕ) :
    pinvmod a m = pmod ((pinvStep)^[m.log2 + 2] (m, pmod a m, 0, 1)).2.2.1 m := by
  rw [show (pinvStep)^[m.log2 + 2] (m, pmod a m, 0, 1) =
      List.foldl (fun s _ => pinvStep s) (m, pmod a m, 0, 1) (List.range (m.log2 + 2)) by
    rw [List.foldl_const, List.length_range]]
  unfold pinvmod
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl

/-- The invariant of the extended Euclidean algorithm for `a` modulo `m`: `r₀ ≡ s₀ a` and
`r₁ ≡ s₁ a` modulo `m`, and `r₀`, `r₁` are coprime. -/
def EuclidInv (a m : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : Prop :=
  toPoly m ∣ toPoly st.1 + toPoly st.2.2.1 * toPoly a ∧
    toPoly m ∣ toPoly st.2.1 + toPoly st.2.2.2 * toPoly a ∧
    IsCoprime (toPoly st.1) (toPoly st.2.1)

/-- `pinvStep` keeps the invariant. -/
theorem euclidInv_pinvStep {a m : ℕ} {st : ℕ × ℕ × ℕ × ℕ} (h : EuclidInv a m st) :
    EuclidInv a m (pinvStep st) := by
  obtain ⟨r₀, r₁, s₀, s₁⟩ := st
  obtain ⟨h0, h1, hc⟩ := h
  by_cases hr : r₁ = 0
  · have : pinvStep (r₀, r₁, s₀, s₁) = (r₀, r₁, s₀, s₁) := by unfold pinvStep; simp [hr]
    rw [this]; exact ⟨h0, h1, hc⟩
  · have hstep : pinvStep (r₀, r₁, s₀, s₁) = (r₁, (pdivmod r₀ r₁).2, s₁,
        s₀ ^^^ pmul (pdivmod r₀ r₁).1 s₁) := by
      unfold pinvStep; simp [hr]
    have hdiv := toPoly_pdivmod r₀ hr
    rw [hstep]
    generalize (pdivmod r₀ r₁).1 = q at hdiv ⊢
    generalize (pdivmod r₀ r₁).2 = r at hdiv ⊢
    simp only at h0 h1 hc ⊢
    have h2 : ∀ x : (ZMod 2)[X], x + x = 0 := fun x => CharTwo.add_self_eq_zero x
    refine ⟨h1, ?_, ?_⟩
    · -- `r = r₀ + q r₁ ≡ (s₀ + q s₁) a`.
      have : toPoly r + toPoly (s₀ ^^^ pmul q s₁) * toPoly a =
          (toPoly r₀ + toPoly s₀ * toPoly a) + toPoly q * (toPoly r₁ + toPoly s₁ * toPoly a) := by
        rw [toPoly_xor, toPoly_pmul, hdiv]
        linear_combination -(h2 (toPoly q * toPoly r₁))
      rw [this]
      exact dvd_add h0 (dvd_mul_of_dvd_right h1 _)
    · rw [hdiv] at hc
      exact (IsCoprime.of_mul_add_right_left hc).symm

/-- Iterated `pinvStep` keeps the invariant. -/
theorem euclidInv_iterate {a m : ℕ} : ∀ n (st : ℕ × ℕ × ℕ × ℕ), EuclidInv a m st →
    EuclidInv a m ((pinvStep)^[n] st)
  | 0, _, h => h
  | n + 1, st, h => by
    rw [Function.iterate_succ_apply]; exact euclidInv_iterate n _ (euclidInv_pinvStep h)

/-- After `n` steps the second remainder is zero or below `2^(k - n)`. -/
theorem iterate_pinvStep_lt : ∀ n (st : ℕ × ℕ × ℕ × ℕ) k, st.2.1 < 2 ^ k →
    ((pinvStep)^[n] st).2.1 = 0 ∨ ((pinvStep)^[n] st).2.1 < 2 ^ (k - n)
  | 0, _, _, h => Or.inr (by simpa using h)
  | n + 1, st, k, h => by
    rw [Function.iterate_succ_apply]
    by_cases hr : st.2.1 = 0
    · left
      have hfix : pinvStep st = st := by unfold pinvStep; simp [hr]
      rw [hfix, Function.iterate_fixed hfix, hr]
    · have hnext : (pinvStep st).2.1 < 2 ^ (k - 1) := by
        have hstep : (pinvStep st).2.1 = pmod st.1 st.2.1 := by
          unfold pinvStep; simp [hr, pdivmod_snd]
        rw [hstep]
        refine lt_of_lt_of_le (pmod_lt hr) (Nat.pow_le_pow_right (by norm_num) ?_)
        have := (Nat.log2_lt hr).2 h
        unfold pdeg; omega
      rcases iterate_pinvStep_lt n _ (k - 1) hnext with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rwa [show k - 1 - n = k - (n + 1) by omega] at h')

/-- A unit of `F₂[x]` given by a natural number is `1`. -/
theorem eq_one_of_isUnit_toPoly {r : ℕ} (h : IsUnit (toPoly r)) : r = 1 := by
  obtain ⟨c, hc, hr⟩ := Polynomial.isUnit_iff.1 h
  have hc1 : c = 1 := by
    have : c ≠ 0 := hc.ne_zero
    generalize c = c at this ⊢
    fin_cases c
    · exact absurd rfl this
    · rfl
  apply toPoly_injective
  rw [← hr, hc1, map_one, toPoly_one]

/-- **`pinvmod` inverts**: for a nonzero `m` and `a` coprime to it, `a · pinvmod a m ≡ 1`
modulo `m`. -/
theorem dvd_toPoly_pinvmod {a m : ℕ} (hm : m ≠ 0) (hc : IsCoprime (toPoly a) (toPoly m)) :
    toPoly m ∣ toPoly a * toPoly (pinvmod a m) + 1 := by
  have hM := monic_toPoly hm
  -- The invariant holds at the start, and the second remainder reaches zero.
  have hstart : EuclidInv a m (m, pmod a m, 0, 1) := by
    refine ⟨by simp [toPoly_zero], ?_, ?_⟩
    · rw [toPoly_pmod hm, toPoly_one, one_mul]
      refine ⟨toPoly a /ₘ toPoly m, ?_⟩
      have h := Polynomial.modByMonic_add_div (toPoly a) (toPoly m)
      have h2 : ∀ x : (ZMod 2)[X], x + x = 0 := fun x => CharTwo.add_self_eq_zero x
      linear_combination h + h2 (toPoly a) - h2 (toPoly m * (toPoly a /ₘ toPoly m))
    · rw [toPoly_pmod hm]
      have h := Polynomial.modByMonic_add_div (toPoly a) (toPoly m)
      exact IsCoprime.of_add_mul_left_right (by rw [h]; exact hc.symm)
  obtain ⟨h0, -, hcop⟩ := euclidInv_iterate (m.log2 + 2) _ hstart
  have hzero : ((pinvStep)^[m.log2 + 2] (m, pmod a m, 0, 1)).2.1 = 0 := by
    rcases iterate_pinvStep_lt (m.log2 + 2) (m, pmod a m, 0, 1) (pdeg m) (pmod_lt hm) with h | h
    · exact h
    · unfold pdeg at h; simpa [show m.log2 - (m.log2 + 2) = 0 by omega] using h
  rw [hzero, toPoly_zero, isCoprime_zero_right] at hcop
  rw [eq_one_of_isUnit_toPoly hcop, toPoly_one] at h0
  rw [pinvmod_eq_iterate, toPoly_pmod hm]
  -- `a · (s₀ mod m) + 1 = (1 + s₀ a) + a · m · (s₀ /ₘ m)` in characteristic two.
  set s₀ := toPoly ((pinvStep)^[m.log2 + 2] (m, pmod a m, 0, 1)).2.2.1
  have h := Polynomial.modByMonic_add_div s₀ (toPoly m)
  have h2 : ∀ x : (ZMod 2)[X], x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have : toPoly a * (s₀ %ₘ toPoly m) + 1 = (1 + s₀ * toPoly a) +
      toPoly m * (toPoly a * (s₀ /ₘ toPoly m)) := by
    linear_combination toPoly a * h - h2 (toPoly a * toPoly m * (s₀ /ₘ toPoly m))
  rw [this]
  exact dvd_add h0 (dvd_mul_right _ _)

/-! ## Repeated squaring -/

/-- `xPow2k` iterates squaring modulo `f`. -/
theorem xPow2k_eq_iterate (f k : ℕ) :
    xPow2k f k = (fun b => pmulmod b b f)^[k] (pmod 2 f) := by
  rw [show (fun b => pmulmod b b f)^[k] (pmod 2 f) =
      List.foldl (fun b _ => pmulmod b b f) (pmod 2 f) (List.range k) by
    rw [List.foldl_const, List.length_range]]
  unfold xPow2k
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range',
    List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl

/-- **`xPow2k` is `x^(2^k)` modulo `f`**, for a nonzero `f`. -/
theorem toPoly_xPow2k {f : ℕ} (hf : f ≠ 0) (k : ℕ) :
    toPoly (xPow2k f k) = X ^ 2 ^ k %ₘ toPoly f := by
  -- The loop is `k` squarings modulo `f` of `x mod f`.
  have hM := monic_toPoly hf
  rw [xPow2k_eq_iterate]
  induction k with
  | zero => simp [toPoly_pmod hf, BinaryField.toPoly_two]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pmulmod, toPoly_pmod hf, toPoly_pmul, ih, pow_succ, pow_mul,
      sq, ← Polynomial.mul_modByMonic]

/-! ## Greatest common divisors -/

/-- One step of `pgcd`'s loop. -/
def pgcdStep (s : ℕ × ℕ) : ℕ × ℕ := if s.2 != 0 then (s.2, pmod s.1 s.2) else (s.1, s.2)

/-- `pgcd` iterates its step. -/
theorem pgcd_eq_iterate (a b : ℕ) : pgcd a b = (pgcdStep^[a.log2 + b.log2 + 3] (a, b)).1 := by
  -- The loop is a left fold over a range of the step.
  rw [show pgcdStep^[a.log2 + b.log2 + 3] (a, b) =
      List.foldl (fun s _ => pgcdStep s) (a, b) (List.range (a.log2 + b.log2 + 3)) by
    rw [List.foldl_const, List.length_range]]
  unfold pgcd
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl

/-- **A `pgcd` of one certifies coprimality**: each step keeps coprimality of the pair, read
backwards, and a pair whose first entry is `1` is coprime. No bound on the loop is needed. -/
theorem isCoprime_of_pgcd_eq_one {a b : ℕ} (h : pgcd a b = 1) :
    IsCoprime (toPoly a) (toPoly b) := by
  have hstep : ∀ s : ℕ × ℕ, IsCoprime (toPoly (pgcdStep s).1) (toPoly (pgcdStep s).2) →
      IsCoprime (toPoly s.1) (toPoly s.2) := by
    rintro ⟨x, y⟩ hc
    by_cases hy : y = 0
    · simpa [pgcdStep, hy] using hc
    · have hy' : (y != 0) = true := by simpa using hy
      simp only [pgcdStep, hy', ↓reduceIte, toPoly_pmod hy] at hc
      have hd := Polynomial.modByMonic_add_div (toPoly x) (toPoly y)
      have := IsCoprime.add_mul_left_left hc.symm (toPoly x /ₘ toPoly y)
      rw [hd] at this
      exact this
  have hiter : ∀ n (s : ℕ × ℕ), IsCoprime (toPoly (pgcdStep^[n] s).1)
      (toPoly (pgcdStep^[n] s).2) → IsCoprime (toPoly s.1) (toPoly s.2) := by
    intro n
    induction n with
    | zero => intro s hs; exact hs
    | succ n ih => intro s hs; exact hstep s (ih _ hs)
  rw [pgcd_eq_iterate] at h
  refine hiter (a.log2 + b.log2 + 3) (a, b) ?_
  rw [h, toPoly_one]
  exact isCoprime_one_left

/-! ## Rabin's irreducibility test -/

/-- Every prime divisor of a positive `n` is listed by `primeFactors`. -/
theorem mem_primeFactors {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    p ∈ primeFactors n := by
  rw [primeFactors, List.mem_filter, List.mem_range]
  refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn), ?_⟩
  refine decide_eq_true ⟨hp.two_le, Nat.mod_eq_zero_of_dvd hpn, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  refine decide_eq_true ?_
  rw [bne_iff_ne, ne_eq]
  by_cases h2 : d < 2
  · exact Or.inl h2
  · refine Or.inr fun hmod => ?_
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;>
      [omega; exact absurd (List.mem_range.1 hd) (by omega)]

/-- **`isIrreducible` is correct**: a number it accepts is an irreducible polynomial over
`F₂`. Degree one is irreducible outright; otherwise the repeated-squaring check gives
`f ∣ x^(2^n) - x` and the `pgcd` checks give coprimality to `x^(2^(n/p)) - x` for every prime
`p ∣ n`, which is Rabin's test. -/
theorem irreducible_of_isIrreducible {f : ℕ} (h : isIrreducible f = true) :
    Irreducible (toPoly f) := by
  unfold isIrreducible at h
  by_cases hf2 : f < 2
  · simp [hf2] at h
  have hf : f ≠ 0 := by omega
  have hM := monic_toPoly hf
  have hdeg : (toPoly f).natDegree = pdeg f := natDegree_toPoly hf
  have hpos : 0 < pdeg f := by unfold pdeg; exact (Nat.le_log2 hf).2 (by omega)
  simp only [hf2, ↓reduceIte] at h
  by_cases h1 : pdeg f = 1
  · exact Polynomial.irreducible_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree hM.ne_zero, hdeg, h1]; rfl)
  simp only [h1, ↓reduceIte] at h
  by_cases hodd : f % 2 = 0
  · simp [hodd] at h
  simp only [hodd, ↓reduceIte] at h
  by_cases hsq : (xPow2k f (pdeg f) != pmod 2 f) = true
  · simp [hsq] at h
  simp only [hsq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, beq_iff_eq] at h
  have hsq' : xPow2k f (pdeg f) = pmod 2 f := by simpa using hsq
  rw [← hdeg] at hpos
  refine irreducible_of_rabin hpos ?_ fun p hp hpn => ?_
  · -- `x^(2^n)` and `x` agree modulo `f`.
    have := congrArg toPoly hsq'
    rw [toPoly_xPow2k hf, toPoly_pmod hf, BinaryField.toPoly_two] at this
    rw [hdeg, ← Polynomial.modByMonic_eq_zero_iff_dvd hM, Polynomial.sub_modByMonic, this, sub_self]
  · -- The certificate's residue is `x^(2^(n/p)) - x` modulo `f`.
    rw [hdeg] at hpn ⊢
    have hc := isCoprime_of_pgcd_eq_one (h p (mem_primeFactors (by omega) hp hpn))
    refine isCoprime_of_modByMonic_eq hc ?_
    rw [toPoly_pmod hf, toPoly_xor, toPoly_xPow2k hf, BinaryField.toPoly_two]
    refine Polynomial.modByMonic_eq_of_dvd_sub hM ?_
    set A := X ^ 2 ^ (pdeg f / p) %ₘ toPoly f + X
    obtain ⟨c1, hc1⟩ := Polynomial.dvd_modByMonic_sub A (toPoly f)
    obtain ⟨c2, hc2⟩ := Polynomial.dvd_modByMonic_sub (X ^ 2 ^ (pdeg f / p) : (ZMod 2)[X])
      (toPoly f)
    have h2 : ∀ x : (ZMod 2)[X], x + x = 0 := fun x => CharTwo.add_self_eq_zero x
    refine ⟨c1 + c2, ?_⟩
    simp only [A] at hc1 ⊢
    linear_combination hc1 + hc2 + h2 X

end Crt
