/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Vole
public import Assay.BinaryField.Algebra
public import Assay.BinaryField.Words
import Mathlib.Tactic.Ring

/-!
# Word-level bit helpers

The executable helpers read 64-bit words for speed: `FAEST.Crt.parity` XORs the words of a
number and folds the result, `FAEST.Crt.bits` lists the set bits word by word. This file
proves what they compute, and what the table product and the column transpose built on them
compute.

## Main results

* `FAEST.parity_xor`, `FAEST.parity_and_two_pow` — `parity` is XOR-linear, and reads bit `j`
  of a word masked to that bit.
* `FAEST.testBit_matMulTbl`, `FAEST.matMulTbl_xor` — bit `j` of `matMulTbl` is the parity of
  table row `j` on the input; it is XOR-linear.
* `FAEST.mem_bits` — `bits x` lists exactly the set bits of `x`.
* `FAEST.columnsOf_spec` — bit `r` of column `x` is bit `x` of row `r`.
-/

@[expose] public section

namespace FAEST

open Crt Assay

/-- The parity of a word is XOR-linear. -/
theorem parity64_xor (a b : UInt64) : parity64 (a ^^^ b) = (parity64 a ^^ parity64 b) := by
  unfold parity64
  simp only [uint64_xor_xor_shiftRight, uint64_xor_and_one_beq_one]

/-- The parity of the zero word. -/
theorem parity64_zero : parity64 0 = false := by decide

/-- The XOR of the first `K` 64-bit words of `x`. -/
def wordsXor (x K : ℕ) : UInt64 :=
  (List.range K).foldl (fun acc t => acc ^^^ ((x >>> (64 * t)) % 2 ^ 64).toUInt64) 0

/-- `parity`'s loop after `K` words. -/
theorem parity_loop (x K : ℕ) :
    (List.range K).foldl (fun (s : UInt64 × ℕ) _ => (s.1 ^^^ (s.2 % 2 ^ 64).toUInt64, s.2 >>> 64))
      (0, x) = (wordsXor x K, x >>> (64 * K)) := by
  induction K with
  | zero => simp [wordsXor]
  | succ K ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, wordsXor, List.range_succ, List.foldl_append]
    refine Prod.ext rfl ?_
    show x >>> (64 * K) >>> 64 = x >>> (64 * (K + 1))
    rw [← Nat.shiftRight_add, Nat.mul_succ]

/-- `parity` is the parity of the XOR of its words. -/
theorem parity_eq (x : ℕ) : parity x = parity64 (wordsXor x (x.log2 / 64 + 1)) := by
  unfold parity
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, map_pure,
    List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [parity_loop]; rfl

/-- The XOR of words is XOR-linear. -/
theorem wordsXor_xor (a b K : ℕ) : wordsXor (a ^^^ b) K = wordsXor a K ^^^ wordsXor b K := by
  induction K with
  | zero => simp [wordsXor]
  | succ K ih =>
    simp only [wordsXor, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow, toUInt64_xor]
    apply UInt64.toBitVec_inj.1
    simp only [UInt64.toBitVec_xor]
    ac_rfl

/-- Words above `x`'s length add nothing. -/
theorem wordsXor_add (x K m : ℕ) (hx : x < 2 ^ (64 * K)) : wordsXor x (K + m) = wordsXor x K := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [wordsXor, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]
    have h0 : x >>> (64 * (K + m)) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h0]
    apply UInt64.toBitVec_inj.1
    simp

/-- `parity` and `bits` read all of `x`. -/
theorem lt_words (x : ℕ) : x < 2 ^ (64 * (x.log2 / 64 + 1)) := by
  have h1 := Nat.lt_log2_self (n := x)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))

/-- `parity` reads any number of words that covers `x`. -/
theorem parity_eq_wordsXor (x K : ℕ) (hx : x < 2 ^ (64 * K)) : parity x = parity64 (wordsXor x K) := by
  rw [parity_eq]
  rcases le_total (x.log2 / 64 + 1) K with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [wordsXor_add _ _ _ (lt_words x)]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm, wordsXor_add _ _ _ hx]

/-- `parity` is XOR-linear. -/
theorem parity_xor (a b : ℕ) : parity (a ^^^ b) = (parity a ^^ parity b) := by
  obtain ⟨K, hK⟩ : ∃ K, a < 2 ^ (64 * K) ∧ b < 2 ^ (64 * K) :=
    ⟨max (a.log2 / 64 + 1) (b.log2 / 64 + 1),
      lt_of_lt_of_le (lt_words a) (Nat.pow_le_pow_right (by omega) (by omega)),
      lt_of_lt_of_le (lt_words b) (Nat.pow_le_pow_right (by omega) (by omega))⟩
  rw [parity_eq_wordsXor _ K (Nat.xor_lt_two_pow hK.1 hK.2), parity_eq_wordsXor _ K hK.1,
    parity_eq_wordsXor _ K hK.2, wordsXor_xor, parity64_xor]

/-- The parity of `0`. -/
theorem parity_zero : parity 0 = false := by
  rw [parity_eq_wordsXor 0 0 (by decide)]; decide

/-- The parity of each one-bit word is odd. -/
theorem parity64_two_pow : ∀ r : Fin 64, parity64 ((2 ^ r.val : ℕ).toUInt64) = true := by decide

/-- The words of `2^j` below the one that holds its bit are zero. -/
theorem wordsXor_two_pow_low (j : ℕ) : ∀ K ≤ j / 64, wordsXor (2 ^ j) K = 0
  | 0, _ => rfl
  | K + 1, hK => by
    simp only [wordsXor, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show (List.range K).foldl _ 0 = wordsXor (2 ^ j) K from rfl,
      wordsXor_two_pow_low j K (by omega)]
    have : (2 ^ j >>> (64 * K)) % 2 ^ 64 = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by omega),
        show j - 64 * K = 64 + (j - 64 * K - 64) by omega, pow_add, Nat.mul_mod_right]
    rw [this]; rfl

/-- A single set bit has odd parity. -/
theorem parity_two_pow (j : ℕ) : parity (2 ^ j) = true := by
  -- Only the word `j / 64` is nonzero, and it is `2^(j % 64)`.
  have hx : 2 ^ j < 2 ^ (64 * (j / 64 + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [parity_eq_wordsXor _ _ hx]
  simp only [wordsXor, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show (List.range (j / 64)).foldl _ 0 = wordsXor (2 ^ j) (j / 64) from rfl,
    wordsXor_two_pow_low j _ le_rfl]
  have : (2 ^ j >>> (64 * (j / 64))) % 2 ^ 64 = 2 ^ (j % 64) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by omega),
      show j - 64 * (j / 64) = j % 64 by omega]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega)))
  rw [this]
  simpa using parity64_two_pow ⟨j % 64, Nat.mod_lt _ (by omega)⟩

/-- The parity of `x` masked to bit `j` is bit `j` of `x`. -/
theorem parity_and_two_pow (x j : ℕ) : parity (x &&& 2 ^ j) = x.testBit j := by
  have h : x &&& 2 ^ j = if x.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hij : j = i
    · subst hij; cases x.testBit j <;> simp
    · cases x.testBit j <;> simp [hij]
  rw [h]
  cases x.testBit j
  · exact parity_zero
  · exact parity_two_pow j

/-- Bit `j` of `matMulTbl`: the parity of row `j` of the table on `src`, for `j < cols`. -/
theorem testBit_matMulTbl (table : Array ℕ) (src cols j : ℕ) :
    (matMulTbl table src cols).testBit j = (decide (j < cols) && parity (table[j]! &&& src)) := by
  unfold matMulTbl
  induction cols with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with h
    · rw [Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hj : j = n
      · subst hj; simp [h]
      · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
        · have h1 : ¬ n ≤ j := by omega
          have h2 : j < n + 1 := by omega
          simp [hlt, h1, h2]
        · have h1 : ¬ j < n := by omega
          have h2 : ¬ j < n + 1 := by omega
          have h3 : Nat.testBit 1 (j - n) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h1, h2, h3]
    · rw [ih]
      by_cases hj : j = n
      · subst hj; simp [h]
      · have : (decide (j < n + 1)) = decide (j < n) := by
          by_cases hj' : j < n <;> simp [hj'] <;> omega
        rw [this]

/-- `matMulTbl` is XOR-linear in its input. -/
theorem matMulTbl_xor (table : Array ℕ) (a b cols : ℕ) :
    matMulTbl table (a ^^^ b) cols = matMulTbl table a cols ^^^ matMulTbl table b cols := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_matMulTbl, testBit_matMulTbl, testBit_matMulTbl,
    Nat.and_xor_distrib_left, parity_xor]
  cases decide (j < cols) <;> simp

/-- The bit test of `bits` reads bit `b` of the word. -/
theorem wordBit (y b : ℕ) (hb : b < 64) :
    (((y % 2 ^ 64).toUInt64 >>> b.toUInt64 &&& 1 != 0) = true) ↔ y.testBit b = true := by
  have hn : ((y % 2 ^ 64).toUInt64 >>> b.toUInt64 &&& 1).toNat = (y >>> b) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', show UInt64.toNat 1 = 1 from rfl,
      Nat.and_one_is_mod]
    have key : ∀ z : ℕ, z >>> b % 2 = if z.testBit b then 1 else 0 := fun z => by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (z >>> b) with h | h <;> simp [h]
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (lt_trans hb (by decide)), Nat.mod_eq_of_lt hb, key, key,
      Nat.testBit_mod_two_pow]
    simp [hb]
  have hz : ∀ z : UInt64, (z != 0) = true ↔ z.toNat ≠ 0 := fun z => by
    simp [← UInt64.toNat_inj]
  rw [hz, hn]
  rcases Nat.mod_two_eq_zero_or_one (y >>> b) with h | h <;>
    simp [h, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]

/-- `bits`'s inner loop over the 64 bits of one word. -/
theorem mem_inner (y base : ℕ) (out : Array ℕ) (n : ℕ) (hn : n ≤ 64) (j : ℕ) :
    j ∈ (List.foldl (fun o a => if ((y % 2 ^ 64).toUInt64 >>> a.toUInt64 &&& 1 != 0) = true then
        o.push (base + a) else o) out (List.range n)).toList ↔
      j ∈ out.toList ∨ (base ≤ j ∧ j < base + n ∧ y.testBit (j - base) = true) := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with h
    · rw [Array.toList_push, List.mem_append, ih (by omega), List.mem_singleton,
        wordBit y n (by omega)] at *
      constructor
      · rintro ((h1 | ⟨h2, h3, h4⟩) | rfl)
        · exact Or.inl h1
        · exact Or.inr ⟨h2, by omega, h4⟩
        · exact Or.inr ⟨by omega, by omega, by simpa using h⟩
      · rintro (h1 | ⟨h2, h3, h4⟩)
        · exact Or.inl (Or.inl h1)
        · by_cases hj : j < base + n
          · exact Or.inl (Or.inr ⟨h2, hj, h4⟩)
          · exact Or.inr (by omega)
    · rw [ih (by omega)]
      rw [wordBit y n (by omega)] at h
      constructor
      · rintro (h1 | ⟨h2, h3, h4⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h2, by omega, h4⟩
      · rintro (h1 | ⟨h2, h3, h4⟩)
        · exact Or.inl h1
        · by_cases hj : j < base + n
          · exact Or.inr ⟨h2, hj, h4⟩
          · exfalso; apply h; rw [show n = j - base by omega]; exact h4

/-- One word of `bits`. -/
def bitsStep (b : Array ℕ × ℕ × ℕ) : Array ℕ × ℕ × ℕ :=
  if ((b.2.1 % 2 ^ 64).toUInt64 != (0 : UInt64)) = true then
    (List.foldl (fun o a =>
        if ((b.2.1 % 2 ^ 64).toUInt64 >>> a.toUInt64 &&& 1 != 0) = true then o.push (b.2.2 + a)
        else o) b.1 (List.range 64), b.2.1 >>> 64, b.2.2 + 64)
  else (b.1, b.2.1 >>> 64, b.2.2 + 64)

/-- `bits`'s loop after `K` words: the set bits below `64 K`. -/
theorem bits_loop (x K j : ℕ) :
    (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0) (List.range K)).2.1 =
        x >>> (64 * K) ∧
      (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0) (List.range K)).2.2 = 64 * K ∧
      (j ∈ (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0) (List.range K)).1.toList ↔
        j < 64 * K ∧ x.testBit j = true) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show List.range (K + 1) = List.range K ++ [K] from List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0) (List.range K) = s at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    have hy : s.2.1 >>> 64 = x >>> (64 * (K + 1)) := by rw [h1, ← Nat.shiftRight_add, Nat.mul_succ]
    have hbit : ∀ b, b < 64 → (s.2.1.testBit b = x.testBit (64 * K + b)) := fun b _ => by
      rw [h1, Nat.testBit_shiftRight]
    unfold bitsStep
    split_ifs with hw
    · refine ⟨hy, by rw [h2]; ring, ?_⟩
      rw [mem_inner _ _ _ 64 le_rfl, h3, h2]
      constructor
      · rintro (⟨ha, hb⟩ | ⟨ha, hb, hc⟩)
        · exact ⟨by omega, hb⟩
        · refine ⟨by omega, ?_⟩
          rw [hbit _ (by omega), show 64 * K + (j - 64 * K) = j by omega] at hc; exact hc
      · rintro ⟨ha, hb⟩
        by_cases hj : j < 64 * K
        · exact Or.inl ⟨hj, hb⟩
        · refine Or.inr ⟨by omega, by omega, ?_⟩
          rw [hbit _ (by omega), show 64 * K + (j - 64 * K) = j by omega]; exact hb
    · refine ⟨hy, by rw [h2]; ring, ?_⟩
      rw [h3]
      constructor
      · rintro ⟨ha, hb⟩; exact ⟨by omega, hb⟩
      · rintro ⟨ha, hb⟩
        refine ⟨?_, hb⟩
        by_contra hj
        have hw' := (wordBit s.2.1 (j - 64 * K) (by omega)).2 (by
          rw [hbit _ (by omega), show 64 * K + (j - 64 * K) = j by omega]; exact hb)
        simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hw
        rw [hw] at hw'
        have h0 : ∀ t : UInt64, ((0 : UInt64) >>> t &&& 1 != 0) = false := fun t => by
          apply Bool.eq_false_iff.2
          simp [UInt64.zero_shiftRight]
        rw [h0] at hw'
        exact absurd hw' (by decide)

/-- `bits x` lists exactly the set bits of `x`. -/
theorem mem_bits (x j : ℕ) : j ∈ bits x ↔ x.testBit j = true := by
  have hn : bits x = (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0)
      (List.range (x.log2 / 64 + 1))).1.toList := by
    unfold bits
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp,
      List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Assay.ite_pure_yield, id_map_eq_pure]
    rfl
  rw [hn, (bits_loop x _ j).2.2]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_words x) (Nat.pow_le_pow_right (by omega)
      (by omega)))] at h
    exact absurd h (by decide)

/-- `columnsOf`'s inner loop over the set bits of one row. -/
theorem columns_inner (n r : ℕ) (L : List ℕ) (cols : Array ℕ) :
    (L.foldl (fun c x => if x < n then c.modify x (· ||| (1 <<< r)) else c) cols).size = cols.size ∧
      ∀ x r', ((L.foldl (fun c x => if x < n then c.modify x (· ||| (1 <<< r)) else c) cols)[x]!).testBit r' =
        (cols[x]!.testBit r' || (decide (r' = r) && decide (x < n) && decide (x < cols.size) && decide (x ∈ L))) := by
  induction L generalizing cols with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if a < n then cols.modify a (· ||| (1 <<< r)) else cols)
    have hsz : (if a < n then cols.modify a (· ||| (1 <<< r)) else cols).size = cols.size := by
      split_ifs <;> simp
    refine ⟨by rw [h1, hsz], fun x r' => ?_⟩
    rw [h2, hsz]
    split_ifs with ha
    · rw [getElem!_modify_eq_ite]
      by_cases hxa : x = a
      · subst hxa
        by_cases hx : x < cols.size
        · simp only [hx, and_self, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hr : r' = r
          · subst hr; simp [ha, hx]
          · simp only [hr, decide_false, Bool.false_and, Bool.or_false]
            have h1 : Nat.testBit 1 (r' - r) = false ∨ r' < r := by
              rcases Nat.lt_or_gt_of_ne hr with h | h
              · exact Or.inr h
              · exact Or.inl (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega) (by omega))))
            rcases h1 with h1 | h1
            · simp [h1]
            · simp [show ¬ r ≤ r' by omega]
        · simp [hx]
      · simp [hxa]
    · by_cases hxa : x = a
      · subst hxa; simp [ha]
      · simp [hxa]

/-- `columnsOf rows n` has `n` entries, and bit `r` of column `x` is bit `x` of row `r`. -/
theorem columnsOf_spec (rows : Array ℕ) (n : ℕ) :
    (columnsOf rows n).size = n ∧ ∀ x r, ((columnsOf rows n)[x]!).testBit r =
      (decide (x < n) && decide (r < rows.size) && rows[r]!.testBit x) := by
  have hn : columnsOf rows n = (List.range rows.size).foldl (fun (c : Array ℕ) r => (bits rows[r]!).foldl
      (fun (c : Array ℕ) x => if x < n then c.modify x (· ||| (1 <<< r)) else c) c) (Array.replicate n 0) := by
    unfold columnsOf
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp,
      List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Assay.ite_pure_yield, id_map_eq_pure]
    rfl
  rw [hn]
  suffices h : ∀ k, ((List.range k).foldl (fun (c : Array ℕ) r => (bits rows[r]!).foldl
      (fun (c : Array ℕ) x => if x < n then c.modify x (· ||| (1 <<< r)) else c) c) (Array.replicate n 0)).size = n ∧
      ∀ x r, (((List.range k).foldl (fun (c : Array ℕ) r => (bits rows[r]!).foldl
        (fun (c : Array ℕ) x => if x < n then c.modify x (· ||| (1 <<< r)) else c) c) (Array.replicate n 0))[x]!).testBit r =
        (decide (x < n) && decide (r < k) && rows[r]!.testBit x) from h rows.size
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, fun x r => ?_⟩
    by_cases hx : x < n
    · simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hx]
    · simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hx]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h3, h4⟩ := columns_inner n k (bits rows[k]!) _
    refine ⟨by rw [h3, h1], fun x r => ?_⟩
    rw [h4, h2, h1]
    simp only [decide_eq_decide.2 (mem_bits rows[k]! x)]
    by_cases hr : r = k
    · subst hr; by_cases hx : x < n <;> simp [hx]
    · have : decide (r < k + 1) = decide (r < k) := by
        by_cases h : r < k <;> simp [h] <;> omega
      rw [this]; simp [hr]

end FAEST
