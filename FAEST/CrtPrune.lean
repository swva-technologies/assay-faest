/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtAssembly
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# Pruning the gates

`Crt.prune` drops gates with a zero form, maps duplicate gates to their first occurrence and
drops unused gates, renumbering the rest. This file proves that it keeps every output row's
value.

## Main results

* `FAEST.Crt.prune_eq` — `prune` as folds, with `canonOf` the first gate with the same forms.
* `FAEST.Crt.parity_prune` — after pruning, each gate row has the same parity on the gate
  products.
-/

@[expose] public section

namespace FAEST.Crt
open Assay

/-- One step of `prune`'s renumbering loop: a kept gate gets the next index. -/
def pruneStep (f g : Array ℕ) (P : ℕ → Bool) (s : Array ℕ × Array ℕ × Array ℕ) (i : ℕ) :
    Array ℕ × Array ℕ × Array ℕ :=
  if P i then (s.1.set! i s.2.1.size, s.2.1.push f[i]!, s.2.2.push g[i]!) else s

/-- The renumbering loop of `prune` is a fold of `pruneStep`. -/
theorem forIn_pruneStep (f g : Array ℕ) (P : ℕ → Bool) (L : List ℕ)
    (init : Array ℕ × Array ℕ × Array ℕ) :
    forIn (m := Id) L init (fun i s => if P i = true then
      ForInStep.yield (s.1.set! i s.2.1.size, s.2.1.push f[i]!, s.2.2.push g[i]!)
      else ForInStep.yield (s.1, s.2.1, s.2.2)) = L.foldl (pruneStep f g P) init := by
  rw [← forIn_id_yield_eq_foldl]
  congr 1
  funext i s
  unfold pruneStep
  split <;> rfl

/-- After the first `k` indices, the kept gates' forms are listed in order, and kept gate `i`
has index the number of kept gates before it. -/
theorem foldl_pruneStep (f g : Array ℕ) (P : ℕ → Bool) (n : ℕ) : ∀ k,
    let s := (List.range k).foldl (pruneStep f g P) (Array.replicate n 0, #[], #[])
    s.1.size = n ∧ s.2.1 = (((List.range k).filter P).map (f[·]!)).toArray ∧
      s.2.2 = (((List.range k).filter P).map (g[·]!)).toArray ∧
      ∀ i < k, P i = true → i < n → s.1[i]! = ((List.range i).filter P).length
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := foldl_pruneStep f g P n k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.filter_append]
    generalize (List.range k).foldl (pruneStep f g P) (Array.replicate n 0, #[], #[]) = s at *
    unfold pruneStep
    by_cases hP : P k
    · simp only [hP, ↓reduceIte, Array.size_set!, h1, List.filter_cons_of_pos hP,
        List.filter_nil, List.map_append, List.map_cons, List.map_nil, true_and]
      refine ⟨by rw [h2]; simp, by rw [h3]; simp, fun i hi hPi hin => ?_⟩
      by_cases hik : i = k
      · subst hik
        rw [Array.getElem!_set!_self _ _ _ (by omega), h2]; simp
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hik)]
        exact h4 i (by omega) hPi hin
    · simp only [hP, Bool.false_eq_true, ↓reduceIte, List.filter_cons_of_neg hP, List.filter_nil,
        List.append_nil]
      refine ⟨h1, h2, h3, fun i hi hPi hin => h4 i ?_ hPi hin⟩
      by_cases hik : i = k
      · subst hik; exact absurd hPi hP
      · omega

/-- Reading the set bits of one word appends new, distinct indices. -/
theorem inner_nodup (y base : ℕ) (out : Array ℕ) (hnd : out.toList.Nodup)
    (hlt : ∀ x ∈ out.toList, x < base) : ∀ n,
    (List.foldl (fun o a => if ((y % 2 ^ 64).toUInt64 >>> a.toUInt64 &&& 1 != 0) = true then
        o.push (base + a) else o) out (List.range n)).toList.Nodup ∧
      ∀ x ∈ (List.foldl (fun o a => if ((y % 2 ^ 64).toUInt64 >>> a.toUInt64 &&& 1 != 0) = true
        then o.push (base + a) else o) out (List.range n)).toList, x < base + n
  | 0 => ⟨hnd, fun x hx => by have := hlt x hx; simp; omega⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := inner_nodup y base out hnd hlt n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs
    · rw [Array.toList_push]
      refine ⟨List.nodup_append.2 ⟨h1, List.nodup_singleton _, ?_⟩, ?_⟩
      · intro a ha b hb; rw [List.mem_singleton] at hb; have := h2 a ha; omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := h2 x hx; omega
        · rw [List.mem_singleton] at hx; omega
    · exact ⟨h1, fun x hx => by have := h2 x hx; omega⟩

/-- `bits x` lists each set bit once. -/
theorem nodup_bits (x : ℕ) : (bits x).Nodup := by
  have hn : bits x = (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0)
      (List.range (x.log2 / 64 + 1))).1.toList := by
    unfold bits
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp,
      List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Assay.ite_pure_yield, id_map_eq_pure]
    rfl
  rw [hn]
  suffices ∀ K, (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0)
      (List.range K)).1.toList.Nodup by exact this _
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have hb := (bits_loop x K 0).2.1
    have hlt : ∀ j ∈ (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0)
        (List.range K)).1.toList, j < 64 * K := fun j hj => ((bits_loop x K j).2.2.1 hj).1
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0) (List.range K) = s
      at ih hb hlt ⊢
    unfold bitsStep
    split_ifs
    · rw [← hb] at hlt
      exact (inner_nodup _ _ _ ih hlt 64).1
    · exact ih

/-- The first gate with the same forms as gate `i`. -/
def canonOf (f g : Array ℕ) (i : ℕ) : ℕ :=
  ((List.range (i + 1)).find? fun j => f[j]! == f[i]! && g[j]! == g[i]!).getD i

/-- The canonical gate of `i` has the same forms and comes no later. -/
theorem canonOf_spec (f g : Array ℕ) (i : ℕ) :
    f[canonOf f g i]! = f[i]! ∧ g[canonOf f g i]! = g[i]! ∧ canonOf f g i ≤ i := by
  unfold canonOf
  match h : (List.range (i + 1)).find? fun j => f[j]! == f[i]! && g[j]! == g[i]! with
  | some j =>
    have hp := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [Option.getD_some, List.mem_range] at hm ⊢
    exact ⟨hp.1, hp.2, by omega⟩
  | none => simp

/-- `prune` with its loops as folds. -/
theorem prune_eq (f g wg : Array ℕ) : prune f g wg =
    let wg1 := wg.map fun row => (bits row).foldl (fun nr i =>
      if f[i]! == 0 || g[i]! == 0 then nr else nr ^^^ (1 <<< canonOf f g i)) 0
    let used := wg1.foldl (· ||| ·) 0
    let st := (List.range f.size).foldl (pruneStep f g used.testBit)
      (Array.replicate f.size 0, #[], #[])
    (st.2.1, st.2.2, wg1.map fun row => (bits row).foldl (fun nr i => nr ||| (1 <<< st.1[i]!)) 0)
    := by
  have hcanon : (fun nr i => if (f[i]! == 0 || g[i]! == 0) = true then nr else
      nr ^^^ 1 <<< ((Array.range f.size).map fun i =>
        ((List.range (i + 1)).find? fun j => f[j]! == f[i]! && g[j]! == g[i]!).getD i)[i]!) =
      fun nr i => if (f[i]! == 0 || g[i]! == 0) = true then nr else
        nr ^^^ (1 <<< canonOf f g i) := by
    funext nr i
    by_cases hi : i < f.size
    · rw [getElem!_pos ((Array.range f.size).map fun i =>
        ((List.range (i + 1)).find? fun j => f[j]! == f[i]! && g[j]! == g[i]!).getD i) i
        (by simpa using hi)]
      simp [canonOf]
    · rw [getElem!_neg f i hi]; simp
  unfold prune
  simp only [Id.run, bind, pure, Std.Legacy.Range.forIn_eq_forIn_range', forIn_pruneStep,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range',
    hcanon]

/-- The gate mask of forms `f`, `g` on `u` and `d`. -/
def gateMaskOf (f g : Array ℕ) (u d : ℕ) : ℕ :=
  (List.range f.size).foldl (fun gm i =>
    if parity (f[i]! &&& u) && parity (g[i]! &&& d) then gm ||| (1 <<< i) else gm) 0

/-- Bit `k` of the gate mask is the product of gate `k`'s two forms. -/
theorem testBit_gateMaskOf (f g : Array ℕ) (u d k : ℕ) :
    (gateMaskOf f g u d).testBit k =
      (decide (k < f.size) && (parity (f[k]! &&& u) && parity (g[k]! &&& d))) :=
  testBit_foldl_setBits _ _ _

/-- The parity of a masked conditional XOR fold, term by term. -/
theorem parity_and_foldl_ite (R : ℕ) (B : ℕ → Bool) (v : ℕ → ℕ) : ∀ (L : List ℕ) (a : ℕ),
    parity (R &&& L.foldl (fun nr i => if B i then nr else nr ^^^ v i) a) =
      L.foldl (fun acc i => acc ^^ (!B i && parity (R &&& v i))) (parity (R &&& a))
  | [], _ => rfl
  | i :: L, a => by
    rw [List.foldl_cons, parity_and_foldl_ite R B v L, List.foldl_cons]
    congr 1
    cases hB : B i
    · simp [Nat.and_xor_distrib_left, parity_xor]
    · simp

/-- A conditional XOR fold of values below `2^n` stays below `2^n`. -/
theorem foldl_ite_xor_lt {n : ℕ} (B : ℕ → Bool) (v : ℕ → ℕ) : ∀ (L : List ℕ),
    (∀ i ∈ L, B i = false → v i < 2 ^ n) → ∀ a, a < 2 ^ n →
      L.foldl (fun nr i => if B i then nr else nr ^^^ v i) a < 2 ^ n
  | [], _, _, ha => ha
  | i :: L, h, a, ha => by
    rw [List.foldl_cons]
    apply foldl_ite_xor_lt B v L (fun j hj => h j (by simp [hj]))
    cases hB : B i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.xor_lt_two_pow ha (h i (by simp) hB)
    · simpa using ha

/-- The parity of a masked XOR fold, term by term. -/
theorem parity_and_foldl_xor (R : ℕ) (v : ℕ → ℕ) : ∀ (L : List ℕ) (a : ℕ),
    parity (R &&& L.foldl (fun acc i => acc ^^^ v i) a) =
      L.foldl (fun acc i => acc ^^ parity (R &&& v i)) (parity (R &&& a))
  | [], _ => rfl
  | i :: L, a => by
    rw [List.foldl_cons, parity_and_foldl_xor R v L, List.foldl_cons, Nat.and_xor_distrib_left,
      parity_xor]

/-- Merging duplicate gates and dropping zero ones keeps the parity of a row on the gates. -/
theorem parity_mergeRow (f g : Array ℕ) (u d row : ℕ) :
    parity ((bits row).foldl (fun nr i => if (f[i]! == 0 || g[i]! == 0) then nr
      else nr ^^^ (1 <<< canonOf f g i)) 0 &&& gateMaskOf f g u d) =
      parity (row &&& gateMaskOf f g u d) := by
  rw [Nat.and_comm, parity_and_foldl_ite, Nat.and_zero, parity_zero, Nat.and_comm row,
    parity_and_eq_foldl]
  refine List.foldl_ext _ _ _ fun _ i _ => congrArg (_ ^^ ·) ?_
  rw [Nat.one_shiftLeft, parity_and_two_pow, testBit_gateMaskOf, testBit_gateMaskOf]
  by_cases hB : (f[i]! == 0 || g[i]! == 0) = true
  · rw [hB, Bool.not_true, Bool.false_and]
    simp only [Bool.or_eq_true, beq_iff_eq] at hB
    rcases hB with h | h <;> simp [h, Nat.zero_and, parity_zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hB
    have hi : i < f.size := by
      by_contra h; exact hB.1 (getElem!_neg f i h)
    obtain ⟨hf, hg, hle⟩ := canonOf_spec f g i
    have hB' : (f[i]! == 0 || g[i]! == 0) = false := by simp [hB.1, hB.2]
    rw [hB', hf, hg, decide_eq_true hi, decide_eq_true (show canonOf f g i < f.size by omega)]
    rfl

/-- **Pruning keeps the gate rows' parities**: on the pruned forms, each pruned `W_GATE` row has
the parity the unpruned row has on the unpruned forms. -/
theorem parity_prune (f g wg : Array ℕ) (u d r : ℕ) :
    parity ((prune f g wg).2.2[r]! &&&
      gateMaskOf (prune f g wg).1 (prune f g wg).2.1 u d) =
      parity (wg[r]! &&& gateMaskOf f g u d) := by
  rw [prune_eq]
  simp only
  generalize hT1 : (fun row => (bits row).foldl (fun nr i =>
    if (f[i]! == 0 || g[i]! == 0) = true then nr else nr ^^^ (1 <<< canonOf f g i)) 0) = T1
  generalize hP : (Array.foldl (fun x1 x2 => x1 ||| x2) 0 (wg.map T1)).testBit = P
  obtain ⟨-, hf2, hg2, hidx⟩ := foldl_pruneStep f g P f.size f.size
  generalize hst : (List.range f.size).foldl (pruneStep f g P)
    (Array.replicate f.size 0, #[], #[]) = st at hf2 hg2 hidx
  -- The merged rows lie below `2^ng`, and their bits are kept.
  have hT1lt : ∀ row, T1 row < 2 ^ f.size := by
    intro row; rw [← hT1]
    refine foldl_ite_xor_lt _ _ _ (fun i _ hB => ?_) _ (by positivity)
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hB
    have hi : i < f.size := by by_contra h; exact hB.1 (getElem!_neg f i h)
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by omega) (lt_of_le_of_lt (canonOf_spec f g i).2.2 hi)
  have hPlt : ∀ i, P i = true → i < f.size := by
    intro i hi
    rw [← hP, ← Array.foldl_toList, testBit_foldl_or, Nat.zero_testBit, Bool.false_or,
      List.any_eq_true] at hi
    obtain ⟨x, hx, hxi⟩ := hi
    simp only [Array.toList_map, List.mem_map] at hx
    obtain ⟨row, -, rfl⟩ := hx
    exact lt_of_testBit_of_lt_two_pow (hT1lt row) hxi
  have hkept : ∀ row ∈ wg, ∀ i, (T1 row).testBit i = true → P i = true := by
    intro row hrow i hi
    rw [← hP, ← Array.foldl_toList, testBit_foldl_or, Nat.zero_testBit, Bool.false_or,
      List.any_eq_true]
    exact ⟨T1 row, by simpa using ⟨row, hrow, rfl⟩, hi⟩
  -- Kept gate `i` is renumbered to the count of kept gates before it: injective.
  have hσ : ∀ i, P i = true → st.1[i]! = ((List.range i).filter P).length :=
    fun i hi => hidx i (hPlt i hi) hi (hPlt i hi)
  by_cases hr : r < wg.size
  · rw [getElem!_pos _ r (by simpa using hr), getElem!_pos wg r hr, Array.getElem_map,
      Array.getElem_map, ← parity_mergeRow f g u d wg[r]]
    have hTw : (bits wg[r]).foldl (fun nr i =>
        if (f[i]! == 0 || g[i]! == 0) = true then nr else nr ^^^ (1 <<< canonOf f g i)) 0 =
        T1 wg[r] := by rw [← hT1]
    rw [hTw]
    have hkr : ∀ i ∈ bits (T1 wg[r]), P i = true := fun i hi => by
      rw [mem_bits] at hi
      exact hkept wg[r] (Array.getElem_mem hr) i hi
    generalize T1 wg[r] = row' at hkr ⊢
    rw [foldl_or_two_pow_eq_xor (st.1[·]!) _ ?_ 0 (by simp), Nat.and_comm, parity_and_foldl_xor,
      Nat.and_zero, parity_zero, Nat.and_comm row', parity_and_eq_foldl]
    · refine List.foldl_ext _ _ _ fun _ i hi => congrArg (_ ^^ ·) ?_
      have hPi := hkr i hi
      have hin := hPlt i hPi
      have hl := getElem?_filter_range hPi hin
      rw [Nat.one_shiftLeft, parity_and_two_pow, hσ i hPi, testBit_gateMaskOf,
        testBit_gateMaskOf, decide_eq_true hin, hf2, hg2]
      obtain ⟨hlen, heq⟩ := List.getElem?_eq_some_iff.1 hl
      simp [getElem!_def, hlen, heq]
    · refine (nodup_bits row').map_on fun i hi j hj hij => ?_
      simp only [hσ i (hkr i hi), hσ j (hkr j hj)] at hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact absurd hij (length_filter_range_lt (hkr i hi) h).ne
      · exact absurd hij (length_filter_range_lt (hkr j hj) h).ne'
  · rw [getElem!_neg _ r (by simpa using hr), getElem!_neg wg r hr]
    simp [parity_zero]

end FAEST.Crt
