/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtProduct

/-!
# Gauss–Jordan elimination over `F₂`

`Crt.leftInverse` inverts the evaluation rows of the CRT table derivation by Gauss–Jordan
elimination on bit masks. For rows that define an injective linear map on the first `nc` input
bits, it returns a left inverse: row `c` selects input rows whose exclusive or is the unit
vector `c` on those bits.

## Main results

* `FAEST.Crt.leftInverse_eq` — the elimination as folds over the columns and the rows.
* `FAEST.Crt.GaussInv` — the invariant: each row is the exclusive or of the input rows its mask
  selects, each column handled so far has a pivot row (the only row with that bit), the pivots
  are distinct, and the rows annihilate only inputs the input rows annihilate.
* `FAEST.Crt.testBit_combine_leftInverse` — for injective rows (`RowsInjective`), the result is
  a left inverse.
-/

@[expose] public section

namespace FAEST.Crt

/-- The first unused row with bit `c`, among the first `m` rows. -/
def findPiv (work : Array (Nat × Nat)) (used : Array Bool) (c m : Nat) : Option Nat :=
  (List.range m).foldl (fun piv i =>
    if piv.isNone && !used[i]! && work[i]!.1.testBit c then some i else piv) none

/-- Clear bit `c` from every row but `p` by adding row `p` (with its mask) to it. -/
def elimRows (work : Array (Nat × Nat)) (p c m : Nat) : Array (Nat × Nat) :=
  (List.range m).foldl (fun w i =>
    if i != p && w[i]!.1.testBit c then w.set! i (w[i]!.1 ^^^ work[p]!.1, w[i]!.2 ^^^ work[p]!.2)
    else w) work

/-- One column of the elimination: find a pivot, mark it used, record it, clear the column. -/
def gaussStep (m : Nat) (st : Array (Nat × Nat) × Array Bool × Array Nat) (c : Nat) :
    Array (Nat × Nat) × Array Bool × Array Nat :=
  match findPiv st.1 st.2.1 c m with
  | none => st
  | some p => (elimRows st.1 p c m, st.2.1.set! p true, st.2.2.set! c p)

/-- `leftInverse` is a fold of `gaussStep` over the columns, then reads the pivots' masks. -/
theorem leftInverse_eq (rows : Array Nat) (ncols : Nat) : leftInverse rows ncols =
    let st := (List.range ncols).foldl (gaussStep rows.size)
      ((Array.range rows.size).map fun i => (rows[i]!, 1 <<< i),
        Array.replicate rows.size false, Array.replicate ncols 0)
    (Array.range ncols).map fun c => st.1[st.2.2[c]!]!.2 := by
  -- A loop whose body yields a pure value is a fold.
  have hfold : ∀ {β : Type} (l : List ℕ) (init : β) (f : ℕ → β → Id (ForInStep β))
      (g : β → ℕ → β), (∀ a s, f a s = pure (ForInStep.yield (g s a))) →
      forIn l init f = pure (l.foldl g init) := by
    intro β l init f g h
    induction l generalizing init with
    | nil => rfl
    | cons a l ih => rw [List.forIn_cons, h, List.foldl_cons, ← ih]; rfl
  unfold leftInverse
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  rw [hfold _ _ _ (gaussStep rows.size)]
  · rfl
  intro c s
  simp only [Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind]
  unfold gaussStep findPiv elimRows
  split <;> rename_i h <;> simp only [h]

/-- `findPiv` is the first row that is unused and has bit `c`. -/
theorem findPiv_eq (work : Array (ℕ × ℕ)) (used : Array Bool) (c m : ℕ) :
    findPiv work used c m =
      (List.range m).find? fun i => !used[i]! && work[i]!.1.testBit c := by
  unfold findPiv
  generalize List.range m = L
  suffices ∀ o : Option ℕ, L.foldl (fun piv i =>
      if piv.isNone && !used[i]! && work[i]!.1.testBit c then some i else piv) o =
      o.or (L.find? fun i => !used[i]! && work[i]!.1.testBit c) by simpa using this none
  induction L with
  | nil => intro o; cases o <;> rfl
  | cons a L ih =>
    intro o
    rw [List.foldl_cons, ih, List.find?_cons]
    cases o with
    | some x => simp
    | none => cases hu : used[a]! <;> cases hb : work[a]!.1.testBit c <;> simp

/-- Each row of `elimRows` is the row, plus the pivot row where it has bit `c` (other than the
pivot row itself). -/
theorem elimRows_getElem! (work : Array (ℕ × ℕ)) (p c m i : ℕ) (hm : work.size = m) :
    (elimRows work p c m)[i]! = if i < m ∧ i ≠ p ∧ work[i]!.1.testBit c then
      (work[i]!.1 ^^^ work[p]!.1, work[i]!.2 ^^^ work[p]!.2) else work[i]! := by
  unfold elimRows
  suffices ∀ (L : List ℕ) (w : Array (ℕ × ℕ)), L.Nodup → w.size = m → (∀ j ∈ L, j < m) →
      (L.foldl (fun w j => if (j != p && w[j]!.1.testBit c) = true then
        w.set! j (w[j]!.1 ^^^ work[p]!.1, w[j]!.2 ^^^ work[p]!.2) else w) w)[i]! =
      if i ∈ L ∧ i ≠ p ∧ w[i]!.1.testBit c then
        (w[i]!.1 ^^^ work[p]!.1, w[i]!.2 ^^^ work[p]!.2) else w[i]! by
    have := this (List.range m) work List.nodup_range hm (fun j hj => List.mem_range.1 hj)
    simpa [List.mem_range] using this
  intro L
  induction L with
  | nil => intro w _ _ _; simp
  | cons a L ih =>
    intro w hnd hw hL
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    have ha : a < w.size := hw ▸ hL a (by simp)
    by_cases hc : (a != p && w[a]!.1.testBit c) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ih _ hnd.2 (by simp [hw])
        (fun j hj => hL j (by simp [hj]))]
      by_cases hia : i = a
      · subst hia
        have hnL : ¬(i ∈ L ∧ i ≠ p ∧ ((w.set! i (w[i]!.1 ^^^ work[p]!.1,
            w[i]!.2 ^^^ work[p]!.2))[i]!.1.testBit c = true)) := fun h => hnd.1 h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnL), Array.getElem!_set!_self _ _ _ ha]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        simp [hc.1, hc.2]
      · simp only [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hia), List.mem_cons, hia, false_or]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ih _ hnd.2 hw (fun j hj => hL j (by simp [hj]))]
      by_cases hia : i = a
      · subst hia
        simp only [Bool.and_eq_true, bne_iff_ne, not_and] at hc
        have : ¬(i ∈ L ∧ i ≠ p ∧ w[i]!.1.testBit c = true) := fun h => hnd.1 h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_right_of_eq_false]
        exact eq_false fun ⟨_, hp, hb⟩ => hc hp hb
      · simp [hia]

/-- `elimRows` keeps the number of rows. -/
theorem size_elimRows (work : Array (ℕ × ℕ)) (p c m : ℕ) :
    (elimRows work p c m).size = work.size := by
  unfold elimRows
  generalize List.range m = L
  generalize work[p]! = r
  induction L generalizing work with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons, ih]
    split <;> simp


open Assay

/-- The state of the elimination: rows with their masks, the used rows, the pivot of each
column. -/
abbrev GaussState := Array (ℕ × ℕ) × Array Bool × Array ℕ

/-- Column `c` has its pivot recorded: a used row with bit `c`, the only row with bit `c`. -/
def PivotOk (m : ℕ) (st : GaussState) (c : ℕ) : Prop :=
  st.2.2[c]! < m ∧ st.2.1[st.2.2[c]!]! = true ∧ st.1[st.2.2[c]!]!.1.testBit c = true ∧
    ∀ i < m, i ≠ st.2.2[c]! → st.1[i]!.1.testBit c = false

/-- The invariant after the first `k` columns. -/
structure GaussInv (rows : Array ℕ) (nc k : ℕ) (st : GaussState) : Prop where
  /-- One row per input row. -/
  size_work : st.1.size = rows.size
  /-- One used flag per input row. -/
  size_used : st.2.1.size = rows.size
  /-- One pivot entry per column. -/
  size_piv : st.2.2.size = nc
  /-- Each row is the exclusive or of the input rows its mask selects. -/
  comb : ∀ i < rows.size, st.1[i]!.1 = combine st.1[i]!.2 rows
  /-- Each column handled so far has its pivot. -/
  pivot : ∀ c < k, PivotOk rows.size st c
  /-- The pivots are distinct. -/
  distinct : ∀ c < k, ∀ c' < k, c ≠ c' → st.2.2[c]! ≠ st.2.2[c']!
  /-- A used row is the pivot of a column handled so far. -/
  used : ∀ i < rows.size, st.2.1[i]! = true → ∃ c < k, st.2.2[c]! = i
  /-- An input annihilated by every row is annihilated by every input row. -/
  annih : ∀ v, (∀ i < rows.size, parity (st.1[i]!.1 &&& v) = false) →
    ∀ i < rows.size, parity (rows[i]! &&& v) = false

/-- The rows annihilate no nonzero input below `2^nc`: the linear map they define on the
first `nc` input bits is injective. -/
def RowsInjective (rows : Array ℕ) (nc : ℕ) : Prop :=
  ∀ v < 2 ^ nc, (∀ i < rows.size, parity (rows[i]! &&& v) = false) → v = 0

/-- The invariant holds before the first column. -/
theorem gaussInv_init (rows : Array ℕ) (nc : ℕ) :
    GaussInv rows nc 0 ((Array.range rows.size).map fun i => (rows[i]!, 1 <<< i),
      Array.replicate rows.size false, Array.replicate nc 0) where
  size_work := by simp
  size_used := by simp
  size_piv := by simp
  comb i hi := by
    simp [getElem!_pos, hi, Nat.one_shiftLeft, combine_two_pow]
  pivot c hc := absurd hc (Nat.not_lt_zero c)
  distinct c hc := absurd hc (Nat.not_lt_zero c)
  used i hi h := by simp [getElem!_pos, hi] at h
  annih v h i hi := by
    have := h i hi
    simpa [getElem!_pos, hi] using this


/-- A step that finds a pivot keeps the invariant. -/
theorem gaussInv_step_some {rows : Array ℕ} {nc k : ℕ} {st : GaussState} (hk : k < nc)
    (h : GaussInv rows nc k st) {p : ℕ} (hp : findPiv st.1 st.2.1 k rows.size = some p) :
    GaussInv rows nc (k + 1)
      (elimRows st.1 p k rows.size, st.2.1.set! p true, st.2.2.set! k p) := by
  rw [findPiv_eq, List.find?_eq_some_iff_append] at hp
  obtain ⟨hpc, as, bs, hsplit, -⟩ := hp
  have hpm : p < rows.size := List.mem_range.1 (hsplit ▸ by simp)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpc
  obtain ⟨hpu, hpb⟩ := hpc
  have hW := fun i => elimRows_getElem! st.1 p k rows.size i h.size_work
  -- Earlier pivots are used rows, so they differ from `p`.
  have hne : ∀ c < k, st.2.2[c]! ≠ p := fun c hc he => by
    have := (h.pivot c hc).2.1; rw [he, hpu] at this; exact Bool.false_ne_true this
  -- The pivot row has no bit at an earlier pivot column.
  have hpbit : ∀ c < k, st.1[p]!.1.testBit c = false := fun c hc =>
    (h.pivot c hc).2.2.2 p hpm (Ne.symm (hne c hc))
  have hP : ∀ c, (st.2.2.set! k p)[c]! = if c = k then p else st.2.2[c]! := by
    intro c
    by_cases hck : c = k
    · subst hck; rw [ite_eq_left rfl]; exact Array.getElem!_set!_self _ _ _ (h.size_piv ▸ hk)
    · rw [ite_eq_right hck]; exact Array.getElem!_set!_ne _ _ _ _ (Ne.symm hck)
  have hU : ∀ i, (st.2.1.set! p true)[i]! = if i = p then true else st.2.1[i]! := by
    intro i
    by_cases hip : i = p
    · subst hip; rw [ite_eq_left rfl]; exact Array.getElem!_set!_self _ _ _ (h.size_used ▸ hpm)
    · rw [ite_eq_right hip]; exact Array.getElem!_set!_ne _ _ _ _ (Ne.symm hip)
  refine ⟨by rw [size_elimRows, h.size_work], by simp [h.size_used], by simp [h.size_piv],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hW i]
    split
    · rw [h.comb i hi, h.comb p hpm, combine_xor]
    · exact h.comb i hi
  · intro c hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · obtain ⟨hq, hqu, hqb, hqo⟩ := h.pivot c hc
      have hck : c ≠ k := Nat.ne_of_lt hc
      refine ⟨by rw [hP, ite_eq_right hck]; exact hq,
        by rw [hP, ite_eq_right hck, hU]; split <;> simp_all,
        ?_, ?_⟩
      · rw [hP, ite_eq_right hck, hW]
        split
        · rw [Nat.testBit_xor, hqb, hpbit c hc]; rfl
        · exact hqb
      · intro i hi hiq
        rw [hP, ite_eq_right hck] at hiq
        rw [hW]
        split
        · rw [Nat.testBit_xor, hqo i hi hiq, hpbit c hc]; rfl
        · exact hqo i hi hiq
    · refine ⟨by rw [hP, ite_eq_left rfl]; exact hpm,
        by rw [hP, ite_eq_left rfl, hU, ite_eq_left rfl], ?_, ?_⟩
      · rw [hP, ite_eq_left rfl, hW, ite_eq_right (fun h' => h'.2.1 rfl)]; exact hpb
      · intro i hi hip
        rw [hP, ite_eq_left rfl] at hip
        rw [hW]
        split
        · rename_i hcond; rw [Nat.testBit_xor, hcond.2.2, hpb]; rfl
        · rename_i hcond
          simp only [not_and, Bool.not_eq_true] at hcond
          exact hcond hi hip
  · intro c hc c' hc' hcc'
    rw [hP, hP]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
    · rw [ite_eq_right (Nat.ne_of_lt hc), ite_eq_right (Nat.ne_of_lt hc')]
      exact h.distinct c hc c' hc' hcc'
    · rw [ite_eq_right (Nat.ne_of_lt hc), ite_eq_left rfl]; exact hne c hc
    · rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hc')]; exact (hne c' hc').symm
    · exact absurd rfl hcc'
  · intro i hi hiu
    rw [hU] at hiu
    by_cases hip : i = p
    · exact ⟨k, Nat.lt_succ_self k, by rw [hP, ite_eq_left rfl, hip]⟩
    · rw [ite_eq_right hip] at hiu
      obtain ⟨c, hc, hci⟩ := h.used i hi hiu
      exact ⟨c, Nat.lt_succ_of_lt hc, by rw [hP, ite_eq_right (Nat.ne_of_lt hc), hci]⟩
  · intro v hv
    apply h.annih v
    have hvp : parity (st.1[p]!.1 &&& v) = false := by
      have := hv p hpm; rwa [hW, ite_eq_right (fun h' => h'.2.1 rfl)] at this
    intro i hi
    have := hv i hi
    rw [hW] at this
    split at this
    · rwa [Nat.and_xor_distrib_right, parity_xor, hvp, Bool.xor_false] at this
    · exact this


/-- With injective rows every column finds a pivot: a step keeps the invariant. -/
theorem gaussInv_step {rows : Array ℕ} {nc k : ℕ} {st : GaussState} (hk : k < nc)
    (hinj : RowsInjective rows nc) (h : GaussInv rows nc k st) :
    GaussInv rows nc (k + 1) (gaussStep rows.size st k) := by
  -- Over a list without repeats, the exclusive or of the indicators of `c₀` is membership.
  have foldl_bxor_indicator : ∀ {L : List ℕ} (_ : L.Nodup) (g : ℕ → Bool) {c₀ : ℕ}
      (_ : ∀ c ∈ L, c ≠ c₀ → g c = false),
      L.foldl (fun acc b => acc ^^ g b) false = (decide (c₀ ∈ L) && g c₀) := by
    intro L hL g c₀ hg
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.nodup_cons] at hL
      rw [List.foldl_cons, foldl_bxor, ih hL.2 (fun c hc => hg c (by simp [hc]))]
      by_cases ha : a = c₀
      · subst ha; simp [hL.1]
      · rw [hg a (by simp) ha]; simp [Ne.symm ha]
  unfold gaussStep
  split
  · rename_i hnone
    exfalso
    rw [findPiv_eq, List.find?_eq_none] at hnone
    have hfree : ∀ i < rows.size, st.2.1[i]! = false → st.1[i]!.1.testBit k = false := by
      intro i hi hu
      have := hnone i (List.mem_range.2 hi)
      simpa [hu] using this
    -- The input `e_k + Σ e_c` over the earlier columns whose pivot row has bit `k`.
    let L := (List.range k).filter fun c => st.1[st.2.2[c]!]!.1.testBit k
    let v := L.foldl (fun acc c => acc ^^^ 2 ^ c) (2 ^ k)
    have hLnd : L.Nodup := List.nodup_range.filter _
    have hLk : ∀ c ∈ L, c < k := fun c hc => List.mem_range.1 (List.mem_filter.1 hc).1
    have hvlt : v < 2 ^ nc := foldl_xor_lt_of_mem L
      (fun c hc => Nat.pow_lt_pow_right (by norm_num) (lt_trans (hLk c hc) hk))
      (Nat.pow_lt_pow_right (by norm_num) hk)
    have hvk : v.testBit k = true := by
      simp only [v, foldl_xor_testBit, Nat.testBit_two_pow_self, Bool.true_xor,
        Bool.not_eq_true']
      rw [foldl_bxor_indicator hLnd _ (c₀ := k) (fun c hc _ => by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (Nat.ne_of_lt (hLk c hc)))]
      simp [show k ∉ L from fun hk' => lt_irrefl k (hLk k hk')]
    have hann : ∀ i < rows.size, parity (st.1[i]!.1 &&& v) = false := by
      intro i hi
      simp only [v, parity_and_foldl, parity_and_two_pow]
      cases hu : st.2.1[i]!
      · rw [hfree i hi hu, Bool.false_xor]
        rw [foldl_bxor_indicator hLnd _ (c₀ := k) (fun c hc _ => by
          refine (h.pivot c (hLk c hc)).2.2.2 i hi fun he => ?_
          have := (h.pivot c (hLk c hc)).2.1; rw [← he, hu] at this; exact Bool.false_ne_true this)]
        simp [show k ∉ L from fun hk' => lt_irrefl k (hLk k hk')]
      · obtain ⟨c₀, hc₀, hci⟩ := h.used i hi hu
        rw [foldl_bxor_indicator hLnd _ (c₀ := c₀) (fun c hc hcc => by
          refine (h.pivot c (hLk c hc)).2.2.2 i hi fun he => ?_
          exact h.distinct c (hLk c hc) c₀ hc₀ hcc (he ▸ hci.symm))]
        have hb : st.1[i]!.1.testBit c₀ = true := hci ▸ (h.pivot c₀ hc₀).2.2.1
        have hmem : (c₀ ∈ L) = (st.1[i]!.1.testBit k = true) := by
          simp [L, List.mem_filter, List.mem_range, hc₀, hci]
        rw [hb]
        by_cases hik : st.1[i]!.1.testBit k = true
        · simp [hik, hmem]
        · simp only [Bool.not_eq_true] at hik
          simp [hik, hmem]
    have := hinj v hvlt (h.annih v hann)
    rw [this, Nat.zero_testBit] at hvk
    exact Bool.false_ne_true hvk
  · rename_i p hp
    exact gaussInv_step_some hk h hp

/-- **Gauss–Jordan elimination inverts injective rows**: for rows that annihilate no nonzero
input below `2^nc`, row `c` of `leftInverse` selects input rows whose exclusive or is the unit
vector `c` on the first `nc` bits. -/
theorem testBit_combine_leftInverse {rows : Array ℕ} {nc : ℕ} (hinj : RowsInjective rows nc)
    {c c' : ℕ} (hc : c < nc) (hc' : c' < nc) :
    (combine (leftInverse rows nc)[c]! rows).testBit c' = decide (c' = c) := by
  rw [leftInverse_eq]
  -- After `k` columns the invariant holds.
  have hinv : ∀ k ≤ nc, GaussInv rows nc k ((List.range k).foldl (gaussStep rows.size)
      ((Array.range rows.size).map fun i => (rows[i]!, 1 <<< i),
        Array.replicate rows.size false, Array.replicate nc 0)) := by
    intro k
    induction k with
    | zero => intro _; exact gaussInv_init rows nc
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact gaussInv_step (by omega) hinj (ih (by omega))
  have h := hinv nc le_rfl
  simp only
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, ite_eq_left hc, Option.map_some, Option.getD_some]
  generalize List.foldl (gaussStep rows.size) _ (List.range nc) = st at h ⊢
  obtain ⟨hq, -, hqb, -⟩ := h.pivot c hc
  rw [← h.comb _ hq]
  by_cases hcc : c' = c
  · subst hcc; simp [hqb]
  · obtain ⟨hq', -, -, hqo'⟩ := h.pivot c' hc'
    rw [hqo' _ hq (h.distinct c hc c' hc' (Ne.symm hcc))]
    simp [hcc]

end FAEST.Crt
