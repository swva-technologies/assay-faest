/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtSearch

/-!
# Assembling the CRT tables

`Crt.buildTables` puts the place algorithms side by side, inverts the assembled evaluation rows
(`Crt.leftInverse`) and reads each output bit off as tree residues and gate values. This file
proves that the assembled rows are injective and that the tables compute the product modulo the
field polynomial.

## Main results

* `FAEST.Crt.buildTables_spec` — the shape of `buildTables`'s output.
* `FAEST.Crt.rowsInjective_assembled` — the assembled rows are injective on the first
  `λ + (λ - w) - 1` input bits (CRT, through `eq_zero_of_residues` and `crtSearch_spec`).
* `FAEST.Crt.buildTables_testBit` — each bit of `u · b mod p` is the parity of the tree row on
  the residues plus the parity of the gate row on the gate values.
-/

@[expose] public section

namespace FAEST.Crt
open Assay

/-- Two algorithms side by side: the gates of both, the outputs of the first, then those of the
second with their masks shifted past the first's gates. -/
def Alg.append (A B : Alg) : Alg :=
  ⟨A.na, A.nb, A.gates ++ B.gates, A.outputs ++ B.outputs.map (· <<< A.gates.size)⟩

/-- Each output is a mask over the algorithm's gates. -/
def Alg.WF (A : Alg) : Prop := ∀ o ∈ A.outputs, o < 2 ^ A.gates.size

/-- The gate values of an algorithm have one bit per gate. -/
theorem Alg.gateValues_lt (A : Alg) (a b : ℕ) : A.gateValues a b < 2 ^ A.gates.size := by
  apply Nat.lt_pow_two_of_testBit
  intro l hl
  simp [A.testBit_gateValues, show ¬ l < A.gates.size by omega]

/-- The gate values of two algorithms side by side: the first's, then the second's. -/
theorem Alg.gateValues_append (A B : Alg) (a b : ℕ) :
    (A.append B).gateValues a b = A.gateValues a b ||| (B.gateValues a b <<< A.gates.size) := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Alg.testBit_gateValues, Nat.testBit_or, Nat.testBit_shiftLeft, Alg.testBit_gateValues,
    Alg.testBit_gateValues]
  simp only [Alg.append, Array.size_append]
  by_cases hl : l < A.gates.size
  · rw [getElem!_append_lt hl]
    simp [hl, show l < A.gates.size + B.gates.size by omega]
  · rw [getElem!_append_ge (by omega)]
    simp only [hl, decide_false, Bool.false_and, Bool.false_or, ge_iff_le,
      show A.gates.size ≤ l by omega, decide_true, Bool.true_and]
    congr 1
    simp only [decide_eq_decide]
    omega

/-- Each power of two in an XOR fold flips the parity once. -/
theorem parity_foldl_two_pow (f : ℕ → ℕ) : ∀ (L : List ℕ) (a : ℕ),
    parity (L.foldl (fun acc b => acc ^^^ 2 ^ f b) a) = L.foldl (fun acc _ => acc ^^ true) (parity
        a)
  | [], _ => rfl
  | b :: L, a => by
    rw [List.foldl_cons, parity_foldl_two_pow f L, parity_xor, parity_two_pow, List.foldl_cons]

/-- Shifting does not change the parity. -/
theorem parity_shiftLeft (x k : ℕ) : parity (x <<< k) = parity x := by
  conv_lhs => rw [← foldl_xor_two_pow_bits x]
  conv_rhs => rw [← foldl_xor_two_pow_bits x]
  have h := parity_foldl_two_pow (fun b => b) (bits x) 0
  rw [shiftLeft_foldl_two_pow, parity_foldl_two_pow (· + k), h, Nat.zero_shiftLeft]

/-- Two well-formed algorithms side by side compute both outputs, the first's low. -/
theorem Alg.eval_append {A B : Alg} (hA : A.WF) (a b : ℕ) :
    (A.append B).eval a b = A.eval a b ||| (B.eval a b <<< A.outputs.size) := by
  rw [Alg.eval_eq, Alg.eval_eq, Alg.eval_eq, Alg.gateValues_append]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_applyRows, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_applyRows,
    testBit_applyRows]
  simp only [Alg.append, Array.size_append, Array.size_map]
  by_cases hq : q < A.outputs.size
  · rw [getElem!_append_lt hq]
    have ho := hA A.outputs[q]! (by rw [getElem!_pos _ q hq]; exact Array.getElem_mem _)
    have : A.outputs[q]! &&& (A.gateValues a b ||| B.gateValues a b <<< A.gates.size) =
        A.outputs[q]! &&& A.gateValues a b := by
      apply Nat.eq_of_testBit_eq
      intro l
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hl : l < A.gates.size
      · simp [show ¬ A.gates.size ≤ l by omega]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by norm_num)
          (by omega)))]
        simp
    rw [this]
    simp [hq, show q < A.outputs.size + B.outputs.size by omega]
  · rw [getElem!_append_ge (by omega)]
    have hgv := A.gateValues_lt a b
    by_cases hq2 : q < A.outputs.size + B.outputs.size
    · rw [getElem!_pos _ (q - A.outputs.size) (by simp; omega), Array.getElem_map,
        ← getElem!_pos B.outputs (q - A.outputs.size) (by omega)]
      have : B.outputs[q - A.outputs.size]! <<< A.gates.size &&&
          (A.gateValues a b ||| B.gateValues a b <<< A.gates.size) =
          (B.outputs[q - A.outputs.size]! &&& B.gateValues a b) <<< A.gates.size := by
        apply Nat.eq_of_testBit_eq
        intro l
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hl : l < A.gates.size
        · simp [show ¬ A.gates.size ≤ l by omega]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hgv (Nat.pow_le_pow_right (by norm_num)
            (by omega)))]
          simp [show A.gates.size ≤ l by omega]
      rw [this, parity_shiftLeft]
      simp [hq, hq2, show A.outputs.size ≤ q by omega, show q - A.outputs.size < B.outputs.size
        by omega]
    · simp [hq, hq2, show A.outputs.size ≤ q by omega, show ¬ q - A.outputs.size < B.outputs.size
        by omega]

/-- Applying two blocks of rows: the first block's bits low, then the second's. -/
theorem applyRows_append (E₁ E₂ : Array ℕ) (c : ℕ) :
    applyRows (E₁ ++ E₂) c = applyRows E₁ c ||| (applyRows E₂ c <<< E₁.size) := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_applyRows, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_applyRows,
    testBit_applyRows, Array.size_append]
  by_cases hq : q < E₁.size
  · rw [getElem!_append_lt hq]; simp [hq, show q < E₁.size + E₂.size by omega]
  · rw [getElem!_append_ge (by omega)]
    simp only [hq, decide_false, Bool.false_and, Bool.false_or, ge_iff_le,
      show E₁.size ≤ q by omega, decide_true, Bool.true_and]
    congr 1
    simp only [decide_eq_decide]
    omega


/-- Precomposing with input rows keeps an algorithm well formed. -/
theorem Alg.wf_precompose {A : Alg} (hA : A.WF) (ar br : Array ℕ) (na nb : ℕ) :
    (precompose A ar br na nb).WF := by
  intro o ho
  simpa [precompose] using hA o (by simpa [precompose] using ho)

/-- An exclusive or of rows below `2^n` is below `2^n`. -/
theorem combine_lt_two_pow {n : ℕ} (f : ℕ) (rows : Array ℕ) (h : ∀ r ∈ rows, r < 2 ^ n) :
    combine f rows < 2 ^ n := by
  unfold combine
  suffices ∀ (L : List ℕ) (a : ℕ), a < 2 ^ n → L.foldl (fun acc i => acc ^^^ rows[i]!) a < 2 ^ n
    from this _ 0 (by positivity)
  intro L
  induction L with
  | nil => intro a ha; exact ha
  | cons i L ih =>
    intro a ha
    apply ih
    apply Nat.xor_lt_two_pow ha
    by_cases hi : i < rows.size
    · rw [getElem!_pos rows i hi]; exact h _ (Array.getElem_mem _)
    · rw [getElem!_neg rows i hi]; exact Nat.two_pow_pos n

/-- Recombining the outputs by masks keeps an algorithm well formed. -/
theorem Alg.wf_mapOutputs {A : Alg} (hA : A.WF) (rout : Array ℕ) (d na nb : ℕ) :
    (⟨na, nb, A.gates, (Array.range d).map fun i => combine rout[i]! A.outputs⟩ : Alg).WF := by
  intro o ho
  simp only [Array.mem_map, Array.mem_range] at ho
  obtain ⟨i, -, rfl⟩ := ho
  exact combine_lt_two_pow _ _ hA

/-- The algorithm of a place is well formed, with one output per residue row. -/
theorem placeAlg_shape {pk : Pick} {na nb : ℕ} (hpk : PickOk pk na nb)
    (htower : ∀ q, (pdeg q = 6 ∨ pdeg q = 8) → q ∈ irreduciblesOfDegree (pdeg q) →
      TowerCoreOk q) :
    (placeAlg (buildAlgs placeBound) pk na nb).1.WF ∧
      (placeAlg (buildAlgs placeBound) pk na nb).1.outputs.size =
        (placeAlg (buildAlgs placeBound) pk na nb).2.size := by
  obtain ⟨kind, poly, e⟩ := pk
  obtain ⟨he1, hk⟩ := hpk
  dsimp only at he1
  cases kind with
  | inf =>
    obtain ⟨he, -, -⟩ := hk
    have hs := buildAlgs_shape_of he1 he
    refine ⟨Alg.wf_precompose hs.2.2.2 _ _ _ _, ?_⟩
    simp [placeAlg, precompose, hs.2.1]
  | lin =>
    obtain ⟨he, hp | hp⟩ := hk <;> subst hp
    · have hs := buildAlgs_shape_of he1 he
      refine ⟨Alg.wf_precompose hs.2.2.2 _ _ _ _, ?_⟩
      simp only [placeAlg, precompose, ↓reduceIte]
      have h2 : 2 ≤ 2 ^ e := by
        simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) he1
      rw [hs.2.1, ppow_two, size_reductionRows h2, pdeg_two_pow]
    · have hs := buildAlgs_shape_of he1 he
      refine ⟨Alg.wf_precompose hs.2.2.2 _ _ _ _, ?_⟩
      simp [placeAlg, precompose, hs.2.1]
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
      have hT := htower poly hd hmem
      refine ⟨Alg.wf_precompose hT.2.1 _ _ _ _, ?_⟩
      simp only [towerPlaceAlg, precompose]
      rw [hT.1, size_reductionRows (two_le_of_pdeg_pos hd1)]
    · have hdeg := pdeg_ppow (e := e) hp0
      have hd1' : 1 ≤ pdeg (ppow poly e) := by rw [hdeg]; nlinarith
      have hs := buildAlgs_shape_of hd1' (by rw [hdeg]; exact hde)
      refine ⟨Alg.wf_mapOutputs (Alg.wf_precompose hs.2.2.1 _ _ _ _) _ _ _ _, ?_⟩
      simp only [Array.size_map, Array.size_range]
      rw [size_reductionRows (two_le_of_pdeg_pos hd1')]



/-- Two well-formed algorithms side by side form a well-formed algorithm. -/
theorem Alg.wf_append {A B : Alg} (hA : A.WF) (hB : B.WF) : (A.append B).WF := by
  intro o ho
  simp only [Alg.append, Array.mem_append, Array.mem_map, Array.size_append] at ho ⊢
  rcases ho with ho | ⟨o', ho', rfl⟩
  · exact lt_of_lt_of_le (hA o ho) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [Nat.shiftLeft_eq, pow_add, mul_comm (2 ^ A.gates.size)]
    exact Nat.mul_lt_mul_of_pos_right (hB o' ho') (Nat.two_pow_pos _)

/-- One step of the assembly loop of `buildTables`: the place's rows, gates and shifted
outputs appended. -/
def assembleStep (algs : Algs) (na nb : ℕ) (s : Array ℕ × Array (ℕ × ℕ) × Array ℕ)
    (pk : Pick) : Array ℕ × Array (ℕ × ℕ) × Array ℕ :=
  (s.1 ++ (placeAlg algs pk na nb).2, s.2.1 ++ (placeAlg algs pk na nb).1.gates,
    s.2.2 ++ (placeAlg algs pk na nb).1.outputs.map (· <<< s.2.1.size))

/-- The assembly invariant: the gates and outputs so far form a well-formed algorithm that
computes the rows after the tree rows `T` on the product. -/
def AssembleInv (T : Array ℕ) (na nb : ℕ) (s : Array ℕ × Array (ℕ × ℕ) × Array ℕ) : Prop :=
  ∃ ev, s.1 = T ++ ev ∧ (⟨na, nb, s.2.1, s.2.2⟩ : Alg).WF ∧ s.2.2.size = ev.size ∧
    ∀ a < 2 ^ na, ∀ b < 2 ^ nb, (⟨na, nb, s.2.1, s.2.2⟩ : Alg).eval a b = applyRows ev (pmul a b)

/-- Assembling the places one after the other keeps the assembly invariant. -/
theorem assembleInv_foldl {T : Array ℕ} {na nb : ℕ}
    (htower : ∀ q, (pdeg q = 6 ∨ pdeg q = 8) → q ∈ irreduciblesOfDegree (pdeg q) →
      TowerCoreOk q) :
    ∀ (picks : List Pick), (∀ pk ∈ picks, PickOk pk na nb) → ∀ s, AssembleInv T na nb s →
      AssembleInv T na nb (picks.foldl (assembleStep (buildAlgs placeBound) na nb) s)
  | [], _, s, hs => hs
  | pk :: picks, hpk, s, hs => by
    rw [List.foldl_cons]
    refine assembleInv_foldl htower picks (fun q hq => hpk q (by simp [hq])) _ ?_
    obtain ⟨ev, h1, hwf, hsz, hev⟩ := hs
    have hP := placeAlg_shape (hpk pk (by simp)) htower (na := na) (nb := nb)
    refine ⟨ev ++ (placeAlg (buildAlgs placeBound) pk na nb).2, ?_, ?_, ?_, ?_⟩
    · simp [assembleStep, h1]
    · exact Alg.wf_append (B := (placeAlg (buildAlgs placeBound) pk na nb).1) hwf hP.1
    · simp [assembleStep, hsz, hP.2]
    · intro a ha b hb
      have := Alg.eval_append (B := (placeAlg (buildAlgs placeBound) pk na nb).1) hwf a b
      simp only [Alg.append] at this
      simp only [assembleStep]
      rw [this, hev a ha b hb, eval_placeAlg (hpk pk (by simp)) (fun q hd hm =>
        (htower q hd hm).2.2) ha hb, applyRows_append, hsz]

/-- The tree part of a selection row: its bits below `nt`. -/
def wtRow (nt sel : ℕ) : ℕ :=
  (bits sel).foldl (fun acc idx => if idx < nt then acc ||| 1 <<< idx else acc) 0

/-- The gate part of a selection row: the exclusive or of the masks its bits from `nt` on
select. -/
def wgRow (nt : ℕ) (rm : Array ℕ) (sel : ℕ) : ℕ :=
  (bits sel).foldl (fun acc idx => if idx < nt then acc else acc ^^^ rm[idx - nt]!) 0

/-- The selection loop of `buildTables` splits row `r` into its tree part (bits below
`nt`) and its gate part (the masks its other bits select). -/
theorem forIn_selectRow (nt : ℕ) (rm : Array ℕ) (r : ℕ) : ∀ (L : List ℕ) (a b : Array ℕ),
    (forIn (m := Id) L (a, b) fun idx (s : Array ℕ × Array ℕ) =>
      if idx < nt then ForInStep.yield (s.1.set! r (s.1[r]! ||| 1 <<< idx), s.2)
      else ForInStep.yield (s.1, s.2.set! r (s.2[r]! ^^^ rm[idx - nt]!))) =
    (a.set! r (L.foldl (fun acc idx => if idx < nt then acc ||| 1 <<< idx else acc) a[r]!),
      b.set! r (L.foldl (fun acc idx => if idx < nt then acc else acc ^^^ rm[idx - nt]!) b[r]!))
  | [], a, b => by
    simp only [List.forIn_nil, List.foldl_nil, set!_getElem!_self]
    rfl
  | idx :: L, a, b => by
    rw [List.forIn_cons]
    by_cases hi : idx < nt
    · simp only [hi, ↓reduceIte]
      change forIn (m := Id) L (a.set! r (a[r]! ||| 1 <<< idx), b) _ = _
      rw [forIn_selectRow nt rm r L]
      simp only [List.foldl_cons, hi, ↓reduceIte, set!_set!_self]
      by_cases hr : r < a.size
      · rw [Array.getElem!_set!_self _ _ _ hr]
      · simp [Array.setIfInBounds, hr]
    · simp only [hi, ↓reduceIte]
      change forIn (m := Id) L (a, b.set! r (b[r]! ^^^ rm[idx - nt]!)) _ = _
      rw [forIn_selectRow nt rm r L]
      simp only [List.foldl_cons, hi, ↓reduceIte, set!_set!_self]
      by_cases hr : r < b.size
      · rw [Array.getElem!_set!_self _ _ _ hr]
      · simp [Array.setIfInBounds, hr]

/-- The tree rows of `buildTables`: the reduction rows of every tree modulus. -/
def treeRows (moduli : Array ℕ) (n2 : ℕ) : Array ℕ :=
  moduli.foldl (fun acc m => acc ++ reductionRows m n2) #[]

/-- The state after the assembly loop of `buildTables`: all rows, the gates, the output
masks. -/
def assembled (algs : Algs) (na nb : ℕ) (moduli : Array ℕ) (picks : List Pick) :
    Array ℕ × Array (ℕ × ℕ) × Array ℕ :=
  picks.foldl (assembleStep algs na nb) (treeRows moduli (na + nb - 1), #[], #[])

/-- Selection row `r` of `buildTables`: the inverse rows that reduce modulo `p`. -/
def selRow (algs : Algs) (lam w p : ℕ) (moduli : Array ℕ) (picks : List Pick) (r : ℕ) : ℕ :=
  combine (reductionRows p (lam + (lam - w) - 1))[r]!
    (leftInverse (assembled algs lam (lam - w) moduli picks).1 (lam + (lam - w) - 1))

/-- What `buildTables` returns: the gates' forms, the left-inverse rows split into tree and
gate parts. -/
theorem buildTables_spec (algs : Algs) (lam w p : ℕ) (moduli : Array ℕ) (picks : List Pick) :
    let s := assembled algs lam (lam - w) moduli picks
    let nt := moduli.foldl (fun acc m => acc + pdeg m) 0
    let t := buildTables algs lam w p moduli picks
    t.1 = s.2.1.map (·.1) ∧
      t.2.1 = s.2.1.map (fun (_, fb) => (List.range (lam - w)).foldl
        (fun acc j => if parity (fb &&& (crtLiftCols moduli)[j]!) then acc ||| (1 <<< j)
          else acc) 0) ∧
      t.2.2.1.size = lam ∧ t.2.2.2.size = lam ∧
      ∀ r < lam, t.2.2.1[r]! = wtRow nt (selRow algs lam w p moduli picks r) ∧
        t.2.2.2[r]! = wgRow nt s.2.2 (selRow algs lam w p moduli picks r) := by
  intro s nt t
  simp only [t, buildTables, Id.run, bind, pure]
  rw [forIn_id_yield_eq_foldl]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', forIn_selectRow]
  rw [forIn_id_yield_eq_foldl]
  erw [foldl_set!_pair (fun r v => (bits (selRow algs lam w p moduli picks r)).foldl
      (fun acc idx => if idx < nt then acc ||| 1 <<< idx else acc) v)
    (fun r v => (bits (selRow algs lam w p moduli picks r)).foldl
      (fun acc idx => if idx < nt then acc else acc ^^^ s.2.2[idx - nt]!) v)]
  have hnd : (List.range' 0 [:lam].size 1).Nodup := List.nodup_range'
  have hmem : ∀ r, r ∈ List.range' 0 [:lam].size 1 ↔ r < lam := by
    intro r; simp [List.mem_range'_1, Std.Legacy.Range.size]
  refine ⟨rfl, rfl, (foldl_set!_size (fun r v => (bits (selRow algs lam w p moduli picks r)).foldl
      (fun acc idx => if idx < nt then acc ||| 1 <<< idx else acc) v) _ _).trans
        Array.size_replicate,
    (foldl_set!_size (fun r v => (bits (selRow algs lam w p moduli picks r)).foldl
      (fun acc idx => if idx < nt then acc else acc ^^^ s.2.2[idx - nt]!) v) _ _).trans
        Array.size_replicate, fun r hr => ⟨?_, ?_⟩⟩
  · rw [foldl_set!_getElem! (fun r v => (bits (selRow algs lam w p moduli picks r)).foldl
      (fun acc idx => if idx < nt then acc ||| 1 <<< idx else acc) v) _ hnd]
    simp only [hmem, hr, Array.size_replicate, and_self, ↓reduceIte]
    rw [getElem!_pos _ r (by simpa using hr), Array.getElem_replicate]
    rfl
  · rw [foldl_set!_getElem! (fun r v => (bits (selRow algs lam w p moduli picks r)).foldl
      (fun acc idx => if idx < nt then acc else acc ^^^ s.2.2[idx - nt]!) v) _ hnd]
    simp only [hmem, hr, Array.size_replicate, and_self, ↓reduceIte]
    rw [getElem!_pos _ r (by simpa using hr), Array.getElem_replicate]
    rfl

/-- The tree products of `a` and `b` are the residues of their product. -/
theorem treeProd_eq_residuesFrom (a b : ℕ) : ∀ (ms : List ℕ), (∀ m ∈ ms, m ≠ 0) → ∀ off,
    treeProd ms off a b = residuesFrom ms off (pmul a b)
  | [], _, _ => rfl
  | m :: ms, hms, off => by
    rw [treeProd, residuesFrom, treeProd_eq_residuesFrom a b ms (fun m' h => hms m' (by simp [h])),
      pmulmod_pmod_pmod (hms m (by simp))]
    rfl

/-- Appending the reduction rows of several moduli computes their residues, side by side. -/
theorem applyRows_foldl_reductionRows {n2 c : ℕ} (hc : c < 2 ^ n2) :
    ∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → ∀ (A : Array ℕ),
      applyRows (ms.foldl (fun acc m => acc ++ reductionRows m n2) A) c =
        applyRows A c ^^^ residuesFrom ms A.size c ∧
      (ms.foldl (fun acc m => acc ++ reductionRows m n2) A).size =
        ms.foldl (fun o m => o + pdeg m) A.size
  | [], _, A => by simp [residuesFrom]
  | m :: ms, hms, A => by
    have hm := hms m (by simp)
    obtain ⟨h1, h2⟩ := applyRows_foldl_reductionRows hc ms (fun m' h => hms m' (by simp [h]))
      (A ++ reductionRows m n2)
    rw [List.foldl_cons, List.foldl_cons, h1, h2, Array.size_append, size_reductionRows hm]
    refine ⟨?_, rfl⟩
    rw [applyRows_append, applyRows_reductionRows hm hc, or_shiftLeft_eq_xor (applyRows_lt _ _),
      residuesFrom, Nat.xor_assoc]

/-- The tree rows compute the residues modulo the tree moduli. -/
theorem applyRows_treeRows {moduli : Array ℕ} (hms : ∀ m ∈ moduli, 2 ≤ m) {n2 c : ℕ}
    (hc : c < 2 ^ n2) :
    applyRows (treeRows moduli n2) c = residues moduli c ∧
      (treeRows moduli n2).size = moduli.foldl (fun o m => o + pdeg m) 0 := by
  have := applyRows_foldl_reductionRows hc moduli.toList (fun m h => hms m (by simpa using h)) #[]
  have h0 : applyRows #[] c = 0 := rfl
  rw [h0, Nat.zero_xor] at this
  unfold treeRows residues
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact this

/-- The left inverse has one row per column. -/
theorem size_leftInverse (rows : Array ℕ) (n : ℕ) : (leftInverse rows n).size = n := by
  rw [leftInverse_eq]; simp

/-- Selecting through the left inverse of injective rows reads the input back: the parity of
`combine f x` on the rows' image of `c` is the parity of `f` on `c`. -/
theorem parity_combine_leftInverse {E : Array ℕ} {n : ℕ} (hinj : RowsInjective E n) {f c : ℕ}
    (hf : f < 2 ^ n) (hc : c < 2 ^ n) :
    parity (combine f (leftInverse E n) &&& applyRows E c) = parity (f &&& c) := by
  rw [parity_combine_and]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hk : k < n
  · congr 1
    rw [testBit_applyRows, size_leftInverse, decide_eq_true hk, Bool.true_and,
      ← parity_combine_and]
    have : combine (leftInverse E n)[k]! E &&& c = c &&& 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hj : j < n
      · rw [testBit_combine_leftInverse hinj hk hj, Bool.and_comm]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega)
          (by omega : n ≤ j)))]
    rw [this, parity_and_two_pow]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (Nat.pow_le_pow_right (by omega)
      (by omega : n ≤ k)))]
    simp

/-- The parity of a gate-part row on gate values, step by step. -/
theorem parity_wgRow (nt : ℕ) (rm : Array ℕ) (gv : ℕ) : ∀ (L : List ℕ) (a : ℕ),
    parity (L.foldl (fun acc idx => if idx < nt then acc else acc ^^^ rm[idx - nt]!) a &&& gv) =
      L.foldl (fun acc idx => acc ^^ (decide (nt ≤ idx) && parity (rm[idx - nt]! &&& gv)))
        (parity (a &&& gv))
  | [], a => rfl
  | i :: L, a => by
    rw [List.foldl_cons, parity_wgRow nt rm gv L, List.foldl_cons]
    congr 1
    by_cases hi : i < nt
    · simp [hi, show ¬ nt ≤ i by omega]
    · simp [hi, Nat.and_xor_distrib_right, parity_xor, show nt ≤ i by omega]

/-- Splitting a selection row at `nt`: on tree residues below `2^nt` followed by the outputs
of masks `rm` on gate values, the parity is that of the tree part on the residues and of the
gate part on the gate values. -/
theorem parity_select_split (nt : ℕ) (rm : Array ℕ) (gv sel tv : ℕ) (htv : tv < 2 ^ nt) :
    parity (sel &&& (tv ||| (applyRows rm gv <<< nt))) =
      (parity (wtRow nt sel &&& tv) ^^ parity (wgRow nt rm sel &&& gv)) := by
  rw [or_shiftLeft_eq_xor htv, Nat.and_xor_distrib_left, parity_xor]
  congr 1
  · congr 1
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_and, wtRow, testBit_foldl_or_if]
    simp only [mem_bits, Nat.zero_testBit, Bool.false_or]
    by_cases hk : k < nt
    · simp [hk]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le htv (Nat.pow_le_pow_right (by omega)
        (by omega : nt ≤ k)))]
      simp
  · rw [wgRow, parity_wgRow, Nat.zero_and, parity_zero, Nat.and_comm, parity_and_eq_foldl]
    refine List.foldl_ext _ _ _ fun _ idx _ => congrArg (_ ^^ ·) ?_
    rw [Nat.testBit_shiftLeft, testBit_applyRows]
    by_cases hi : nt ≤ idx
    · by_cases hr : idx - nt < rm.size
      · simp [hi, hr]
      · rw [getElem!_neg rm _ hr]; simp [hi, hr, parity_zero]
    · simp [hi]

/-- Reduction rows read only the first `n` input bits. -/
theorem reductionRows_getElem!_lt {q : ℕ} (hq : 2 ≤ q) (n i : ℕ) :
    (reductionRows q n)[i]! < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [(reductionRows_spec hq n).2]
  simp [show ¬ j < n by omega]

/-- Every tower core of degree 6 or 8 passes its kernel check. -/
theorem towerCoreOk_all : ∀ q, (pdeg q = 6 ∨ pdeg q = 8) → q ∈ irreduciblesOfDegree (pdeg q) →
    TowerCoreOk q := towerCoreOk_of_mem

/-- **The assembled tables reduce the product**: before pruning, output bit `r < λ` of the
tables on `u` and `b` is bit `r` of `u · b mod p`, given injective rows. -/
theorem buildTables_testBit {lam w p : ℕ} {moduli : Array ℕ} {picks : List Pick}
    (hms : ∀ m ∈ moduli, 2 ≤ m) (hpk : ∀ pk ∈ picks, PickOk pk lam (lam - w))
    (hinj : RowsInjective (assembled (buildAlgs placeBound) lam (lam - w) moduli picks).1
      (lam + (lam - w) - 1))
    (hp : 2 ≤ p) (hlam : lam ≤ pdeg p) {u b : ℕ} (hu : u < 2 ^ lam) (hb : b < 2 ^ (lam - w))
    {r : ℕ} (hr : r < lam) :
    let s := assembled (buildAlgs placeBound) lam (lam - w) moduli picks
    let t := buildTables (buildAlgs placeBound) lam w p moduli picks
    (pmod (pmul u b) p).testBit r =
      (parity (t.2.2.1[r]! &&& residues moduli (pmul u b)) ^^
        parity (t.2.2.2[r]! &&& (⟨lam, lam - w, s.2.1, s.2.2⟩ : Alg).gateValues u b)) := by
  intro s t
  set n2 := lam + (lam - w) - 1
  have hc : pmul u b < 2 ^ n2 := pmul_lt hu hb
  obtain ⟨ev, hE, -, -, hev⟩ := assembleInv_foldl (T := treeRows moduli n2) towerCoreOk_all
    picks hpk (treeRows moduli n2, #[], #[]) ⟨#[], by simp, fun o ho => by simp at ho, rfl,
      fun a _ b _ => rfl⟩
  have hs : s = picks.foldl (assembleStep (buildAlgs placeBound) lam (lam - w))
      (treeRows moduli n2, #[], #[]) := rfl
  rw [← hs] at hE hev
  obtain ⟨hT, hTs⟩ := applyRows_treeRows hms hc
  obtain ⟨-, -, -, -, hrows⟩ := buildTables_spec (buildAlgs placeBound) lam w p moduli picks
  obtain ⟨hwt, hwg⟩ := hrows r hr
  rw [hwt, hwg, ← parity_select_split _ _ _ _ _ (hTs ▸ hT ▸ applyRows_lt _ _)]
  have heval := hev u hu b hb
  rw [Alg.eval_eq] at heval
  rw [heval, ← hT, ← hTs, ← applyRows_append, ← hE, selRow,
    parity_combine_leftInverse hinj (reductionRows_getElem!_lt hp _ _) hc]
  have hrs : r < (reductionRows p n2).size := by rw [size_reductionRows hp]; omega
  rw [← applyRows_reductionRows hp hc, testBit_applyRows, decide_eq_true hrs, Bool.true_and]

open Polynomial in
/-- Powers of distinct irreducibles are coprime. -/
theorem isCoprime_toPoly_ppow {q q' : ℕ} (hq : Irreducible (toPoly q))
    (hq' : Irreducible (toPoly q')) (hne : q ≠ q') (e e' : ℕ) :
    IsCoprime (toPoly (ppow q e)) (toPoly (ppow q' e')) := by
  have h0 : ∀ {x : ℕ}, Irreducible (toPoly x) → x ≠ 0 := fun hx h => by
    rw [h, toPoly_zero] at hx; exact not_irreducible_zero hx
  rw [toPoly_ppow, toPoly_ppow]
  apply IsCoprime.pow
  rw [Irreducible.coprime_iff_not_dvd hq]
  intro hdvd
  exact hne (toPoly_injective (eq_of_monic_of_associated (monic_toPoly (h0 hq))
    (monic_toPoly (h0 hq')) ((hq.dvd_irreducible_iff_associated hq').1 hdvd)))

/-- What a good pick off infinity contributes: an irreducible base, of degree 1 for a linear
place and at least 2 for an irreducible one. -/
theorem goodPick_base {ms : Array ℕ} {na nb : ℕ} {pk : Pick} (h : GoodPick ms na nb pk)
    (hk : pk.kind ≠ .inf) :
    pickModulus pk = ppow pk.poly pk.e ∧ Irreducible (toPoly pk.poly) ∧
      (pk.kind = .lin → pdeg pk.poly = 1) ∧ (pk.kind = .irr → 2 ≤ pdeg pk.poly ∧ pk.poly ∉ ms) := by
  obtain ⟨⟨-, hok⟩, -, hirr⟩ := h
  obtain ⟨kind, poly, e⟩ := pk
  cases kind with
  | inf => exact absurd rfl hk
  | lin =>
    obtain ⟨-, hp | hp⟩ := hok <;> dsimp only at hp <;> subst hp
    · exact ⟨rfl, irreducible_toPoly_two, fun _ => (by decide : pdeg 2 = 1),
        fun h => by cases h⟩
    · exact ⟨rfl, irreducible_toPoly_three, fun _ => (by decide : pdeg 3 = 1),
        fun h => by cases h⟩
  | irr =>
    obtain ⟨hmem, -⟩ := hok
    refine ⟨rfl, irreducible_of_isIrreducible (mem_irreduciblesOfDegree.1 hmem).2.2, ?_, hirr⟩
    intro h; cases h

/-- The place at infinity contributes the trivial modulus. -/
theorem pickModulus_inf {pk : Pick} (h : pk.kind = .inf) : pickModulus pk = 1 := by
  unfold pickModulus; rw [h]

/-- The moduli of two good places with different keys are coprime. -/
theorem isCoprime_pickModulus {ms : Array ℕ} {na nb : ℕ} {a b : Pick} (ha : GoodPick ms na nb a)
    (hb : GoodPick ms na nb b) (hne : pickKey a ≠ pickKey b) :
    IsCoprime (toPoly (pickModulus a)) (toPoly (pickModulus b)) := by
  by_cases hai : a.kind = .inf
  · rw [pickModulus_inf hai, toPoly_one]; exact isCoprime_one_left
  by_cases hbi : b.kind = .inf
  · rw [pickModulus_inf hbi, toPoly_one]; exact isCoprime_one_right
  obtain ⟨hma, hia, hla, hra⟩ := goodPick_base ha hai
  obtain ⟨hmb, hib, hlb, hrb⟩ := goodPick_base hb hbi
  rw [hma, hmb]
  refine isCoprime_toPoly_ppow hia hib ?_ _ _
  intro heq
  apply hne
  unfold pickKey
  rw [heq]
  congr 1
  rcases ha' : a.kind <;> rcases hb' : b.kind <;> simp_all

/-- A tree modulus and the modulus of a good place are coprime. -/
theorem isCoprime_tree_pickModulus {ms : Array ℕ} {na nb m : ℕ} {pk : Pick}
    (hm : m ∈ ms) (hirr : Irreducible (toPoly m)) (hdeg : 2 ≤ pdeg m)
    (hpk : GoodPick ms na nb pk) : IsCoprime (toPoly m) (toPoly (pickModulus pk)) := by
  by_cases hi : pk.kind = .inf
  · rw [pickModulus_inf hi, toPoly_one]; exact isCoprime_one_right
  obtain ⟨hmp, hip, hl, hr⟩ := goodPick_base hpk hi
  rw [hmp, ← ppow_one m]
  refine isCoprime_toPoly_ppow hirr hip ?_ _ _
  rintro rfl
  rcases hk : pk.kind
  · exact hi hk
  · have := hl hk; omega
  · exact (hr hk).2 hm

/-- The tree moduli and the picks' moduli are pairwise coprime. -/
theorem pairwise_isCoprime_moduli {ms : Array ℕ} {na nb : ℕ} {picks : List Pick}
    (hirr : ∀ m ∈ ms, Irreducible (toPoly m)) (hdeg : ∀ m ∈ ms, 2 ≤ pdeg m)
    (hnd : ms.toList.Nodup) (hgood : ∀ pk ∈ picks, GoodPick ms na nb pk)
    (hkeys : (picks.map pickKey).Nodup) :
    ((ms.toList ++ picks.map pickModulus).map toPoly).Pairwise IsCoprime := by
  rw [List.map_append, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hnd.imp_of_mem fun {m m'} hm hm' hne => ?_
    rw [Array.mem_toList_iff] at hm hm'
    rw [← ppow_one m, ← ppow_one m']
    exact isCoprime_toPoly_ppow (hirr m hm) (hirr m' hm') hne _ _
  · rw [List.map_map, List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hkeys
    exact hkeys.imp_of_mem fun ha hb hne => isCoprime_pickModulus (hgood _ ha) (hgood _ hb) hne
  · intro x hx y hy
    simp only [List.mem_map, Array.mem_toList_iff] at hx hy
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨_, ⟨pk, hpk, rfl⟩, rfl⟩ := hy
    exact isCoprime_tree_pickModulus hm (hirr m hm) (hdeg m hm) (hgood pk hpk)

/-- At most one of distinct good places is at infinity. -/
theorem infOrders_length_le {ms : Array ℕ} {na nb : ℕ} {picks : List Pick}
    (hgood : ∀ pk ∈ picks, GoodPick ms na nb pk) (hkeys : (picks.map pickKey).Nodup) :
    ((picks.map pickInfOrder).filter (· ≠ 0)).length ≤ 1 := by
  rw [List.filter_map, List.length_map]
  have hnd : ((picks.filter ((· ≠ 0) ∘ pickInfOrder)).map pickKey).Nodup :=
    (List.filter_sublist.map _).nodup hkeys
  have hsub : (picks.filter ((· ≠ 0) ∘ pickInfOrder)).map pickKey ⊆ [(PlaceKind.inf, 0)] := by
    intro k hk
    simp only [List.mem_map, List.mem_filter, Function.comp, decide_eq_true_eq] at hk
    obtain ⟨pk, ⟨hpk, hinf⟩, rfl⟩ := hk
    have hk : pk.kind = .inf := by
      unfold pickInfOrder at hinf; split at hinf <;> simp_all
    simp [pickKey, hk, (hgood pk hpk).2.1 hk]
  simpa using (hnd.subperm hsub).length_le

/-- The assembled rows are the places' rows, appended in order. -/
theorem assembled_fst (algs : Algs) (na nb : ℕ) : ∀ (picks : List Pick) s,
    (picks.foldl (assembleStep algs na nb) s).1 =
      picks.foldl (fun acc pk => acc ++ (placeAlg algs pk na nb).2) s.1
  | [], _ => rfl
  | pk :: picks, s => by rw [List.foldl_cons, List.foldl_cons, assembled_fst algs na nb picks]; rfl

/-- Two blocks of rows vanish on an input exactly when both do. -/
theorem applyRows_append_eq_zero {A B : Array ℕ} {v : ℕ} :
    applyRows (A ++ B) v = 0 ↔ applyRows A v = 0 ∧ applyRows B v = 0 := by
  rw [applyRows_append, Nat.or_eq_zero_iff, Nat.shiftLeft_eq, Nat.mul_eq_zero]
  simp

/-- Blocks appended in a fold vanish on an input only when each block does. -/
theorem applyRows_foldl_append_eq_zero {α : Type*} (f : α → Array ℕ) {v : ℕ} :
    ∀ (L : List α) (A : Array ℕ), applyRows (L.foldl (fun acc x => acc ++ f x) A) v = 0 →
      applyRows A v = 0 ∧ ∀ x ∈ L, applyRows (f x) v = 0
  | [], _, h => ⟨h, by simp⟩
  | x :: L, A, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := applyRows_foldl_append_eq_zero f L _ h
    rw [applyRows_append_eq_zero] at h1
    exact ⟨h1.1, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1.2
      · exact h2 y hy⟩

/-- **The rows are injective**: the tree rows and the picks' residue rows, for pairwise
coprime moduli covering the degree of the product, annihilate no nonzero product. -/
theorem rowsInjective_assembled {lam w : ℕ} {moduli : Array ℕ} {picks : List Pick}
    (hirr : ∀ m ∈ moduli, Irreducible (toPoly m)) (hdeg2 : ∀ m ∈ moduli, 2 ≤ pdeg m)
    (hnd : moduli.toList.Nodup)
    (hgood : ∀ pk ∈ picks, GoodPick moduli lam (lam - w) pk)
    (hkeys : (picks.map pickKey).Nodup)
    (hsum : (moduli.toList.map pdeg).sum = lam - w)
    (hcover : lam - 1 ≤ (picks.map pickDegree).sum) :
    RowsInjective (assembled (buildAlgs placeBound) lam (lam - w) moduli picks).1
      (lam + (lam - w) - 1) := by
  intro v hv hpar
  have h0 : applyRows (assembled (buildAlgs placeBound) lam (lam - w) moduli picks).1 v = 0 :=
    (applyRows_eq_zero_iff _ _).2 hpar
  rw [assembled, assembled_fst] at h0
  obtain ⟨hT, hP⟩ := applyRows_foldl_append_eq_zero _ _ _ h0
  unfold treeRows at hT
  rw [← Array.foldl_toList] at hT
  obtain ⟨-, hT⟩ := applyRows_foldl_append_eq_zero (fun m => reductionRows m _) _ _ hT
  have hms2 : ∀ m ∈ moduli.toList, 2 ≤ m := fun m hm =>
    two_le_of_pdeg_pos (by have := hdeg2 m (Array.mem_toList_iff.1 hm); omega)
  refine eq_zero_of_residues hms2 (fun pk h => (hgood pk h).1)
    (pairwise_isCoprime_moduli hirr hdeg2 hnd hgood hkeys) (infOrders_length_le hgood hkeys)
    ?_ hv hT hP
  have : (picks.map pickDegree).sum = ((picks.map pickModulus).map pdeg).sum +
      (picks.map pickInfOrder).sum := by
    rw [List.map_map, ← List.sum_map_add]; rfl
  rw [List.map_append, List.sum_append, hsum]
  omega

end FAEST.Crt
