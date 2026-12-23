/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.WordBits
public import FAEST.VoleHashChallenge
public import FAEST.Sign
public import FAEST.VoleModel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The CRT lift is injective

The verifier's key is `Δ = W_CRT · Δ'`, with `Δ'` the low `λ - w_grind` bits of `chall_3`.
`W_CRT` lifts residues to a polynomial: its column `j`, for residue bit `b` of tree modulus
`M`, is `x^b` modulo `M` and `0` modulo the other tree moduli (`Tables.crtLiftHolds`, checked
on the derived tables by `lake exe crt_tables`). Reducing modulo the tree moduli
(`Crt.residues`) therefore undoes the lift: it is XOR-linear, because `pmod` is the remainder
in `F₂[x]` (`toPoly_pmod`), and it sends column `j` back to `e_j`. So `Δ'` is read back from
`Δ`, and different grinding-valid challenges give different keys.

## Main results

* `FAEST.Crt.toPoly_pmod` — `pmod a m` is the remainder of `a` modulo `m` in `F₂[x]`.
* `FAEST.residues_matMulTbl_wCrt` — the residues of `W_CRT · Δ'` are `Δ'`.
* `FAEST.matMulTbl_wCrt_injective` — `Δ' ↦ W_CRT · Δ'` is injective on `λ - w_grind` bits.
* `FAEST.challengeDelta_injective` — two grinding-valid challenges `chall_3` with the same key
  `Δ` in `F_{2^λ}` are equal.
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

end Crt

/-! ## The lift and its left inverse -/

/-- Column `j` of the stored `W_CRT` is its product with `e_j`. -/
theorem matMulTbl_wCrt_two_pow (t : Crt.Tables) {j : ℕ} (hj : j < t.nDelta) :
    matMulTbl t.wCrt (2 ^ j) t.lam = t.crtCols[j]! := by
  have hcol : t.crtCols[j]! = (List.range t.lam).foldl (fun acc r =>
      if t.wCrt[r]!.testBit j then acc ||| (1 <<< r) else acc) 0 := by
    simp [Crt.Tables.crtCols, hj]
  rw [hcol]
  unfold matMulTbl
  congr 1
  funext acc r
  rw [parity_and_two_pow]

/-- **The residues of `W_CRT · Δ'` are `Δ'`**, for tables whose lift is checked. -/
theorem residues_matMulTbl_wCrt {t : Crt.Tables} (ht : t.crtLiftHolds = true) {d : ℕ}
    (hd : d < 2 ^ t.nDelta) : Crt.residues t.moduli (matMulTbl t.wCrt d t.lam) = d := by
  -- Both sides are XOR-linear in `d`, and the check gives the basis vectors.
  have eq_self_of_xor_linear : ∀ {L : ℕ → ℕ}, (∀ a b, L (a ^^^ b) = L a ^^^ L b) → ∀ {n : ℕ},
      (∀ j < n, L (2 ^ j) = 2 ^ j) → ∀ d < 2 ^ n, L d = d := by
    intro L hL n h
    -- Split off the top bit, by induction on `n`.
    have h0 : L 0 = 0 := by
      have := hL 0 0
      rwa [Nat.xor_self, Nat.xor_self] at this
    induction n with
    | zero =>
      intro d hd
      rw [show d = 0 by simpa using hd, h0]
    | succ n ih =>
      intro d hd
      have hsplit : d = d % 2 ^ n ^^^ (if d.testBit n then 2 ^ n else 0) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy i n with hi | rfl | hi
        · split <;> simp [hi, hi.ne']
        · split <;> simp_all
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right two_pos hi))]
          split <;> simp [show ¬ i < n by omega, hi.ne]
      have hlow := ih (fun j hj => h j (by omega)) (d % 2 ^ n) (Nat.mod_lt _ (by positivity))
      rw [hsplit, hL, hlow]
      split
      · rw [h n (by omega)]
      · rw [h0]
  refine eq_self_of_xor_linear (L := fun d => Crt.residues t.moduli (matMulTbl t.wCrt d t.lam))
    (fun a b => by simp only [matMulTbl_xor, Crt.residues, Crt.residuesFrom_xor]) ?_ d hd
  intro j hj
  simp only [Crt.Tables.crtLiftHolds, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at ht
  rw [matMulTbl_wCrt_two_pow t hj, (ht.2 j hj).2, Nat.one_shiftLeft]

/-- **The CRT lift is injective** on `λ - w_grind` bits, for tables whose lift is checked. -/
theorem matMulTbl_wCrt_injective {t : Crt.Tables} (ht : t.crtLiftHolds = true) {a b : ℕ}
    (ha : a < 2 ^ t.nDelta) (hb : b < 2 ^ t.nDelta)
    (h : matMulTbl t.wCrt a t.lam = matMulTbl t.wCrt b t.lam) : a = b := by
  rw [← residues_matMulTbl_wCrt ht ha, h, residues_matMulTbl_wCrt ht hb]

/-! ## The verifier's key -/

/-- The verifier's key `Δ = W_CRT · Δ'` for `chall_3`, with `Δ'` its low `λ - w_grind` bits. -/
def ParamSet.challengeDelta (p : ParamSet) (t : Crt.Tables) (chall3 : ByteArray) : ℕ :=
  matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda

/-- The verifier's VOLE reconstruction uses the key `challengeDelta`. -/
theorem voleReconstructWith_delta {p : ParamSet} {hash0 hash1 hash5 : ByteArray → ByteArray}
    {t : Crt.Tables} {iv chall3 decom c cMult : ByteArray} {r : VoleReconstruction}
    (h : p.voleReconstructWith hash0 hash1 hash5 t iv chall3 decom c cMult = some r) :
    r.delta = p.challengeDelta t chall3 := by
  unfold ParamSet.voleReconstructWith at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-- `matMulTbl` sets only its first `cols` bits. -/
theorem matMulTbl_lt (table : Array ℕ) (src cols : ℕ) : matMulTbl table src cols < 2 ^ cols :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_matMulTbl]; simp [show ¬ i < cols by omega]

/-- A parameter set's derived tables have its `λ` and `λ - w_grind`. -/
theorem tables_dims {p : ParamSet} {t : Crt.Tables} (h : p.tables = some t) :
    t.lam = p.lambda ∧ t.nDelta = p.lambda - p.wGrind := by
  unfold ParamSet.tables at h
  obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.1 h
  have hfind := List.find?_some hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hfind
  unfold Crt.deriveTables Crt.deriveTablesWith at ht
  simp only at ht
  split at ht
  · exact absurd ht (by simp)
  · obtain rfl := Option.some.inj ht
    exact ⟨hfind.1.1, by rw [hfind.1.1, hfind.2]⟩

/-- The grinding bits are among the challenge's `λ` bits. -/
theorem wGrind_le_lambda : ∀ p ∈ allParamSets, p.wGrind ≤ p.lambda := by decide

/-- The bits of a grinding-valid challenge are below `2^(λ - w_grind)`. -/
theorem bitsOf_lt_of_grindOk {p : ParamSet} (hp : p ∈ allParamSets) {x : ByteArray}
    (hx : x.size = p.lambda / 8) (hg : p.grindOk x = true) :
    bitsOf x < 2 ^ (p.lambda - p.wGrind) := by
  have hbound : bitsOf x < 2 ^ p.lambda := by
    unfold bitsOf; rw [← eight_mul_lambda_div hp, ← hx]; exact ofLE_lt x
  have hw := wGrind_le_lambda p hp
  unfold ParamSet.grindOk at hg
  simp only [decide_eq_true_eq] at hg
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_cases hi' : i < p.lambda
  · have := testBit_slice (bitsOf x) (p.lambda - p.wGrind) p.wGrind (i - (p.lambda - p.wGrind))
      (by omega)
    rw [hg, Nat.zero_testBit, show p.lambda - p.wGrind + (i - (p.lambda - p.wGrind)) = i by
      omega] at this
    exact this.symm
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hbound (Nat.pow_le_pow_right two_pos
      (by omega)))

/-- **Different grinding-valid challenges give different keys.** For a parameter set whose
derived CRT tables pass the lift check (`Tables.crtLiftHolds`, tested on every table set by
`lake exe crt_tables`), two challenges `chall_3` of `λ/8` bytes whose top `w_grind` bits are
zero and whose keys `Δ` are the same element of `F_{2^λ}` are equal. -/
theorem challengeDelta_injective {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (ht : t.crtLiftHolds = true) {c c' : ByteArray}
    (hc : c.size = p.lambda / 8) (hc' : c'.size = p.lambda / 8) (hg : p.grindOk c = true)
    (hg' : p.grindOk c' = true)
    (h : p.field.elem (p.challengeDelta t c) = p.field.elem (p.challengeDelta t c')) :
    c = c' := by
  -- `elem` is injective below `2^λ`, the lift is injective on `λ - w_grind` bits, and those
  -- bits are all of a grinding-valid challenge.
  obtain ⟨hlam, hn⟩ := tables_dims htab
  have hF := field_wellFormed hp
  have hlt : ∀ x, p.challengeDelta t x < 2 ^ p.field.bits := fun x => by
    rw [field_bits]; exact matMulTbl_lt _ _ _
  have hd := p.field.elem_inj hF (hlt c) (hlt c') h
  unfold ParamSet.challengeDelta at hd
  rw [← hn, ← hlam] at hd
  have hs := matMulTbl_wCrt_injective ht (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)) hd
  have hfull : ∀ x : ByteArray, x.size = p.lambda / 8 → p.grindOk x = true →
      bitsOf x = slice (bitsOf x) 0 t.nDelta := fun x hx hgx => by
    rw [slice, Nat.shiftRight_zero, hn, Nat.mod_eq_of_lt (bitsOf_lt_of_grindOk hp hx hgx)]
  have hb : bitsOf c = bitsOf c' := by rw [hfull c hc hg, hfull c' hc' hg']; exact hs
  unfold bitsOf at hb
  rw [← toLE_ofLE c, ← toLE_ofLE c', hb, hc, hc']

/-- The challenges `chall_3` that pass grinding: `λ/8` bytes whose top `w_grind` bits are
zero. -/
abbrev ParamSet.GrindChallenge (p : ParamSet) :=
  {c : {b : ByteArray // b.size = p.lambda / 8} // p.grindOk c.1 = true}

/-- The key of a grinding-valid challenge, in `F_{2^λ}`. -/
noncomputable def ParamSet.deltaKey (p : ParamSet) (t : Crt.Tables) (c : p.GrindChallenge) :
    AdjoinRoot p.field.modulus :=
  p.field.elem (p.challengeDelta t c.1.1)

/-- **The key map is injective** on the grinding-valid challenges, for tables whose lift is
checked: the injective key map of `prEvent_nmaExperiment_faest_le`. -/
theorem deltaKey_injective {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (ht : t.crtLiftHolds = true) : Function.Injective (p.deltaKey t) :=
  fun c c' h => Subtype.ext (Subtype.ext
    (challengeDelta_injective hp htab ht c.1.2 c'.1.2 c.2 c'.2 h))

/-- Numbers below `2^(λ - w_grind)`, written as `λ/8` bytes, pass grinding. -/
theorem grindOk_toLE {p : ParamSet} (hp : p ∈ allParamSets) {d : ℕ}
    (hd : d < 2 ^ (p.lambda - p.wGrind)) : p.grindOk (toLE d (p.lambda / 8)) = true := by
  have hd' : d < 2 ^ (8 * (p.lambda / 8)) :=
    lt_of_lt_of_le hd (Nat.pow_le_pow_right two_pos (by rw [eight_mul_lambda_div hp]; omega))
  unfold ParamSet.grindOk slice bitsOf
  rw [ofLE_toLE hd', decide_eq_true_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hd,
    Nat.zero_mod]

/-- The grinding-valid challenges are `2^(λ - w_grind)`. -/
theorem card_grindChallenge {p : ParamSet} (hp : p ∈ allParamSets) :
    Fintype.card p.GrindChallenge = 2 ^ (p.lambda - p.wGrind) := by
  -- Reading the bytes as a number is a bijection onto the numbers below `2^(λ - w_grind)`.
  have hlt : ∀ d : Fin (2 ^ (p.lambda - p.wGrind)), d.1 < 2 ^ (8 * (p.lambda / 8)) := fun d =>
    lt_of_lt_of_le d.2 (Nat.pow_le_pow_right two_pos
      (by rw [eight_mul_lambda_div hp]; omega))
  let e : p.GrindChallenge ≃ Fin (2 ^ (p.lambda - p.wGrind)) :=
    { toFun := fun c => ⟨bitsOf c.1.1, bitsOf_lt_of_grindOk hp c.1.2 c.2⟩
      invFun := fun d => ⟨⟨toLE d.1 (p.lambda / 8), size_toLE _ _⟩, grindOk_toLE hp d.2⟩
      left_inv := fun c => Subtype.ext (Subtype.ext (by
        change toLE (ofLE c.1.1) (p.lambda / 8) = c.1.1
        have := toLE_ofLE c.1.1
        rwa [c.1.2] at this))
      right_inv := fun d => Fin.ext (by
        change ofLE (toLE d.1 (p.lambda / 8)) = d.1
        rw [ofLE_toLE (hlt d)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ## A key for every raw challenge -/

/-- The raw challenges `chall_3`: all strings of `λ/8` bytes, before the grinding check. -/
abbrev ParamSet.RawChallenge (p : ParamSet) := {b : ByteArray // b.size = p.lambda / 8}

/-- A bijection from the raw challenges to `F_{2^λ}` that is the key `Δ = W_CRT · Δ'` on every
grinding-valid challenge, when there is one (`rawKey_eq_deltaKey`), and the byte reading
otherwise. The verifier rejects the other challenges, so their keys are never used; giving them
distinct keys makes the key map injective on all `2^λ` raw challenges. -/
noncomputable def ParamSet.rawKey (p : ParamSet) (hp : p ∈ allParamSets) (t : Crt.Tables) :
    p.RawChallenge ≃ AdjoinRoot p.field.modulus := by
  classical
  exact if h : ∃ g : p.RawChallenge ≃ AdjoinRoot p.field.modulus,
      ∀ c (hc : p.grindOk c.1 = true), g c = p.deltaKey t ⟨c, hc⟩ then h.choose
    else p.elemEquiv hp

/-- The key map on raw challenges is injective. -/
theorem rawKey_injective {p : ParamSet} (hp : p ∈ allParamSets) (t : Crt.Tables) :
    Function.Injective (p.rawKey hp t) :=
  (p.rawKey hp t).injective

/-- **On grinding-valid challenges the raw key is the verifier's key**, for tables whose lift
is checked. -/
theorem rawKey_eq_deltaKey {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (ht : t.crtLiftHolds = true) (c : p.RawChallenge)
    (hc : p.grindOk c.1 = true) : p.rawKey hp t c = p.deltaKey t ⟨c, hc⟩ := by
  -- The valid keys are injective (`deltaKey_injective`), and both sides have `2^λ` elements,
  -- so the partial map extends to a bijection.
  classical
  let : Fintype (AdjoinRoot p.field.modulus) := Fintype.ofEquiv _ (p.elemEquiv hp)
  have hex : ∃ g : p.RawChallenge ≃ AdjoinRoot p.field.modulus,
      ∀ c (hc : p.grindOk c.1 = true), g c = p.deltaKey t ⟨c, hc⟩ := by
    let f : p.RawChallenge → AdjoinRoot p.field.modulus := fun c =>
      p.field.elem (p.challengeDelta t c.1)
    have hcard : Fintype.card p.RawChallenge = (Finset.univ : Finset (AdjoinRoot
        p.field.modulus)).card := by
      rw [Finset.card_univ, Fintype.card_congr (p.elemEquiv hp)]
    have hinj : Set.InjOn f {c | p.grindOk c.1 = true} := fun c hc c' hc' h =>
      Subtype.ext (challengeDelta_injective hp htab ht c.2 c'.2 hc hc' h)
    obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq hcard
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    exact ⟨g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), fun c hc => hg c hc⟩
  unfold ParamSet.rawKey
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec c hc

/-- The raw challenges are `2^λ` strings. -/
theorem card_rawChallenge {p : ParamSet} (hp : p ∈ allParamSets) :
    Fintype.card p.RawChallenge = 2 ^ p.lambda := by
  rw [card_byteString, eight_mul_lambda_div hp]

end FAEST
