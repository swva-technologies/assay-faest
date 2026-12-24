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
public import FAEST.CrtLiftColumns
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The CRT lift is injective

The verifier's key is `Δ = W_CRT · Δ'`, with `Δ'` the low `λ - w_grind` bits of `chall_3`.
`W_CRT` lifts residues to a polynomial: its column `j`, for residue bit `b` of tree modulus
`M`, is `x^b` modulo `M` and `0` modulo the other tree moduli (`Tables.crtLiftHolds`, proved
for the derived tables by `ParamSet.crtLiftHolds_tables`). Reducing modulo the tree moduli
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

/-- **Different grinding-valid challenges give different keys.** For a parameter set with
derived CRT tables (which pass the lift check, `ParamSet.crtLiftHolds_tables`), two challenges
`chall_3` of `λ/8` bytes whose top `w_grind` bits are zero and whose keys `Δ` are the same element
of `F_{2^λ}` are equal. -/
theorem challengeDelta_injective {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) {c c' : ByteArray}
    (hc : c.size = p.lambda / 8) (hc' : c'.size = p.lambda / 8) (hg : p.grindOk c = true)
    (hg' : p.grindOk c' = true)
    (h : p.field.elem (p.challengeDelta t c) = p.field.elem (p.challengeDelta t c')) :
    c = c' := by
  have ht := ParamSet.crtLiftHolds_tables htab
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

/-- **The key map is injective** on the grinding-valid challenges, for the derived tables: the
injective key map of `prEvent_nmaExperiment_faest_le`. -/
theorem deltaKey_injective {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) : Function.Injective (p.deltaKey t) :=
  fun c c' h => Subtype.ext (Subtype.ext
    (challengeDelta_injective hp htab c.1.2 c'.1.2 c.2 c'.2 h))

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

/-- **On grinding-valid challenges the raw key is the verifier's key**, for the derived
tables. -/
theorem rawKey_eq_deltaKey {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (c : p.RawChallenge)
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
      Subtype.ext (challengeDelta_injective hp htab c.2 c'.2 hc hc' h)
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
