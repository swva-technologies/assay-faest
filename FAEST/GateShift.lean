/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.H5Oracle

/-!
# Moving the hidden gate hashes

Each gate's two hashes are `H5` at the verifier's point `gateKey` and at the other point,
`gateKey ⊕ u'`; `c_mult` reads their XOR (`gateValues_xor`). The witness swap moves the masks,
and `c_mult` stays only if each gate's XOR absorbs the move. The table `h5Override` answers each
gate's other point, at the swapped prover's `u'`, by the original other-point hash plus a shift
`S e`: the verifier's points keep their hashes and each XOR moves by `S e`
(`gateValues_h5Override`). The other points are the ones the signer derives, never the verifier's,
so in the fresh-derivation world their answers are uniform and the move preserves the
distribution.
-/

@[expose] public section

namespace FAEST

open Finset Assay

variable (p : ParamSet)

/-- Gate points of distinct gates or distinct points differ, below `2^32` gates and `2^λ`. -/
theorem ParamSet.h5Point_inj {iv : ByteArray} {e e' l l' : ℕ} (he : e < 2 ^ 32) (he' : e' < 2 ^ 32)
    (hl : l < 2 ^ (8 * (p.lambda / 8))) (hl' : l' < 2 ^ (8 * (p.lambda / 8)))
    (h : p.h5Point iv e l = p.h5Point iv e' l') : e = e' ∧ l = l' := by
  unfold ParamSet.h5Point at h
  obtain ⟨h1, h2⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_right h (by simp [bytesOf, Assay.size_toLE])
  obtain ⟨-, h3⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_right h1 (by rw [size_u32le, size_u32le])
  refine ⟨u32le_injective he he' h3, ?_⟩
  have := congrArg Assay.ofLE h2
  simp only [bytesOf] at this
  rwa [Assay.ofLE_toLE hl, Assay.ofLE_toLE hl'] at this

/-- The table `g` with gate `e`'s point `pt e` answered by `val e`, for the gates `e < nMult`. -/
def ParamSet.h5Override (g : p.H5In → H5Out) (iv : ByteArray) (pt : ℕ → ℕ) (val : ℕ → H5Out) :
    p.H5In → H5Out := fun x =>
  match (List.range p.nMult).find? (fun e => decide (x.1 = p.h5Point iv e (pt e))) with
  | some e => val e
  | none => g x

/-- **The overridden table at a gate point**: `val e` at gate `e`'s overridden point, `g`
elsewhere. -/
theorem ParamSet.h5Override_h5Point (g : p.H5In → H5Out) {iv : ByteArray} (hiv : iv.size = ivBytes)
    (pt : ℕ → ℕ) (val : ℕ → H5Out) (hn : p.nMult ≤ 2 ^ 32)
    (hpt : ∀ e < p.nMult, pt e < 2 ^ (8 * (p.lambda / 8))) {e l : ℕ} (he : e < p.nMult)
    (hl : l < 2 ^ (8 * (p.lambda / 8))) :
    p.h5Override g iv pt val ⟨p.h5Point iv e l, p.size_h5Point hiv e l⟩ =
      if l = pt e then val e else g ⟨p.h5Point iv e l, p.size_h5Point hiv e l⟩ := by
  unfold ParamSet.h5Override
  by_cases hle : l = pt e
  · subst hle
    have hfind : (List.range p.nMult).find? (fun e' => decide (p.h5Point iv e (pt e) =
        p.h5Point iv e' (pt e'))) = some e := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp, e, by simpa using he, by simp, fun j hj => ?_⟩
      simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      intro h
      have hje : j < e := hj
      have := (p.h5Point_inj (by omega) (by omega) (hpt e he) (hpt j (by omega)) h).1
      omega
    simp only [hfind, ↓reduceIte]
  · have hfind : (List.range p.nMult).find? (fun e' => decide (p.h5Point iv e l =
        p.h5Point iv e' (pt e'))) = none := by
      rw [List.find?_eq_none]
      intro j hj
      simp only [decide_eq_true_eq]
      intro h
      have hj' := List.mem_range.1 hj
      obtain ⟨rfl, rfl⟩ := p.h5Point_inj (by omega) (by omega) hl (hpt j hj') h
      exact hle rfl
    simp only [hfind, hle, ↓reduceIte]



/-- The gate hashes against a table, gate by gate. -/
theorem ParamSet.gateValues_getElem! (t : Crt.Tables) (hash5 : ByteArray → ByteArray)
    (iv : ByteArray) (sv : Array ℕ × Array ℕ) {e : ℕ} (he : e < p.nMult) :
    (p.gateValues hash5 t iv sv)[e]! = (p.gateHashWith hash5 iv e (p.gateLeft t sv.2 e),
      p.gateHashWith hash5 iv e (p.gateLeft t sv.2 e ^^^ p.uLam sv)) := by
  unfold ParamSet.gateValues
  rw [getElem!_pos _ e (by simpa using he)]
  simp

/-- The gate hashes are the verifier's point `gateKey` and the other point, in the order of the
parity. Their XOR is the two points' hashes' XOR. -/
theorem ParamSet.gateValues_xor (t : Crt.Tables) (hash5 : ByteArray → ByteArray)
    (iv chall3 : ByteArray) (sv : Array ℕ × Array ℕ) {e : ℕ} (he : e < p.nMult) :
    (p.gateValues hash5 t iv sv)[e]!.1 ^^^ (p.gateValues hash5 t iv sv)[e]!.2 =
      p.gateHashWith hash5 iv e (p.gateKey t chall3 sv e) ^^^
        p.gateHashWith hash5 iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv) := by
  rw [p.gateValues_getElem! t hash5 iv sv he]
  unfold ParamSet.gateKey
  split
  · simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact Nat.xor_comm _ _
  · rfl



/-- **Moving the hidden gate hashes**: the table with each gate's other point, at the second
prover's `u'`, answered by the first prover's other-point hash plus `S e`. Its verifier points
keep their hashes, and each gate's XOR moves by `S e`. -/
theorem ParamSet.gateValues_h5Override (t : Crt.Tables) (g : p.H5In → H5Out) {iv : ByteArray}
    (hiv : iv.size = ivBytes) (chall3 : ByteArray) (sv sv' : Array ℕ × Array ℕ) (S : ℕ → ℕ)
    (hS : ∀ e, S e < 2 ^ 16) (hn : p.nMult ≤ 2 ^ 32)
    (hkey : ∀ e < p.nMult, p.gateKey t chall3 sv' e = p.gateKey t chall3 sv e)
    (hR : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)))
    (hu' : p.uLam sv' < 2 ^ (8 * (p.lambda / 8)))
    (hne : p.uLam sv' ≠ 0) :
    let g' := p.h5Override g iv (fun e => p.gateKey t chall3 sv e ^^^ p.uLam sv') (fun e =>
      ⟨bytesOf (bitsOf (g ⟨p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv),
        p.size_h5Point hiv e _⟩).1 ^^^ S e) 2, by simp [bytesOf, Assay.size_toLE]⟩)
    (∀ e < p.nMult, p.gateHashWith (p.hash5Of g') iv e (p.gateKey t chall3 sv e) =
      p.gateHashWith (p.hash5Of g) iv e (p.gateKey t chall3 sv e)) ∧
    ∀ e < p.nMult, (p.gateValues (p.hash5Of g') t iv sv')[e]!.1 ^^^
        (p.gateValues (p.hash5Of g') t iv sv')[e]!.2 =
      (p.gateValues (p.hash5Of g) t iv sv)[e]!.1 ^^^ (p.gateValues (p.hash5Of g) t iv sv)[e]!.2 ^^^
        S e := by
  intro g'
  have hpt : ∀ e < p.nMult, p.gateKey t chall3 sv e ^^^ p.uLam sv' < 2 ^ (8 * (p.lambda / 8)) :=
    fun e he => Nat.xor_lt_two_pow (hR e he) hu'
  have hrev : ∀ e < p.nMult, p.gateHashWith (p.hash5Of g') iv e (p.gateKey t chall3 sv e) =
      p.gateHashWith (p.hash5Of g) iv e (p.gateKey t chall3 sv e) := fun e he => by
    rw [p.gateHashWith_hash5Of g' hiv, p.gateHashWith_hash5Of g hiv]
    simp only [g']
    rw [p.h5Override_h5Point g hiv _ _ hn hpt he (hR e he)]
    have : p.gateKey t chall3 sv e ≠ p.gateKey t chall3 sv e ^^^ p.uLam sv' := by
      intro h
      apply hne
      have := congrArg (p.gateKey t chall3 sv e ^^^ ·) h
      simpa [← Nat.xor_assoc] using this.symm
    simp only [this, ↓reduceIte]
  refine ⟨hrev, fun e he => ?_⟩
  rw [p.gateValues_xor t _ iv chall3 sv' he, p.gateValues_xor t _ iv chall3 sv he, hkey e he,
    hrev e he]
  rw [p.gateHashWith_hash5Of g' hiv, p.gateHashWith_hash5Of g hiv (l := _ ^^^ p.uLam sv)]
  simp only [g']
  rw [p.h5Override_h5Point g hiv _ _ hn hpt he (hpt e he)]
  simp only [↓reduceIte, bitsOf, bytesOf]
  have hlt : Assay.ofLE (g ⟨p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv),
      p.size_h5Point hiv e _⟩).1 < 2 ^ (8 * 2) := by
    have := Assay.ofLE_lt (g ⟨p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv),
      p.size_h5Point hiv e _⟩).1
    rwa [(g _).2] at this
  rw [Assay.ofLE_toLE (Nat.xor_lt_two_pow hlt (hS e)), ← Nat.xor_assoc]

end FAEST
