/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Bavc
public import FAEST.FieldAlgebra
public import FAEST.VoleHashChallenge
public import Assay.BinaryField.Bytes
public import Assay.BinaryField.Moduli
public import Assay.Vole.PolynomialHash
import Mathlib.Tactic.Ring

/-!
# Leaf commitments bind their seeds, except for few hash keys

FAEST's leaf commitment (`ParamSet.leafCommit`, not FAEST-EM) expands a key `r` to `4λ` bits,
takes the first `λ` as the leaf's seed `s` and commits to `uhash · s + x` in `F_{2^{3λ}}`, `x`
the other `3λ` bits and `uhash = H0(iv)`. For a fixed IV and tree, two keys with different seeds
and the same commitment fix `uhash`, so at most `2^(2λ)` of the `2^(3λ)` values of `uhash` let
some commitment have two seeds. This is the counting behind the spec's `Fail_uhash`
(Lemma 10.19); the random oracle then makes `uhash` uniform.

## Main results

* `FAEST.size_prg` — the PRG returns the requested number of bytes.
* `FAEST.irreducible_wideField` — `F_{2^{3λ}}` is a field: Assay's `field384`, `field576`,
  `field768`.
* `FAEST.card_ambiguousUhash_le` — at most `2^(2λ)` values of `uhash` make a leaf commitment
  ambiguous between two seeds.
-/

@[expose] public section

namespace FAEST

open Finset Assay Assay.BinaryField VCVio.Algorithms VCVio.Algorithms.Rijndael

/-- The PRG's block cipher has 16-byte blocks. -/
theorem blockBytes_prgCipher (p : ParamSet) : p.prgCipher.blockBytes = 16 := by
  unfold ParamSet.prgCipher; split_ifs <;> rfl

/-- The PRG returns `len` bytes. -/
theorem size_prg (p : ParamSet) (key iv : ByteArray) (tweak len : ℕ) :
    (p.prg key iv tweak len).size = len := by
  -- The loop appends one 16-byte block per round, `⌈len / 16⌉` rounds, then cuts to `len`.
  unfold ParamSet.prg
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, map_pure,
    List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hfold : ∀ (l : List ℕ) (st : ByteArray × ByteArray), (l.foldl (fun b _ =>
      (addWord b.1 0 1, b.2 ++ encryptWithSchedule p.prgCipher (expandKey p.prgCipher key) b.1))
      st).2.size = st.2.size + 16 * l.length := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons a l ih =>
      intro st
      rw [List.foldl_cons, ih]
      simp only [ByteArray.size_append, size_encryptWithSchedule, blockBytes_prgCipher,
        List.length_cons]
      ring
  show (ByteArray.extract _ 0 len).size = len
  rw [ByteArray.size_extract, hfold]
  simp [List.length_range]
  omega

/-- `F_{2^{3λ}}` is Assay's `field384`, `field576` or `field768`. -/
theorem wideField_cases {p : ParamSet} (hp : p ∈ allParamSets) :
    p.wideField = field384 ∨ p.wideField = field576 ∨ p.wideField = field768 := by
  rcases lambda_cases p hp with h | h | h <;> simp [ParamSet.wideField, h, field384, field576, field768]

/-- `F_{2^{3λ}}` has `3λ` bits. -/
theorem wideField_bits {p : ParamSet}
    (hp : p ∈ allParamSets) : p.wideField.bits = 3 * p.lambda := by
  rcases lambda_cases p hp with h | h | h <;> simp [ParamSet.wideField, h]

/-- `F_{2^{3λ}}` is well formed. -/
theorem wideField_wellFormed {p : ParamSet} (hp : p ∈ allParamSets) : p.wideField.WellFormed := by
  rcases wideField_cases hp with h | h | h <;> rw [h]
  exacts [field384_wellFormed, field576_wellFormed, field768_wellFormed]

/-- The modulus of `F_{2^{3λ}}` is irreducible. -/
theorem irreducible_wideField {p : ParamSet} (hp : p ∈ allParamSets) :
    Irreducible p.wideField.modulus := by
  rcases wideField_cases hp with h | h | h <;> rw [h]
  exacts [irreducible_field384, irreducible_field576, irreducible_field768]

/-- Strings of one length, short enough, read as the same element of `F_{2^{3λ}}` are equal. -/
theorem wide_elem_ofLE_injective {p : ParamSet} (hp : p ∈ allParamSets) {b b' : ByteArray}
    (hs : b.size = b'.size) (hb : 8 * b.size ≤ 3 * p.lambda)
    (h : p.wideField.elem (ofLE b) = p.wideField.elem (ofLE b')) : b = b' := by
  -- Both values are below `2^(3λ)`, where reading in the field is injective.
  have hlt : ∀ c : ByteArray, 8 * c.size ≤ 3 * p.lambda → ofLE c < 2 ^ p.wideField.bits :=
    fun c hc => (ofLE_lt c).trans_le (Nat.pow_le_pow_right (by norm_num) (by
      rw [wideField_bits hp]; exact hc))
  have := p.wideField.elem_inj (wideField_wellFormed hp) (hlt b hb) (hlt b' (hs ▸ hb)) h
  rw [← toLE_ofLE b, ← toLE_ofLE b', this, hs]

/-- The `4λ`-bit expansion of a leaf key in tree `i`. -/
def ParamSet.leafExpansion (p : ParamSet) (key iv : ByteArray) (i : ℕ) : ByteArray :=
  p.prg key iv (i + p.leaves - 1) (4 * (p.lambda / 8))

/-- FAEST's leaf commitment: the seed is the expansion's first `λ` bits, the commitment
`uhash · seed + x` with `x` the other `3λ` bits. -/
theorem leafCommit_eq {p : ParamSet} (hem : p.em = false) (key iv uhash : ByteArray) (i : ℕ) :
    p.leafCommit key iv uhash i =
      ((p.leafExpansion key iv i).extract 0 (p.lambda / 8),
        bytesOf (p.wideField.mul (bitsOf uhash)
          (bitsOf ((p.leafExpansion key iv i).extract 0 (p.lambda / 8))) ^^^
          bitsOf ((p.leafExpansion key iv i).extract (p.lambda / 8) (4 * (p.lambda / 8))))
          (3 * (p.lambda / 8))) := by
  simp [ParamSet.leafCommit, ParamSet.leafExpansion, hem]

/-- **Few hash keys make a leaf commitment ambiguous** (spec Lemma 10.19, `Fail_uhash`): for a
fixed IV and tree `i`, at most `2^(2λ)` of the `2^(3λ)` values of `uhash` let two keys with
different seeds have the same commitment. -/
theorem card_ambiguousUhash_le {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    (iv : ByteArray) (i : ℕ) [DecidablePred fun u : {b : ByteArray // b.size = 3 * (p.lambda / 8)} =>
      ∃ r r' : {b : ByteArray // b.size = p.lambda / 8},
        (p.leafCommit r.1 iv u.1 i).1 ≠ (p.leafCommit r'.1 iv u.1 i).1 ∧
          (p.leafCommit r.1 iv u.1 i).2 = (p.leafCommit r'.1 iv u.1 i).2] :
    (univ.filter fun u : {b : ByteArray // b.size = 3 * (p.lambda / 8)} =>
      ∃ r r' : {b : ByteArray // b.size = p.lambda / 8},
        (p.leafCommit r.1 iv u.1 i).1 ≠ (p.leafCommit r'.1 iv u.1 i).1 ∧
          (p.leafCommit r.1 iv u.1 i).2 = (p.leafCommit r'.1 iv u.1 i).2).card ≤
      2 ^ (2 * p.lambda) := by
  classical
  -- Read `uhash` in `F_{2^{3λ}}` (injective), and each key's seed and tail too: a collision
  -- between different seeds is a collision of the hash `u · s + x`, at most `|keys|²` keys `u`.
  have : Fact (Irreducible p.wideField.modulus) := ⟨irreducible_wideField hp⟩
  let K := AdjoinRoot p.wideField.modulus
  let : Fintype K := Fintype.ofEquiv _
    (Equiv.ofBijective _ (p.wideField.elem_bijective (wideField_wellFormed hp)))
  have hlam := eight_mul_lambda_div hp
  have hB := lambda_div_pos hp
  set lb := p.lambda / 8 with hlb
  let seed : {b : ByteArray // b.size = lb} → ByteArray := fun r =>
    (p.leafExpansion r.1 iv i).extract 0 lb
  let tail : {b : ByteArray // b.size = lb} → ByteArray := fun r =>
    (p.leafExpansion r.1 iv i).extract lb (4 * lb)
  have hseed : ∀ r, (seed r).size = lb := fun r => by
    simp [seed, ParamSet.leafExpansion, size_prg]; omega
  have htail : ∀ r, (tail r).size = 3 * lb := fun r => by
    simp [tail, ParamSet.leafExpansion, size_prg]; omega
  let s : {b : ByteArray // b.size = lb} → K := fun r => p.wideField.elem (bitsOf (seed r))
  let x : {b : ByteArray // b.size = lb} → K := fun r => p.wideField.elem (bitsOf (tail r))
  let φ : {b : ByteArray // b.size = 3 * lb} → K := fun u => p.wideField.elem (bitsOf u.1)
  have hφ : Set.InjOn φ ↑(univ : Finset {b : ByteArray // b.size = 3 * lb}) := by
    intro u _ u' _ h
    exact Subtype.ext (wide_elem_ofLE_injective hp (by rw [u.2, u'.2]) (by rw [u.2]; omega) h)
  have hval : ∀ (u : {b : ByteArray // b.size = 3 * lb}) r,
      p.wideField.mul (bitsOf u.1) (bitsOf (seed r)) ^^^ bitsOf (tail r) < 2 ^ (8 * (3 * lb)) :=
    fun u r => by
      have h1 := p.wideField.mul_lt (wideField_wellFormed hp) (bitsOf u.1) (bitsOf (seed r))
      have h2 : bitsOf (tail r) < 2 ^ (8 * (3 * lb)) := by
        have := ofLE_lt (tail r); rwa [htail r] at this
      rw [wideField_bits hp] at h1
      exact Nat.xor_lt_two_pow (by rwa [show 8 * (3 * lb) = 3 * p.lambda by omega]) h2
  calc _ ≤ (univ.filter fun u : K => ∃ r r', s r ≠ s r' ∧ u * s r + x r = u * s r' + x r').card := by
        refine card_le_card_of_injOn φ (fun u hu => ?_) (hφ.mono (by simp))
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
        obtain ⟨r, r', hne, heq⟩ := hu
        rw [leafCommit_eq hem, leafCommit_eq hem] at hne heq
        refine ⟨r, r', fun hs => hne ?_, ?_⟩
        · exact wide_elem_ofLE_injective hp (by rw [hseed, hseed]) (by rw [hseed]; omega) hs
        · have := congrArg ofLE heq
          simp only [bytesOf] at this
          rw [ofLE_toLE (hval u r), ofLE_toLE (hval u r')] at this
          have := congrArg p.wideField.elem this
          simpa only [elem_xor, elem_mul _ (wideField_wellFormed hp)] using this
    _ ≤ Fintype.card {b : ByteArray // b.size = lb} ^ 2 := Vole.card_affineHash_collision_le s x
    _ = 2 ^ (2 * p.lambda) := by rw [card_byteString, ← pow_mul]; congr 1; omega

end FAEST
