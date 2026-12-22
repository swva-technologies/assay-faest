/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Field
public import Assay.BinaryField.Moduli
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.IntervalCases

/-!
# The fields are Galois fields, and bytes embed as a subfield

The executable fields of `FAEST.Field` mean what the specification says (Section 2). For every
parameter set, `ParamSet.field` is one of Assay's `field128`, `field192`, `field256`, whose
moduli are irreducible, so its numbers below `2^λ` are the elements of `GaloisField 2 λ`
(through `Assay.BinaryField.elem`, which reads a number as a class in
`F₂[x] / (modulus)`). The reference's `β` is a root of the AES modulus
`x^8 + x^4 + x^3 + x + 1` in that field, so `x ↦ β` is an algebra homomorphism from the AES
field `F_{2^8}` (`Assay.BinaryField.field8`); `byteCombineBits` computes it, hence is injective
and multiplicative, and `sqBits` is squaring on the bits of a byte.

The kernel checks the root and the 256 squares on the structurally recursive `mulBits`
(Assay's kernel-friendly product, proved equal to field multiplication).

## Main results

* `FAEST.irreducible_field`, `FAEST.nonempty_algEquiv_galoisField`: the field of every
  parameter set is `GaloisField 2 λ`.
* `FAEST.aeval_betaRoot`: `β` is a root of the AES modulus.
* `FAEST.byteEmbedding`, `FAEST.elem_byteCombineBits`: `byteCombineBits` is the embedding
  `F_{2^8} → F_{2^λ}` sending `x` to `β`.
* `FAEST.byteCombineBits_injective`, `FAEST.elem_byteCombineBits_mul`: it is injective and
  multiplicative.
* `FAEST.elem_byteCombineSq`: `byteCombineSq` of the bits of a byte is the square of its
  embedding.
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Polynomial

/-- Every parameter set has `λ ∈ {128, 192, 256}`. -/
theorem lambda_cases : ∀ p ∈ allParamSets, p.lambda = 128 ∨ p.lambda = 192 ∨ p.lambda = 256 := by
  -- Twelve concrete parameter sets.
  decide

/-- The executable value of the AES modulus `x^8 + x^4 + x^3 + x + 1` at `a`, in `F`. -/
def aesModulusAt (F : BinaryField) (a : Nat) : Nat :=
  let a2 := F.mulBits a a
  let a4 := F.mulBits a2 a2
  F.mulBits a4 a4 ^^^ a4 ^^^ F.mulBits a2 a ^^^ a ^^^ 1

/-- `β` is below `2^λ`, and the AES modulus vanishes at it (checked by the kernel). -/
theorem aesModulusAt_betaRoot :
    ∀ p ∈ allParamSets, p.betaRoot < 2 ^ p.field.bits ∧ aesModulusAt p.field p.betaRoot = 0 := by
  -- Evaluated by the kernel on the structurally recursive `mulBits`.
  decide +kernel

/-- `ParamSet.field` is one of Assay's three fields. -/
theorem field_cases {p : ParamSet} (hp : p ∈ allParamSets) :
    p.field = field128 ∨ p.field = field192 ∨ p.field = field256 := by
  -- Unfold `field` at each of the three values of `λ`.
  rcases lambda_cases p hp with h | h | h <;> simp [ParamSet.field, h, field128, field192, field256]

/-- The field of `p` has degree `λ`. -/
theorem field_bits (p : ParamSet) : p.field.bits = p.lambda := by
  -- Both branches of `field` have degree `λ`.
  unfold ParamSet.field; split <;> simp_all

/-- The field of every parameter set is well formed. -/
theorem field_wellFormed {p : ParamSet} (hp : p ∈ allParamSets) : p.field.WellFormed := by
  rcases field_cases hp with h | h | h <;> rw [h]
  exacts [field128_wellFormed, field192_wellFormed, field256_wellFormed]

/-- The modulus of every parameter set's field is irreducible. -/
theorem irreducible_field {p : ParamSet} (hp : p ∈ allParamSets) :
    Irreducible p.field.modulus := by
  rcases field_cases hp with h | h | h <;> rw [h]
  exacts [irreducible_field128, irreducible_field192, irreducible_field256]

/-- The field of every parameter set is `GaloisField 2 λ`. -/
theorem nonempty_algEquiv_galoisField {p : ParamSet} (hp : p ∈ allParamSets) :
    letI := Fact.mk (irreducible_field hp)
    Nonempty (AdjoinRoot p.field.modulus ≃ₐ[ZMod 2] GaloisField 2 p.lambda) := by
  have h := p.field.nonempty_algEquiv_galoisField (field_wellFormed hp) (irreducible_field hp)
  rwa [field_bits] at h

/-- `β` is a root of the AES modulus `x^8 + x^4 + x^3 + x + 1` in `F_{2^λ}`. -/
theorem aeval_betaRoot {p : ParamSet} (hp : p ∈ allParamSets) :
    aeval (p.field.elem p.betaRoot) field8.modulus = 0 := by
  -- Read the kernel's computation `aesModulusAt β = 0` in the quotient, product by product.
  obtain ⟨hlt, h0⟩ := aesModulusAt_betaRoot p hp
  have hF := field_wellFormed hp
  have m2 := p.field.mulBits_spec hF hlt hlt
  have m4 := p.field.mulBits_spec hF m2.1 m2.1
  have m8 := p.field.mulBits_spec hF m4.1 m4.1
  have m3 := p.field.mulBits_spec hF m2.1 hlt
  have he := congrArg p.field.elem h0
  simp only [aesModulusAt, BinaryField.elem_xor, m8.2, m4.2, m3.2, m2.2, BinaryField.elem_zero,
    BinaryField.elem_one] at he
  rw [modulus_field8]
  simp only [map_add, map_pow, aeval_X, map_one]
  linear_combination he

/-- The embedding of the AES field `F_{2^8}` into `F_{2^λ}` that sends `x` to `β`. -/
noncomputable def byteEmbedding {p : ParamSet} (hp : p ∈ allParamSets) :
    AdjoinRoot field8.modulus →ₐ[ZMod 2] AdjoinRoot p.field.modulus :=
  AdjoinRoot.liftAlgHom field8.modulus (Algebra.ofId _ _) (p.field.elem p.betaRoot)
    (by rw [← aeval_betaRoot hp, aeval_def]; rfl)

/-- `mulPow`, read in the quotient, is a power. -/
theorem elem_mulPow {F : BinaryField} (hF : F.WellFormed) (a i : ℕ) :
    F.elem (mulPow F a i) = F.elem a ^ i := by
  -- Induction on `i`, one product at a time.
  induction i with
  | zero => simp [mulPow, BinaryField.elem_one]
  | succ i ih => rw [mulPow, F.elem_mul hF, ih, pow_succ]

/-- Entry `i` of `byteBits b` is bit `i` of `b`. -/
theorem getElem!_byteBits (b : ℕ) {i : ℕ} (hi : i < 8) : (byteBits b)[i]! = (b >>> i) % 2 := by
  -- Eight literal entries.
  interval_cases i <;> simp [byteBits]

/-- `byteCombineBits` computes the embedding: `Σ bᵢ β^i` is the image of `Σ bᵢ x^i`. -/
theorem elem_byteCombineBits {p : ParamSet} (hp : p ∈ allParamSets) {b : ℕ} (hb : b < 256) :
    p.field.elem (p.byteCombineBits b) = byteEmbedding hp (field8.elem b) := by
  -- Both sides are `Σ_{i<8} bᵢ β^i`: the XOR fold is a sum, and the embedding evaluates
  -- `toPoly b = Σ bᵢ x^i` at `β`.
  have hF := field_wellFormed hp
  rw [ParamSet.byteCombineBits, ParamSet.byteCombine, BinaryField.elem_foldl_xor,
    BinaryField.elem_zero, zero_add]
  rw [BinaryField.elem, toPoly_eq_sum_range (k := 8) hb, byteEmbedding, AdjoinRoot.liftAlgHom_mk]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < 8 := Finset.mem_range.1 hi
  rw [p.field.elem_mul hF, getElem!_byteBits b hi, BinaryField.elem_shiftRight_mod_two]
  simp [ParamSet.betaPowers, getElem!_pos, hi, elem_mulPow hF]

/-- The embedding is injective (a homomorphism of fields). -/
theorem byteEmbedding_injective {p : ParamSet} (hp : p ∈ allParamSets) :
    Function.Injective (byteEmbedding hp) :=
  letI := Fact.mk irreducible_field8
  letI := Fact.mk (irreducible_field hp)
  (byteEmbedding hp).toRingHom.injective

/-- Distinct bytes have distinct embeddings. -/
theorem byteCombineBits_injective {p : ParamSet} (hp : p ∈ allParamSets) {a b : ℕ}
    (ha : a < 256) (hb : b < 256) (h : p.byteCombineBits a = p.byteCombineBits b) : a = b := by
  -- Equal images under an injective embedding, and `elem` is injective below `2^8`.
  have he := congrArg p.field.elem h
  rw [elem_byteCombineBits hp ha, elem_byteCombineBits hp hb] at he
  exact field8.elem_inj field8_wellFormed ha hb (byteEmbedding_injective hp he)

/-- The embedding of an AES product is the product of the embeddings. -/
theorem elem_byteCombineBits_mul {p : ParamSet} (hp : p ∈ allParamSets) {a b : ℕ}
    (ha : a < 256) (hb : b < 256) :
    p.field.elem (p.byteCombineBits (field8.mulBits a b)) =
      p.field.elem (p.byteCombineBits a) * p.field.elem (p.byteCombineBits b) := by
  -- `mulBits` is the product in `F_{2^8}`, and the embedding is a ring homomorphism.
  obtain ⟨hlt, hmul⟩ := field8.mulBits_spec field8_wellFormed ha hb
  rw [elem_byteCombineBits hp hlt, hmul, map_mul, elem_byteCombineBits hp ha,
    elem_byteCombineBits hp hb]

/-- `sqBits` maps the bits of each byte to the bits of its AES square (checked by the kernel). -/
theorem sqBits_byteBits_all : (List.range 256).all
    (fun b => sqBits (byteBits b) == byteBits (field8.mulBits b b)) = true := by
  -- All 256 bytes, evaluated by the kernel.
  decide +kernel

/-- `sqBits` of the bits of a byte is the bits of its AES square. -/
theorem sqBits_byteBits (b : ℕ) (hb : b < 256) :
    sqBits (byteBits b) = byteBits (field8.mulBits b b) := by
  -- The instance `b` of the kernel's check.
  have := List.all_eq_true.1 sqBits_byteBits_all b (List.mem_range.2 hb)
  simpa using this

/-- `byteCombineSq` of the bits of a byte is the square of its embedding. -/
theorem elem_byteCombineSq {p : ParamSet} (hp : p ∈ allParamSets) {b : ℕ} (hb : b < 256) :
    p.field.elem (p.byteCombineSq (byteBits b)) = p.field.elem (p.byteCombineBits b) ^ 2 := by
  -- `sqBits` squares in `F_{2^8}`, and the embedding is multiplicative.
  rw [ParamSet.byteCombineSq, sqBits_byteBits b hb, ← ParamSet.byteCombineBits,
    elem_byteCombineBits_mul hp hb hb, sq]

end FAEST
