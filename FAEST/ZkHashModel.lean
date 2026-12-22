/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.VoleHashChallenge

/-!
# The ZK hash batches the constraints

The ZK hash (`FAEST.ZkHash`) hashes the QuickSilver constraints one coefficient vector at a
time: each `update` is a Horner step at `s` and at the 64-bit `t` on each of the seven
coefficients, and `finalize` returns `r₀ · h0_d + r₁ · h1_d + x1_d`. After the vectors
`v_0, …, v_{n-1}`, coefficient `d` of the result is

  `Σ_j (r₀ s^(n-1-j) + r₁ t^(n-1-j)) · v_j[d] + x1[d]`,

the constraints batched by Assay's `Assay.Vole.twoPointBatch` under the key `(r₀, r₁, s, t)`
(`elem_finalize_updateAll`). The key is read from the challenge `chall_2`, whose
`3 · (λ/8) + 8` bytes are laid out as the VOLE hash's last points (`FAEST.ParamSet.restPoints`),
so over uniform challenge bytes the batching vectors cancel a nonzero vector for at most
`(n - 1) · 2^(2λ + 64) + 2^(2λ + 64)` of the `2^(3λ + 64)` challenges, about an `n · 2^-λ`
share
(`batchesNonzero_zkBatch`).

## Main definitions

* `FAEST.ZkHash.updateAll` — hashing a list of coefficient vectors in order.
* `FAEST.raisedVector` — a degree-two constraint's coefficients at degrees five and six.
* `FAEST.ParamSet.zkKey` — the key `(r₀, r₁, s, t)` read from the challenge `chall_2`.
* `FAEST.ParamSet.zkBatch` — the batching vector the challenge `chall_2` gives.

## Main results

* `FAEST.ZkHash.raiseAndUpdate_eq` — a degree-two constraint is hashed as the vector with its
  coefficients at degrees five and six.
* `FAEST.elem_finalize_updateAll` — the ZK hash batches the coefficient vectors by `zkBatch`.
* `FAEST.zkKey_injective` — the challenge is determined by its key.
* `FAEST.batchesNonzero_zkBatch` — over uniform challenge bytes the batching vectors cancel
  few vectors.
-/

@[expose] public section

namespace FAEST

open Assay Finset

/-- Hash the coefficient vectors `vs` in order. -/
def ZkHash.updateAll (z : ZkHash) (vs : List (Array Nat)) : ZkHash :=
  vs.foldl ZkHash.update z

theorem ZkHash.updateAll_nil (z : ZkHash) : z.updateAll [] = z := rfl

theorem ZkHash.updateAll_cons (z : ZkHash) (v : Array Nat) (vs : List (Array Nat)) :
    z.updateAll (v :: vs) = (z.update v).updateAll vs := rfl

/-- `updateAll` keeps the field, the points and the weights. -/
theorem ZkHash.updateAll_keys (z : ZkHash) (vs : List (Array Nat)) :
    (z.updateAll vs).field = z.field ∧ (z.updateAll vs).s = z.s ∧ (z.updateAll vs).t = z.t ∧
      (z.updateAll vs).r0 = z.r0 ∧ (z.updateAll vs).r1 = z.r1 := by
  induction vs generalizing z with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons v vs ih => exact ih (z.update v)

/-- One update is one Horner step at `s` on each coefficient. -/
theorem ZkHash.elem_update_h0 (z : ZkHash) (hF : z.field.WellFormed) (v : Array Nat) {d : ℕ}
    (hd : d < 7) :
    z.field.elem (z.update v).h0[d]! = z.field.elem z.h0[d]! * z.field.elem z.s +
      z.field.elem v[d]! := by
  simp [ZkHash.update, hd, BinaryField.elem_xor, BinaryField.elem_mul _ hF]

/-- One update is one Horner step at `t` on each coefficient. -/
theorem ZkHash.elem_update_h1 (z : ZkHash) (hF : z.field.WellFormed) (v : Array Nat) {d : ℕ}
    (hd : d < 7) :
    z.field.elem (z.update v).h1[d]! = z.field.elem z.h1[d]! * z.field.elem z.t +
      z.field.elem v[d]! := by
  simp [ZkHash.update, hd, BinaryField.elem_xor, BinaryField.elem_mul _ hF]

/-- After the vectors `vs`, coefficient `d` of the accumulator at `s` is the polynomial of the
vectors' coefficients `d` at `s`, after the starting value. -/
theorem ZkHash.elem_updateAll_h0 (z : ZkHash) (hF : z.field.WellFormed) (vs : List (Array Nat))
    {d : ℕ} (hd : d < 7) :
    z.field.elem (z.updateAll vs).h0[d]! =
      z.field.elem z.h0[d]! * z.field.elem z.s ^ vs.length +
        ∑ j : Fin vs.length, z.field.elem vs[j][d]! * z.field.elem z.s ^ (vs.length - 1 - j) := by
  -- Induction on the list: the first vector is one Horner step, then the rest.
  induction vs generalizing z with
  | nil => simp [ZkHash.updateAll_nil]
  | cons v vs ih =>
    rw [ZkHash.updateAll_cons]
    refine (ih (z.update v) hF).trans ?_
    change z.field.elem (z.update v).h0[d]! * z.field.elem z.s ^ vs.length +
      ∑ x : Fin vs.length, z.field.elem vs[x][d]! * z.field.elem z.s ^ (vs.length - 1 - x) = _
    rw [ZkHash.elem_update_h0 z hF v hd]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
    have hs : ∀ x : Fin vs.length, z.field.elem (v :: vs)[x.succ][d]! *
        z.field.elem z.s ^ (vs.length + 1 - 1 - ((x : ℕ) + 1)) =
        z.field.elem vs[x][d]! * z.field.elem z.s ^ (vs.length - 1 - x) := fun x => by
      rw [show vs.length + 1 - 1 - ((x : ℕ) + 1) = vs.length - 1 - x by omega]; rfl
    rw [Finset.sum_congr rfl fun x _ => hs x]
    change _ = _ + (z.field.elem v[d]! * _ + _)
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- After the vectors `vs`, coefficient `d` of the accumulator at `t` is the polynomial of the
vectors' coefficients `d` at `t`, after the starting value. -/
theorem ZkHash.elem_updateAll_h1 (z : ZkHash) (hF : z.field.WellFormed) (vs : List (Array Nat))
    {d : ℕ} (hd : d < 7) :
    z.field.elem (z.updateAll vs).h1[d]! =
      z.field.elem z.h1[d]! * z.field.elem z.t ^ vs.length +
        ∑ j : Fin vs.length, z.field.elem vs[j][d]! * z.field.elem z.t ^ (vs.length - 1 - j) := by
  -- As for `h0`, at `t`.
  induction vs generalizing z with
  | nil => simp [ZkHash.updateAll_nil]
  | cons v vs ih =>
    rw [ZkHash.updateAll_cons]
    refine (ih (z.update v) hF).trans ?_
    change z.field.elem (z.update v).h1[d]! * z.field.elem z.t ^ vs.length +
      ∑ x : Fin vs.length, z.field.elem vs[x][d]! * z.field.elem z.t ^ (vs.length - 1 - x) = _
    rw [ZkHash.elem_update_h1 z hF v hd]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
    have hs : ∀ x : Fin vs.length, z.field.elem (v :: vs)[x.succ][d]! *
        z.field.elem z.t ^ (vs.length + 1 - 1 - ((x : ℕ) + 1)) =
        z.field.elem vs[x][d]! * z.field.elem z.t ^ (vs.length - 1 - x) := fun x => by
      rw [show vs.length + 1 - 1 - ((x : ℕ) + 1) = vs.length - 1 - x by omega]; rfl
    rw [Finset.sum_congr rfl fun x _ => hs x]
    change _ = _ + (z.field.elem v[d]! * _ + _)
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- Finalizing: coefficient `d` is `r₀ · h0_d + r₁ · h1_d + x1_d`. -/
theorem ZkHash.elem_finalize (z : ZkHash) (hF : z.field.WellFormed) (x1 : Array Nat) {d : ℕ}
    (hd : d < 7) :
    z.field.elem (z.finalize x1)[d]! = z.field.elem z.r0 * z.field.elem z.h0[d]! +
      z.field.elem z.r1 * z.field.elem z.h1[d]! + z.field.elem x1[d]! := by
  simp [ZkHash.finalize, hd, BinaryField.elem_xor, BinaryField.elem_mul _ hF]

/-- The coefficient vector of a degree-two constraint raised to degree seven: `v1`, `v2` at
degrees five and six. -/
def raisedVector (v1 v2 : Nat) : Array Nat := #[0, 0, 0, 0, 0, v1, v2]

/-- **A degree-two constraint is hashed as its raised vector**, on a state with seven
coefficients per accumulator. -/
theorem ZkHash.raiseAndUpdate_eq (z : ZkHash) (h0 : z.h0.size = 7) (h1 : z.h1.size = 7)
    (v1 v2 : Nat) : z.raiseAndUpdate v1 v2 = z.update (raisedVector v1 v2) := by
  -- Entry by entry: both multiply by the point and add the raised vector's entry.
  have key : ∀ (h : Array Nat) (pt : Nat), h.size = 7 →
      ((h.map fun a => z.field.mul a pt).modify 5 (· ^^^ v1)).modify 6 (· ^^^ v2) =
        (Array.range 7).map fun d => z.field.mul h[d]! pt ^^^ (raisedVector v1 v2)[d]! := by
    intro h pt hh
    refine Array.ext (by simp [hh]) fun i hi _ => ?_
    simp only [Array.size_modify, Array.size_map, hh] at hi
    simp only [Array.getElem_modify, Array.getElem_map, Array.getElem_range]
    rw [getElem!_pos h i (by omega)]
    interval_cases i <;> simp [raisedVector]
  simp only [ZkHash.raiseAndUpdate, ZkHash.update, key _ _ h0, key _ _ h1]

/-- The last eight bytes of the challenge `chall_2`, which give the 64-bit point `t`. -/
def ParamSet.zkPointBytes (p : ParamSet) (r : p.ChallengeRest) : {b : ByteArray // b.size = 8} :=
  ⟨r.1.extract (3 * (p.lambda / 8)) (3 * (p.lambda / 8) + 8), by
    have := r.2; simp only [ByteArray.size_extract]; omega⟩

/-- The 64-bit point `t` in the field. -/
noncomputable def ParamSet.zkPoint (p : ParamSet) (b : {b : ByteArray // b.size = 8}) :
    AdjoinRoot p.field.modulus :=
  p.field.elem (ofLE b.1)

/-- The key `(r₀, r₁, s, t)` of the ZK hash that the challenge `chall_2` gives: three field
elements and the last eight bytes, laid out as the VOLE hash's last points. -/
noncomputable def ParamSet.zkKey (p : ParamSet) (r : p.ChallengeRest) :
    AdjoinRoot p.field.modulus × AdjoinRoot p.field.modulus × AdjoinRoot p.field.modulus ×
      {b : ByteArray // b.size = 8} :=
  (p.restPoints r 0, p.restPoints r 1, p.restPoints r 2, p.zkPointBytes r)

/-- The batching vector of `n` constraints that the challenge `chall_2` gives. -/
noncomputable def ParamSet.zkBatch (p : ParamSet) [Fact (Irreducible p.field.modulus)] (n : ℕ)
    (r : p.ChallengeRest) :
    Fin n → AdjoinRoot p.field.modulus :=
  Vole.twoPointBatch p.zkPoint (p.zkKey r)

/-- **The ZK hash batches the constraints**: under the challenge `chall_2`, after the
coefficient vectors `vs`, coefficient `d` of the hash is `Σ_j γ_j · v_j[d] + x1[d]` for the
batching vector `γ = zkBatch`. -/
theorem elem_finalize_updateAll {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (r : p.ChallengeRest)
    (vs : List (Array Nat)) (x1 : Array Nat) {d : ℕ} (hd : d < 7) :
    p.field.elem (((p.zkHashInit r.1).updateAll vs).finalize x1)[d]! =
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][d]! +
        p.field.elem x1[d]! := by
  -- Finalizing gives `r₀ · h0_d + r₁ · h1_d + x1_d`; the accumulators start at zero and are
  -- the polynomials of the coefficients at `s` and `t`.
  have hF := field_wellFormed hp
  obtain ⟨hfield, hs, ht, hr0, hr1⟩ := ZkHash.updateAll_keys (p.zkHashInit r.1) vs
  have hF' : ((p.zkHashInit r.1).updateAll vs).field.WellFormed := by rw [hfield]; exact hF
  have e := ZkHash.elem_finalize _ hF' x1 hd
  rw [hfield, hr0, hr1] at e
  refine e.trans ?_
  rw [ZkHash.elem_updateAll_h0 _ hF vs hd, ZkHash.elem_updateAll_h1 _ hF vs hd]
  simp only [ParamSet.zkHashInit]
  have hzero : p.field.elem (Array.replicate 7 0)[d]! = 0 := by
    rw [getElem!_pos _ d (by simp [hd]), Array.getElem_replicate, BinaryField.elem_zero]
  have hpts : ∀ (i : ℕ) (hi : i < 3),
      p.field.elem (p.elemAt r.1 i) = p.restPoints r ⟨i, by omega⟩ := by
    intro i hi
    simp only [ParamSet.elemAt, ParamSet.restPoints, bitsOf, hi, ↓reduceIte]
  have ht' : p.field.elem (bitsOf (r.1.extract (3 * (p.lambda / 8)) (3 * (p.lambda / 8) + 8))) =
      p.zkPoint (p.zkPointBytes r) := rfl
  rw [(hpts 0 (by omega) : _ = p.restPoints r 0), (hpts 1 (by omega) : _ = p.restPoints r 1),
    (hpts 2 (by omega) : _ = p.restPoints r 2), ht', hzero]
  simp only [ParamSet.zkBatch, Vole.twoPointBatch, ParamSet.zkKey, add_mul, Finset.sum_add_distrib]
  congr 1
  congr 1
  · erw [zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change p.restPoints r 0 * (p.field.elem vs[j][d]! * p.restPoints r 2 ^ (vs.length - 1 - j)) =
      p.restPoints r 0 * p.restPoints r 2 ^ (vs.length - 1 - j) * p.field.elem vs[j][d]!
    ring
  · erw [zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change p.restPoints r 1 * (p.field.elem vs[j][d]! *
        p.zkPoint (p.zkPointBytes r) ^ (vs.length - 1 - j)) =
      p.restPoints r 1 * p.zkPoint (p.zkPointBytes r) ^ (vs.length - 1 - j) * p.field.elem vs[j][d]!
    ring

/-- The last point of the VOLE hash's challenge is the ZK hash's point `t`. -/
theorem restPoints_three (p : ParamSet) (r : p.ChallengeRest) :
    p.restPoints r 3 = p.zkPoint (p.zkPointBytes r) := by
  simp [ParamSet.restPoints, ParamSet.zkPoint, ParamSet.zkPointBytes]

/-- The challenge `chall_2` is determined by its ZK-hash key. -/
theorem zkKey_injective {p : ParamSet} (hp : p ∈ allParamSets) : Function.Injective p.zkKey := by
  -- The key holds the first three points and the bytes of the fourth.
  intro r r' h
  simp only [ParamSet.zkKey, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply restPoints_injective hp
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · change p.restPoints r 3 = p.restPoints r' 3
    rw [restPoints_three, restPoints_three, h3]

/-- **The ZK hash's batching cancels few constraint vectors**: a nonzero vector of `n`
coefficients is cancelled by at most `(n - 1) · 2^(2λ+64) + 2^(2λ+64)` of the `2^(3λ+64)`
challenges `chall_2`. -/
theorem batchesNonzero_zkBatch {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (n : ℕ) :
    Vole.BatchesNonzero (p.zkBatch n)
      ((n - 1) * 2 ^ (2 * p.lambda) * 2 ^ 64 + 2 ^ (2 * p.lambda) * 2 ^ 64) := by
  -- The key map is injective into `F³ × T`, where `Vole.batchesNonzero_twoPointBatch` counts.
  classical
  let : Fintype (AdjoinRoot p.field.modulus) := Fintype.ofEquiv _ (p.elemEquiv hp)
  intro v hv
  have h := Vole.batchesNonzero_twoPointBatch (c := n) p.zkPoint v hv
  have hF : Fintype.card (AdjoinRoot p.field.modulus) = 2 ^ p.lambda := by
    rw [Fintype.card_congr (p.elemEquiv hp).symm, card_byteString, eight_mul_lambda_div hp]
  rw [hF, card_byteString, ← pow_mul, mul_comm p.lambda 2] at h
  refine le_trans (Finset.card_le_card_of_injOn p.zkKey ?_ (zkKey_injective hp).injOn) h
  intro r hr
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
  exact hr

end FAEST
