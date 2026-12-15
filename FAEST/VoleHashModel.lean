/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.UniversalHash
public import FAEST.FieldAlgebra
public import Assay.Vole.PolynomialHash

/-!
# The VOLE hash is a polynomial-evaluation hash

`ParamSet.voleHash` computes, element by element in `F_{2^λ}`, Assay's polynomial-evaluation
hash `Assay.Vole.polyHash` of its input: Horner's rule at `s_0, …, s_4` gives the polynomial of
the first `ℓ'` inputs at those points, and row `r` is `sd_r · P(s_0) + P(s_{r+1}) + x_{ℓ'+r}`.

## Main results

* `FAEST.hornerFold_spec` — the Horner loop computes `Σ_{i ≤ k} x_i s^(k-i)` in each lane.
* `FAEST.elem_voleHash` — each output element is the row of `polyHash` under the key read from
  the challenge.
-/

@[expose] public section

namespace FAEST

open Finset Assay

/-- One Horner step in all five lanes: `y_j ↦ y_j · s_j + x_i`. -/
def hornerStep (F : BinaryField) (s xs : Array Nat) (y : Array Nat) (i : Nat) : Array Nat :=
  (Array.range 5).map fun j => F.mul y[j]! s[j]! ^^^ xs[i]!

/-- The Horner loop over the inputs `1, …, k`, from `x_0` in every lane. -/
def hornerFold (F : BinaryField) (s xs : Array Nat) (k : Nat) : Array Nat :=
  (List.range' 1 k).foldl (hornerStep F s xs) (Array.replicate 5 xs[0]!)

theorem size_hornerFold (F : BinaryField) (s xs : Array Nat) (k : Nat) :
    (hornerFold F s xs k).size = 5 := by
  -- Every step maps over `range 5`.
  induction k with
  | zero => simp [hornerFold]
  | succ k _ =>
    rw [hornerFold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hornerStep]

theorem hornerFold_spec (F : BinaryField) (hF : F.WellFormed) (s xs : Array Nat) (k : Nat)
    {j : Nat} (hj : j < 5) :
    F.elem (hornerFold F s xs k)[j]! =
      ∑ i ∈ range (k + 1), F.elem xs[i]! * F.elem s[j]! ^ (k - i) := by
  -- Induction on `k`: one more step multiplies by `s_j` and adds `x_{k+1}`.
  induction k with
  | zero =>
    simp [hornerFold, hj]
  | succ k ih =>
    rw [hornerFold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← hornerFold]
    have hsz : j < ((Array.range 5).map fun j => F.mul (hornerFold F s xs k)[j]! s[j]! ^^^
        xs[1 + 1 * k]!).size := by simpa using hj
    rw [hornerStep, getElem!_pos _ j hsz, Array.getElem_map, Array.getElem_range,
      Assay.BinaryField.elem_xor, Assay.BinaryField.elem_mul _ hF, ih, Finset.sum_range_succ _ (k + 1),
      Finset.sum_mul]
    rw [show 1 + 1 * k = k + 1 by omega, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [mul_assoc, ← pow_succ, show k + 1 - i = k - i + 1 by omega]

/-- The points of the VOLE hash read from the challenge `sd`: `s_0, …, s_3` and the 64-bit
`s_4`. -/
def ParamSet.voleHashPoints (p : ParamSet) (sd : ByteArray) : Array Nat :=
  (Array.range 4).map (fun i => p.elemAt sd (4 + i)) |>.push
    (bitsOf (sd.extract (8 * (p.lambda / 8)) (8 * (p.lambda / 8) + 8)))

/-- The VOLE hash through `hornerFold`. -/
theorem voleHash_eq (p : ParamSet) (sd : ByteArray) (xs : Array Nat) :
    p.voleHash sd xs = (Array.range 4).map fun i =>
      p.field.mul (p.elemAt sd i) (hornerFold p.field (p.voleHashPoints sd) xs (xs.size - 4 - 1))[0]!
        ^^^ (hornerFold p.field (p.voleHashPoints sd) xs (xs.size - 4 - 1))[i + 1]!
        ^^^ xs[xs.size - 4 + i]! :=
  rfl

/-- The key of `Assay.Vole.polyHash` that the challenge `sd` gives, in the field `F_{2^λ}`:
the weights `sd_0, …, sd_3`, the point `s_0` and the points `s_1, …, s_4` of the rows. -/
noncomputable def ParamSet.voleHashKey (p : ParamSet) (sd : ByteArray) :
    (Fin 4 → AdjoinRoot p.field.modulus) × AdjoinRoot p.field.modulus ×
      (Fin 4 → AdjoinRoot p.field.modulus) :=
  (fun r => p.field.elem (p.elemAt sd r), p.field.elem (p.voleHashPoints sd)[0]!,
    fun r => p.field.elem (p.voleHashPoints sd)[(r : ℕ) + 1]!)

/-- **The VOLE hash is Assay's polynomial-evaluation hash**: for `ℓ' + 4` inputs (`ℓ' ≥ 1`),
output `r` is row `r` of `polyHash` under `voleHashKey`, on the inputs read in `F_{2^λ}`. -/
theorem elem_voleHash {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (sd : ByteArray) {xs : Array Nat} {N : ℕ}
    (hN : 1 ≤ N) (hxs : xs.size = N + 4) (r : Fin 4) :
    p.field.elem (p.voleHash sd xs)[(r : ℕ)]! =
      Vole.hashF (Vole.polyHash (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
        (p.voleHashKey sd)) (fun i : Fin (N + 4) => p.field.elem xs[(i : ℕ)]!) r := by
  -- Unfold the output, then read each Horner lane with `hornerFold_spec`.
  have hF := field_wellFormed hp
  have hsz : (r : ℕ) < ((Array.range 4).map fun i =>
      p.field.mul (p.elemAt sd i) (hornerFold p.field (p.voleHashPoints sd) xs
        (xs.size - 4 - 1))[0]! ^^^ (hornerFold p.field (p.voleHashPoints sd) xs
        (xs.size - 4 - 1))[i + 1]! ^^^ xs[xs.size - 4 + i]!).size := by simp
  have hlane : ∀ j < 5, p.field.elem (hornerFold p.field (p.voleHashPoints sd) xs
      (xs.size - 4 - 1))[j]! = Vole.hornerValue (m := 4)
        (fun i : Fin (N + 4) => p.field.elem xs[(i : ℕ)]!)
        (p.field.elem (p.voleHashPoints sd)[j]!) := fun j hj => by
    rw [hornerFold_spec _ hF _ _ _ hj, Vole.hornerValue, hxs,
      show N + 4 - 4 - 1 + 1 = N by omega, show N + 4 - 4 - 1 = N - 1 by omega]
    exact (Fin.sum_univ_eq_sum_range (fun i => p.field.elem xs[i]! *
      p.field.elem (p.voleHashPoints sd)[j]! ^ (N - 1 - i)) N).symm
  rw [getElem!_pos (p.voleHash sd xs) (r : ℕ) (by rw [voleHash_eq]; exact hsz)]
  simp only [voleHash_eq, Array.getElem_map, Array.getElem_range]
  rw [BinaryField.elem_xor, BinaryField.elem_xor, BinaryField.elem_mul _ hF, hlane 0 (by omega),
    hlane (r + 1) (by omega), Vole.hashF_polyHash, hxs, show N + 4 - 4 = N by omega]
  rfl

end FAEST
