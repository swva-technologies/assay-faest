/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtPlaces
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The small multiplication algorithms, by kernel computation

The table derivation multiplies at each CRT place with the algorithms of
`buildAlgs placeBound` (full and short products of at most ten coefficients) and, for
irreducible places of degree 6 and 8, with the `F₄` towers. Each is a bilinear algorithm, so it
is correct once it is correct on every pair of basis inputs; the kernel evaluates those pairs
(`decide +kernel`, no `native_decide`). The core definitions it unfolds (ranges, arrays) are
imported with `import all` so that their bodies are visible to the kernel.

## Main results

* `FAEST.Crt.eval_full_buildAlgs`, `FAEST.Crt.eval_short_buildAlgs` — the full product of size
  `n ≤ 10` computes the product in `F₂[x]`, the short product the product modulo `x^n`.
-/

@[expose] public section

namespace FAEST.Crt

open Assay

/-- The check that the full and short products of `buildAlgs 10` have `2n - 1` and `n` outputs,
each a mask over their gates, and are correct on basis pairs. Irreducible, so that only the
kernel unfolds it. -/
@[irreducible] def smallAlgsCheck : Bool :=
  let algs := buildAlgs 10
  (List.range' 1 10).all fun n =>
    algs.full[n]!.outputs.size == 2 * n - 1 && algs.short[n]!.outputs.size == n &&
    algs.full[n]!.outputs.all (· < 2 ^ algs.full[n]!.gates.size) &&
    algs.short[n]!.outputs.all (· < 2 ^ algs.short[n]!.gates.size) &&
    (List.range n).all fun i => (List.range n).all fun j =>
      algs.full[n]!.eval (2 ^ i) (2 ^ j) == pmul (2 ^ i) (2 ^ j) &&
      algs.short[n]!.eval (2 ^ i) (2 ^ j) == pmul (2 ^ i) (2 ^ j) % 2 ^ n

set_option maxRecDepth 100000 in
/-- The full and short products of `buildAlgs placeBound` are correct on basis pairs (kernel
computation). -/
theorem smallAlgsCheck_eq : smallAlgsCheck = true := by
  decide +kernel

/-- The basis pairs of size `n`, read from `smallAlgsCheck_eq`. -/
theorem buildAlgs_basis_of {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ placeBound) {i j : ℕ} (hi : i < n)
    (hj : j < n) :
    (buildAlgs placeBound).full[n]!.eval (2 ^ i) (2 ^ j) = pmul (2 ^ i) (2 ^ j) ∧
      (buildAlgs placeBound).short[n]!.eval (2 ^ i) (2 ^ j) = pmul (2 ^ i) (2 ^ j) % 2 ^ n := by
  have h := smallAlgsCheck_eq
  unfold smallAlgsCheck at h
  unfold placeBound at hn ⊢
  simp only [List.all_eq_true, List.mem_range'_1, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at h
  exact (h n ⟨hn1, by omega⟩).2 i hi j hj

/-- The shapes of the algorithms of size `n`, read from `smallAlgsCheck_eq`: `2n - 1` outputs
of the full product and `n` of the short one, each a mask over the gates. -/
theorem buildAlgs_shape_of {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ placeBound) :
    (buildAlgs placeBound).full[n]!.outputs.size = 2 * n - 1 ∧
      (buildAlgs placeBound).short[n]!.outputs.size = n ∧
      (∀ o ∈ (buildAlgs placeBound).full[n]!.outputs,
        o < 2 ^ (buildAlgs placeBound).full[n]!.gates.size) ∧
      ∀ o ∈ (buildAlgs placeBound).short[n]!.outputs,
        o < 2 ^ (buildAlgs placeBound).short[n]!.gates.size := by
  have h := smallAlgsCheck_eq
  unfold smallAlgsCheck at h
  unfold placeBound at hn ⊢
  simp only [List.all_eq_true, List.mem_range'_1, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h n ⟨hn1, by omega⟩
  exact ⟨h1, h2, h3, h4⟩

/-- **The full products are correct**: for `1 ≤ n ≤ 10`, the full product of size `n`
computes the product in `F₂[x]` of inputs below `2^n`. -/
theorem eval_full_buildAlgs {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ placeBound) {a b : ℕ}
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) : (buildAlgs placeBound).full[n]!.eval a b = pmul a b :=
  Alg.eval_eq_of_basis _ pmul pmul_xor_left pmul_xor_right
    (fun _ hi _ hj => (buildAlgs_basis_of hn1 hn hi hj).1) ha hb

/-- **The short products are correct**: for `1 ≤ n ≤ 10`, the short product of size `n`
computes the product in `F₂[x]` modulo `x^n` of inputs below `2^n`. -/
theorem eval_short_buildAlgs {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ placeBound) {a b : ℕ}
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (buildAlgs placeBound).short[n]!.eval a b = pmul a b % 2 ^ n :=
  Alg.eval_eq_of_basis _ (fun a b => pmul a b % 2 ^ n)
    (fun a a' b => by rw [pmul_xor_left, Nat.xor_mod_two_pow])
    (fun a b b' => by rw [pmul_xor_right, Nat.xor_mod_two_pow])
    (fun _ hi _ hj => (buildAlgs_basis_of hn1 hn hi hj).2) ha hb

end FAEST.Crt
