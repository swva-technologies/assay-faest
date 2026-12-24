/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtPlaces
public import FAEST.CrtModuli
public import FAEST.CrtTowers.Eight25
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The small multiplication algorithms, by kernel computation

The table derivation multiplies at each CRT place with the algorithms of
`buildAlgs placeBound` (full and short products of at most ten coefficients) and, for
irreducible places of degree 6 and 8, with the `F₄` towers. Each is a bilinear algorithm, so it
is correct once it is correct on every pair of basis inputs; the kernel evaluates those pairs
(`decide +kernel`, no `native_decide`). The core definitions it unfolds (ranges, arrays) are
imported with `import all` so that their bodies are visible to the kernel. The algorithms are
built from a literal of the cost tables, proved equal to `costTables 10` one step at a time
(`costTablesWith_ten`). This module imports the last tower module so that Lake builds it after
the tower checks, one kernel-heavy module at a time.

## Main results

* `FAEST.Crt.eval_full_buildAlgs`, `FAEST.Crt.eval_short_buildAlgs` — the full product of size
  `n ≤ 10` computes the product in `F₂[x]`, the short product the product modulo `x^n`.
-/

@[expose] public section

namespace FAEST.Crt

open Assay

/-! ## The cost tables, step by step

The kernel cannot afford `costTables 10` in one evaluation: each step reads the earlier steps'
costs, which the kernel recomputes. So each step is checked from a literal of the earlier
ones (`costPrefix`).
-/

/-- The cost tables up to size 10, as a literal. -/
def costTablesTen : CostTables where
  full := #[
    (0, .base),
    (1, .base),
    (3, (.crt [⟨.inf, 0, 1⟩, ⟨.lin, 2, 1⟩, ⟨.lin, 3, 1⟩])),
    (6, (.crt [⟨.inf, 0, 1⟩, ⟨.lin, 2, 1⟩, ⟨.lin, 3, 1⟩, ⟨.irr, 7, 1⟩])),
    (9, (.split 2 2)),
    (13, .mont5),
    (18, (.split 2 3)),
    (22, (.crt [⟨.inf, 0, 1⟩, ⟨.lin, 2, 1⟩, ⟨.lin, 3, 3⟩, ⟨.irr, 7, 1⟩, ⟨.irr, 11, 1⟩,
      ⟨.irr, 13, 1⟩])),
    (26, (.crt [⟨.inf, 0, 1⟩, ⟨.lin, 2, 3⟩, ⟨.lin, 3, 3⟩, ⟨.irr, 7, 1⟩, ⟨.irr, 11, 1⟩,
      ⟨.irr, 13, 1⟩])),
    (30, (.crt [⟨.inf, 0, 3⟩, ⟨.lin, 2, 3⟩, ⟨.lin, 3, 3⟩, ⟨.irr, 7, 1⟩, ⟨.irr, 11, 1⟩,
      ⟨.irr, 13, 1⟩])),
    (35, (.crt [⟨.inf, 0, 1⟩, ⟨.lin, 2, 3⟩, ⟨.lin, 3, 3⟩, ⟨.irr, 7, 1⟩, ⟨.irr, 11, 1⟩,
      ⟨.irr, 13, 1⟩, ⟨.irr, 19, 1⟩]))]
  short := #[
    (0, .base),
    (1, .base),
    (3, .full),
    (5, (.shortSplit 2)),
    (8, (.shortSplit 3)),
    (11, (.shortSplit 4)),
    (15, (.shortSplit 4)),
    (19, (.shortSplit 4)),
    (23, (.shortSplit 5)),
    (28, (.shortSplit 6)),
    (32, (.shortSplit 7))]

/-- The first `k + 1` entries of `costTablesTen`. -/
def costPrefix (k : ℕ) : CostTables :=
  ⟨costTablesTen.full.extract 0 (k + 1), costTablesTen.short.extract 0 (k + 1)⟩

/-- The tables start from `costPrefix 0`. -/
theorem costPrefix_zero : costPrefix 0 = ⟨#[(0, .base)], #[(0, .base)]⟩ := by decide +kernel

/-- `costPrefix 10` is all of `costTablesTen`. -/
theorem costPrefix_ten : costPrefix 10 = costTablesTen := by decide +kernel

set_option maxRecDepth 100000 in
/-- Step 1 of the cost tables (kernel computation). -/
theorem costStep_1 : costStep irreduciblesOfDegreeK (costPrefix 0) 1 = costPrefix 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 2 of the cost tables (kernel computation). -/
theorem costStep_2 : costStep irreduciblesOfDegreeK (costPrefix 1) 2 = costPrefix 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 3 of the cost tables (kernel computation). -/
theorem costStep_3 : costStep irreduciblesOfDegreeK (costPrefix 2) 3 = costPrefix 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 4 of the cost tables (kernel computation). -/
theorem costStep_4 : costStep irreduciblesOfDegreeK (costPrefix 3) 4 = costPrefix 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 5 of the cost tables (kernel computation). -/
theorem costStep_5 : costStep irreduciblesOfDegreeK (costPrefix 4) 5 = costPrefix 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 6 of the cost tables (kernel computation). -/
theorem costStep_6 : costStep irreduciblesOfDegreeK (costPrefix 5) 6 = costPrefix 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 7 of the cost tables (kernel computation). -/
theorem costStep_7 : costStep irreduciblesOfDegreeK (costPrefix 6) 7 = costPrefix 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 8 of the cost tables (kernel computation). -/
theorem costStep_8 : costStep irreduciblesOfDegreeK (costPrefix 7) 8 = costPrefix 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 9 of the cost tables (kernel computation). -/
theorem costStep_9 : costStep irreduciblesOfDegreeK (costPrefix 8) 9 = costPrefix 9 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Step 10 of the cost tables (kernel computation). -/
theorem costStep_10 : costStep irreduciblesOfDegreeK (costPrefix 9) 10 = costPrefix 10 := by
  decide +kernel

/-- The cost tables up to size 10 with the CRT places drawn by the mirror test, step by step. -/
theorem costTablesWith_ten : costTablesWith irreduciblesOfDegreeK 10 = costTablesTen := by
  rw [costTablesWith, show List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from rfl,
    ← costPrefix_zero]
  simp only [List.foldl_cons, List.foldl_nil, costStep_1, costStep_2, costStep_3, costStep_4,
    costStep_5, costStep_6, costStep_7, costStep_8, costStep_9, costStep_10, costPrefix_ten]

/-- The check that the full and short products of `buildAlgs 10` have `2n - 1` and `n` outputs,
each a mask over their gates, and are correct on basis pairs. It builds the algorithms from the
literal cost tables (`buildAlgs_eq_literal`). Irreducible, so that only the kernel unfolds
it. -/
@[irreducible] def smallAlgsCheck : Bool :=
  let algs := buildAlgsOf costTablesTen 10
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

/-- `buildAlgs placeBound`, built from the literal cost tables. -/
theorem buildAlgs_eq_literal : buildAlgs placeBound = buildAlgsOf costTablesTen 10 := by
  rw [← costTablesWith_ten, irreduciblesOfDegreeK_eq]; rfl

/-- The basis pairs of size `n`, read from `smallAlgsCheck_eq`. -/
theorem buildAlgs_basis_of {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ placeBound) {i j : ℕ} (hi : i < n)
    (hj : j < n) :
    (buildAlgs placeBound).full[n]!.eval (2 ^ i) (2 ^ j) = pmul (2 ^ i) (2 ^ j) ∧
      (buildAlgs placeBound).short[n]!.eval (2 ^ i) (2 ^ j) = pmul (2 ^ i) (2 ^ j) % 2 ^ n := by
  have h := smallAlgsCheck_eq
  unfold smallAlgsCheck at h
  rw [buildAlgs_eq_literal]
  unfold placeBound at hn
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
  rw [buildAlgs_eq_literal]
  unfold placeBound at hn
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
