/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtEuclid

/-!
# The tree moduli

The tree moduli of every table set are pairwise distinct, and their degrees sum to the residue
width `λ - w_grind`. Each fact is a computation; the kernel runs it on structural mirrors of the
table code's loops (`pmulK`, `pmodK`, `isIrreducibleK`, …), proved equal to the loops, and on
the first `192` candidates of each degree, which hold enough irreducibles.

## Main results

* `FAEST.Crt.isIrreducibleK_eq` — the mirror of Rabin's test is the table code's.
* `FAEST.Crt.treeModuli_eq_treeModuliK` — the tree moduli from the first candidates.
-/

@[expose] public section

namespace FAEST

open Polynomial Assay

namespace Crt

/-! ## Structural mirrors -/

/-- `pmul` as a fold. -/
def pmulK (a b : ℕ) : ℕ :=
  (List.range' 0 (b.log2 + 1)).foldl (fun r i => if b >>> i % 2 = 1 then r ^^^ a <<< i else r) 0

/-- `pmod` as an iterate. -/
def pmodK (a m : ℕ) : ℕ := (pmodStep m)^[a.log2 + 1] a

/-- `pgcd`'s step, on `pmodK`. -/
def pgcdStepK (s : ℕ × ℕ) : ℕ × ℕ := if s.2 != 0 then (s.2, pmodK s.1 s.2) else (s.1, s.2)

/-- `pgcd` as an iterate. -/
def pgcdK (a b : ℕ) : ℕ := (pgcdStepK^[a.log2 + b.log2 + 3] (a, b)).1

/-- `xPow2k` as an iterate. -/
def xPow2kK (f k : ℕ) : ℕ := (fun b => pmodK (pmulK b b) f)^[k] (pmodK 2 f)

/-- `isIrreducible` on the mirrors. -/
def isIrreducibleK (f : ℕ) : Bool :=
  let n := pdeg f
  if f < 2 then false
  else if n = 1 then true
  else if f % 2 = 0 then false
  else if xPow2kK f n != pmodK 2 f then false
  else (primeFactors n).all fun q => pgcdK f (pmodK (xPow2kK f (n / q) ^^^ 2) f) == 1

/-- `pmulK` is `pmul`. -/
theorem pmulK_eq : pmulK = pmul := by funext a b; rw [pmulK, pmul_eq_foldl]

/-- `pmodK` is `pmod`. -/
theorem pmodK_eq : pmodK = pmod := by funext a m; rw [pmodK, pmod_eq_iterate]

/-- `pgcdK` is `pgcd`. -/
theorem pgcdK_eq : pgcdK = pgcd := by
  funext a b
  rw [pgcdK, pgcd_eq_iterate]
  have : pgcdStepK = pgcdStep := by funext s; rw [pgcdStepK, pgcdStep, pmodK_eq]
  rw [this]

/-- `xPow2kK` is `xPow2k`. -/
theorem xPow2kK_eq : xPow2kK = xPow2k := by
  funext f k; rw [xPow2kK, xPow2k_eq_iterate, pmodK_eq, pmulK_eq]; rfl

/-- `isIrreducibleK` is `isIrreducible`. -/
theorem isIrreducibleK_eq : isIrreducibleK = isIrreducible := by
  funext f; rw [isIrreducibleK, isIrreducible, xPow2kK_eq, pmodK_eq, pgcdK_eq]

/-- `irreduciblesOfDegree` on the mirror test `isIrreducibleK`. -/
def irreduciblesOfDegreeK (d : ℕ) : Array ℕ :=
  ((List.range (2 ^ d)).map (· + 2 ^ d)).toArray.filter isIrreducibleK

/-- `irreduciblesOfDegreeK` is `irreduciblesOfDegree`. -/
theorem irreduciblesOfDegreeK_eq : irreduciblesOfDegreeK = irreduciblesOfDegree := by
  funext d; rw [irreduciblesOfDegreeK, irreduciblesOfDegree, isIrreducibleK_eq]

/-! ## The tree moduli from the first candidates -/

/-- The first candidates of degree `d`: `2^d + i` for `i < min (2^d) 192`. -/
def candK (d : ℕ) : List ℕ := (List.range (min (2 ^ d) 192)).map (· + 2 ^ d)

/-- The first `c` irreducibles of degree `d` among the first candidates. -/
def blockK (d c : ℕ) : List ℕ := ((candK d).filter isIrreducibleK).take c

/-- The tree moduli of a tree specification, from the first candidates. -/
def treeModuliK (spec : List (ℕ × ℕ)) : List ℕ :=
  spec.foldl (fun acc dc => acc ++ blockK dc.1 dc.2) []

/-- When the first candidates hold `c` irreducibles, they are the first `c` of degree `d`. -/
theorem extract_irreduciblesOfDegree {d c : ℕ}
    (hc : c ≤ ((candK d).filter isIrreducibleK).length) :
    (irreduciblesOfDegree d).extract 0 c = (blockK d c).toArray := by
  -- The candidates are a prefix of all of degree `d`, so their irreducibles are a prefix too.
  have hsplit : List.range (2 ^ d) = List.range (min (2 ^ d) 192) ++
      (List.range (2 ^ d - min (2 ^ d) 192)).map (min (2 ^ d) 192 + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [isIrreducibleK_eq] at hc
  unfold irreduciblesOfDegree blockK
  rw [isIrreducibleK_eq, hsplit, List.map_append, List.filter_toArray', List.filter_append]
  rw [show (List.range (min (2 ^ d) 192)).map (· + 2 ^ d) = candK d from rfl]
  · rw [List.extract_toArray, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
      List.take_append_of_le_length hc]
  · simp

/-- The tree moduli are `treeModuliK`, when the first candidates of each degree hold enough
irreducibles. -/
theorem treeModuli_eq_treeModuliK {spec : List (ℕ × ℕ)}
    (h : ∀ dc ∈ spec, dc.2 ≤ ((candK dc.1).filter isIrreducibleK).length) :
    treeModuli spec = (treeModuliK spec).toArray := by
  unfold treeModuli treeModuliK
  suffices hs : ∀ acc : List ℕ, spec.foldl (fun acc (d, c) =>
      acc ++ (irreduciblesOfDegree d).extract 0 c) acc.toArray =
      (spec.foldl (fun acc dc => acc ++ blockK dc.1 dc.2) acc).toArray from hs []
  induction spec with
  | nil => intro acc; rfl
  | cons dc spec ih =>
    intro acc
    obtain ⟨d, c⟩ := dc
    rw [List.foldl_cons, List.foldl_cons]
    simp only
    rw [extract_irreduciblesOfDegree (h (d, c) List.mem_cons_self), List.append_toArray]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (acc ++ blockK d c)

/-- The tree moduli of every table set, from the first candidates: there are enough
irreducibles among them, the moduli are pairwise distinct, and their degrees sum to
`λ - w_grind`. A kernel computation. -/
theorem treeModuliK_facts : ∀ s ∈ tableSpecs,
    (∀ dc ∈ treeSpec s.lam s.tau s.wgrind,
      dc.2 ≤ ((candK dc.1).filter isIrreducibleK).length) ∧
    (treeModuliK (treeSpec s.lam s.tau s.wgrind)).Nodup ∧
    ((treeModuliK (treeSpec s.lam s.tau s.wgrind)).map pdeg).sum = s.lam - s.wgrind := by
  decide +kernel

end Crt

end FAEST
