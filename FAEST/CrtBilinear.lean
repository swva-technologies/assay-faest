/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtGauss

/-!
# What a bilinear algorithm computes

`Crt.Alg.eval` evaluates a bilinear algorithm: each gate multiplies the parities of its two
linear forms on the inputs, and each output is the parity of the gates its row selects. Here:
the output bits, bilinearity, and composition with linear maps of the inputs (`precompose`).

## Main results

* `FAEST.Crt.applyRows` — the linear map of a list of rows: bit `r` is the parity of row `r`
  on the input.
* `FAEST.Crt.Alg.eval_eq` — evaluation is the output rows applied to the gate values.
* `FAEST.Crt.Alg.eval_xor_left`, `FAEST.Crt.Alg.eval_xor_right` — evaluation is bilinear.
* `FAEST.Crt.eval_precompose` — composing the gates with linear maps applies the maps first.
-/

@[expose] public section

namespace FAEST.Crt

open Assay

/-- The linear map with the given rows: bit `r` of the image of `a` is the parity of row `r`
on `a`. -/
def applyRows (rows : Array ℕ) (a : ℕ) : ℕ :=
  (List.range rows.size).foldl (fun out r =>
    if parity (rows[r]! &&& a) then out ||| (1 <<< r) else out) 0

/-- Bit `r` of `applyRows`: `r` indexes a row, and the row has odd parity on the input. -/
theorem testBit_applyRows (rows : Array ℕ) (a r : ℕ) :
    (applyRows rows a).testBit r = (decide (r < rows.size) && parity (rows[r]! &&& a)) :=
  testBit_foldl_setBits _ _ _

/-- `applyRows` is linear. -/
theorem applyRows_xor (rows : Array ℕ) (a a' : ℕ) :
    applyRows rows (a ^^^ a') = applyRows rows a ^^^ applyRows rows a' := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_xor, testBit_applyRows, testBit_applyRows, testBit_applyRows,
    Nat.and_xor_distrib_left, parity_xor]
  cases decide (r < rows.size) <;> rfl

/-- `applyRows` maps zero to zero. -/
theorem applyRows_zero (rows : Array ℕ) : applyRows rows 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp [testBit_applyRows, parity_zero]

/-- The parity of `combine f rows` on `a` is the parity of `f` on the image of `a`. -/
theorem parity_combine_and (f : ℕ) (rows : Array ℕ) (a : ℕ) :
    parity (combine f rows &&& a) = parity (f &&& applyRows rows a) := by
  -- Both sides are the exclusive or, over the set bits `i` of `f`, of row `i`'s parity on `a`.
  have hl : ∀ (L : List ℕ) (x : ℕ), parity (L.foldl (fun acc i => acc ^^^ rows[i]!) x &&& a) =
      (parity (x &&& a) ^^ L.foldl (fun acc i => acc ^^ parity (rows[i]! &&& a)) false) := by
    intro L
    induction L with
    | nil => intro x; simp
    | cons i L ih =>
      intro x
      rw [List.foldl_cons, ih, Nat.and_xor_distrib_right, parity_xor, List.foldl_cons,
        foldl_bxor _ L (false ^^ _)]
      cases parity (x &&& a) <;> simp
  rw [combine, hl, Nat.zero_and, parity_zero, Bool.false_xor, Nat.land_comm,
    parity_and_eq_foldl]
  congr 1
  funext acc i
  rw [testBit_applyRows]
  by_cases hi : i < rows.size
  · simp [hi]
  · simp [hi, parity_zero]

/-- The gate values of an algorithm on two inputs: bit `l` is the product of the parities of
gate `l`'s forms. -/
def Alg.gateValues (alg : Alg) (a b : ℕ) : ℕ :=
  (List.range alg.gates.size).foldl (fun gm i =>
    if parity (alg.gates[i]!.1 &&& a) && parity (alg.gates[i]!.2 &&& b) then gm ||| (1 <<< i)
    else gm) 0

/-- Evaluation is the output rows applied to the gate values. -/
theorem Alg.eval_eq (alg : Alg) (a b : ℕ) :
    alg.eval a b = applyRows alg.outputs (alg.gateValues a b) := rfl

/-- Bit `l` of the gate values: gate `l` exists, and both its forms are odd on the inputs. -/
theorem Alg.testBit_gateValues (alg : Alg) (a b l : ℕ) :
    (alg.gateValues a b).testBit l = (decide (l < alg.gates.size) &&
      (parity (alg.gates[l]!.1 &&& a) && parity (alg.gates[l]!.2 &&& b))) :=
  testBit_foldl_setBits _ _ _

/-- The gate values are linear in the left input. -/
theorem Alg.gateValues_xor_left (alg : Alg) (a a' b : ℕ) :
    alg.gateValues (a ^^^ a') b = alg.gateValues a b ^^^ alg.gateValues a' b := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Nat.testBit_xor, alg.testBit_gateValues, alg.testBit_gateValues, alg.testBit_gateValues,
    Nat.and_xor_distrib_left, parity_xor]
  cases decide (l < alg.gates.size) <;> cases parity (alg.gates[l]!.1 &&& a) <;>
    cases parity (alg.gates[l]!.1 &&& a') <;> cases parity (alg.gates[l]!.2 &&& b) <;> rfl

/-- The gate values are linear in the right input. -/
theorem Alg.gateValues_xor_right (alg : Alg) (a b b' : ℕ) :
    alg.gateValues a (b ^^^ b') = alg.gateValues a b ^^^ alg.gateValues a b' := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Nat.testBit_xor, alg.testBit_gateValues, alg.testBit_gateValues, alg.testBit_gateValues,
    Nat.and_xor_distrib_left, parity_xor]
  cases decide (l < alg.gates.size) <;> cases parity (alg.gates[l]!.1 &&& a) <;>
    cases parity (alg.gates[l]!.2 &&& b) <;> cases parity (alg.gates[l]!.2 &&& b') <;> rfl

/-- Evaluation is linear in the left input. -/
theorem Alg.eval_xor_left (alg : Alg) (a a' b : ℕ) :
    alg.eval (a ^^^ a') b = alg.eval a b ^^^ alg.eval a' b := by
  rw [alg.eval_eq, alg.eval_eq, alg.eval_eq, alg.gateValues_xor_left, applyRows_xor]

/-- Evaluation is linear in the right input. -/
theorem Alg.eval_xor_right (alg : Alg) (a b b' : ℕ) :
    alg.eval a (b ^^^ b') = alg.eval a b ^^^ alg.eval a b' := by
  rw [alg.eval_eq, alg.eval_eq, alg.eval_eq, alg.gateValues_xor_right, applyRows_xor]

/-- **Composing with linear maps applies them first**: the algorithm `precompose alg ar br`
evaluates `alg` on the images of its inputs under the rows `ar` and `br`. -/
theorem eval_precompose (alg : Alg) (ar br : Array ℕ) (na nb a b : ℕ) :
    (precompose alg ar br na nb).eval a b = alg.eval (applyRows ar a) (applyRows br b) := by
  rw [Alg.eval_eq, Alg.eval_eq]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Alg.testBit_gateValues, Alg.testBit_gateValues]
  simp only [precompose, Array.size_map]
  by_cases hl : l < alg.gates.size
  · simp only [hl, decide_true, Bool.true_and, getElem!_pos (alg.gates.map _) l
      (by simpa using hl), Array.getElem_map, getElem!_pos alg.gates l hl]
    rw [parity_combine_and, parity_combine_and]
  · simp [hl]

/-- **Bilinear maps agree when they agree on basis pairs**: an algorithm and a map `g` that is
linear in each argument agree on inputs below `2^na` and `2^nb` once they agree on every pair
`(2^i, 2^j)` with `i < na`, `j < nb`. -/
theorem Alg.eval_eq_of_basis (alg : Alg) (g : ℕ → ℕ → ℕ)
    (hgl : ∀ a a' b, g (a ^^^ a') b = g a b ^^^ g a' b)
    (hgr : ∀ a b b', g a (b ^^^ b') = g a b ^^^ g a b') {na nb : ℕ}
    (h : ∀ i < na, ∀ j < nb, alg.eval (2 ^ i) (2 ^ j) = g (2 ^ i) (2 ^ j)) {a b : ℕ}
    (ha : a < 2 ^ na) (hb : b < 2 ^ nb) : alg.eval a b = g a b := by
  -- A linear map sends an exclusive or of powers of two to the exclusive or of their images.
  have hlin : ∀ (φ : ℕ → ℕ), (∀ x y, φ (x ^^^ y) = φ x ^^^ φ y) → ∀ (L : List ℕ),
      φ (L.foldl (fun acc i => acc ^^^ 2 ^ i) 0) = L.foldl (fun acc i => acc ^^^ φ (2 ^ i)) 0 := by
    intro φ hφ L
    have h0 : φ 0 = 0 := by have := hφ 0 0; rw [Nat.xor_self] at this; simpa using this
    suffices ∀ x, φ (L.foldl (fun acc i => acc ^^^ 2 ^ i) x) =
        L.foldl (fun acc i => acc ^^^ φ (2 ^ i)) (φ x) by simpa [h0] using this 0
    induction L with
    | nil => intro x; rfl
    | cons i L ih => intro x; rw [List.foldl_cons, ih, hφ, List.foldl_cons]
  -- Both sides expand over the set bits of `a` and of `b`.
  have hexp : ∀ (F : ℕ → ℕ → ℕ), (∀ a a' b, F (a ^^^ a') b = F a b ^^^ F a' b) →
      (∀ a b b', F a (b ^^^ b') = F a b ^^^ F a b') → F a b = (bits a).foldl (fun acc i =>
        acc ^^^ (bits b).foldl (fun acc' j => acc' ^^^ F (2 ^ i) (2 ^ j)) 0) 0 := by
    intro F hl hr
    conv_lhs => rw [← foldl_xor_two_pow_bits a, ← foldl_xor_two_pow_bits b]
    rw [hlin (fun x => F x _) (fun x y => hl x y _)]
    apply List.foldl_ext
    intro acc i _
    rw [hlin (F (2 ^ i)) (hr (2 ^ i))]
  rw [hexp alg.eval alg.eval_xor_left alg.eval_xor_right, hexp g hgl hgr]
  apply List.foldl_ext
  intro acc i hi
  congr 1
  apply List.foldl_ext
  intro acc' j hj
  rw [h i (lt_of_mem_bits ha hi) j (lt_of_mem_bits hb hj)]

end FAEST.Crt
