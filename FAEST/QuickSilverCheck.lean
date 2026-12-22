/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ConstraintList
public import FAEST.ZkHashModel

/-!
# The QuickSilver check with masks

The prover hashes, with the ZK hash, the coefficient vector of each constraint of the system
(degree-two constraints raised to degree seven) and adds the masks `x1_d = v̄_d + ū_{d-1}`; the
verifier hashes each constraint's value at `Δ` (degree-two values times `Δ^5`), adds the masks
`q* = Σ_{i<6} q̄_i Δ^i` and recomputes `ã_0`. Both run the same constraint list
(`FAEST.ParamSet.owfConstraints_eq_feed`) on their own wires (`proveOwf_eq`, `verifyOwf_eq`).
Read in the field, under the challenge `chall_2`:

* coefficient `d` of the prover's `ã` is the coefficient vectors batched by `zkBatch`, plus
  coefficient `d` of Assay's mask polynomial `Assay.Vole.maskPoly` on the masks' values and
  tags (`elem_proveOwf`, `elem_maskCoefficients`);
* the verifier's `ã_0` is the prover's exactly when `Σ_{i≤6} ã_i Δ^i` equals the batched
  constraint values plus `Σ_{i<6} q̄_i Δ^i` (`elem_verifyOwf_eq_iff`), and on keys
  `q̄_i = v̄_i + ū_i Δ` those masks are the mask polynomial at `Δ`
  (`sum_masks_eq_eval_maskPoly`).

This is the check of `Assay.Vole.ResponseAccepts` with six masks, the identity rows
(`ParamSet.maskRows`), once the batched constraint's value is the batched constraint system at the keys.

## Main definitions

* `FAEST.ParamSet.constraintList` — the bit constraints, then the one-way function's.
* `FAEST.coeffVector`, `FAEST.valueVector` — what the prover and the verifier hash per
  constraint.
* `FAEST.ParamSet.maskCoefficients`, `FAEST.ParamSet.maskRows` — the prover's masks; the masks' rows.

## Main results

* `FAEST.ParamSet.proveOwf_eq`, `FAEST.ParamSet.verifyOwf_eq` — both hash the constraint list.
* `FAEST.elem_proveOwf`, `FAEST.elem_verifyOwf`, `FAEST.elem_verifyOwf_eq_iff` — the check in
  the field.
* `FAEST.elem_maskCoefficients`, `FAEST.sum_masks_eq_eval_maskPoly` — the masks are Assay's.
-/

@[expose] public section

namespace FAEST

open Assay

/-- The coefficient vector the prover hashes for a constraint: a degree-two constraint's two
coefficients at degrees five and six, a degree-seven constraint's seven coefficients. -/
def coeffVector (c : Constraint) : Array Nat :=
  if c.1 then (Array.range 7).map fun d => c.2.getD d 0
  else raisedVector (c.2.getD 0 0) (c.2.getD 1 0)

/-- The vector the verifier hashes for a constraint: its value at `Δ`, times `Δ^5` for a
degree-two constraint, as coefficient zero. -/
def valueVector (F : BinaryField) (delta delta5 : Nat) (c : Constraint) : Array Nat :=
  #[if c.1 then c.2.eval F delta else F.mul (c.2.eval F delta) delta5] ++ Array.replicate 6 0

/-- An update leaves seven accumulators at `s`. -/
theorem ZkHash.size_update_h0 (z : ZkHash) (v : Array Nat) : (z.update v).h0.size = 7 := by
  simp [ZkHash.update]

/-- An update leaves seven accumulators at `t`. -/
theorem ZkHash.size_update_h1 (z : ZkHash) (v : Array Nat) : (z.update v).h1.size = 7 := by
  simp [ZkHash.update]

/-- The prover's sink hashes the constraints' coefficient vectors. -/
theorem feed_prover (z : ZkHash) (h0 : z.h0.size = 7) (h1 : z.h1.size = 7) (l : List Constraint) :
    ConstraintSink.prover.feed z l = z.updateAll (l.map coeffVector) := by
  -- Each step keeps seven coefficients per accumulator.
  induction l generalizing z with
  | nil => rfl
  | cons c l ih =>
    have hstep : ConstraintSink.prover.take z c = z.update (coeffVector c) := by
      unfold ConstraintSink.take coeffVector
      split
      · rfl
      · exact z.raiseAndUpdate_eq h0 h1 _ _
    simp only [ConstraintSink.feed, List.foldl_cons, List.map_cons, ZkHash.updateAll_cons] at ih ⊢
    rw [hstep]
    exact ih _ (z.size_update_h0 _) (z.size_update_h1 _)

/-- The verifier's sink hashes the constraints' value vectors. -/
theorem feed_verifier (F : BinaryField) (delta delta5 : Nat) (z : ZkHash) (l : List Constraint) :
    (ConstraintSink.verifier F delta delta5).feed z l =
      z.updateAll (l.map (valueVector F delta delta5)) := by
  -- Each step is an update by the value vector.
  induction l generalizing z with
  | nil => rfl
  | cons c l ih =>
    simp only [ConstraintSink.feed, List.foldl_cons, List.map_cons, ZkHash.updateAll_cons] at ih ⊢
    rw [← ih]
    unfold ConstraintSink.take valueVector ConstraintSink.verifier
    split <;> rfl

namespace ParamSet

variable (p : ParamSet)

/-- The bit constraints `w_i (w_i + 1) = 0` on the first `n` wires. -/
def bitConstraintList (F : BinaryField) (w : Wires) (n : Nat) : List Constraint :=
  (List.range n).map fun i => (false, Poly.mul F (w.poly i) ((w.poly i).add #[0, 1]))

/-- The whole constraint system on the wires `w`: the bit constraints on the witness, then the
one-way function's. -/
def constraintList (ctx : ProverCtx) (w : Wires) (owfIn owfOut : ByteArray) : List Constraint :=
  bitConstraintList ctx.F w p.ell ++ p.owfConstraintList ctx w owfIn owfOut

/-- The prover's mask coefficients `x1_j = v̄_j + ū_{j-1}`. -/
def maskCoefficients (uBar vBar : Array Nat) : Array Nat :=
  (Array.range 7).map fun j =>
    (if j < 6 then vBar[j]! else 0) ^^^ (if j ≥ 1 then uBar[j - 1]! else 0)

/-- The prover's wires: the witness bits and their tags. -/
def proverWires (witness : ByteArray) (tags : Array Nat) : Wires :=
  ⟨(Wires.ofBytes witness).val.extract 0 p.ell, tags.extract 0 p.ell⟩

/-- **The prover hashes the constraint system's coefficient vectors**, then adds its masks. -/
theorem proveOwf_eq (witness : ByteArray) (tags uBar vBar : Array Nat)
    (owfIn owfOut chall2 : ByteArray) :
    p.proveOwf witness tags uBar vBar owfIn owfOut chall2 =
      ((p.zkHashInit chall2).updateAll
        ((p.constraintList p.proverCtx (p.proverWires witness tags) owfIn owfOut).map
          coeffVector)).finalize (maskCoefficients uBar vBar) := by
  -- The bit loop feeds the prover's sink; the rest is `owfConstraints_eq_feed`.
  unfold proveOwf
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have hbits : ∀ z : ZkHash, List.foldl (fun b a => b.addDeg2 (Poly.mul p.proverCtx.F
      ((p.proverWires witness tags).poly a) (((p.proverWires witness tags).poly a).add #[0, 1])))
      z (List.range' 0 [:p.ell].size) =
      ConstraintSink.prover.feed z
        (bitConstraintList p.proverCtx.F (p.proverWires witness tags) p.ell) := by
    intro z
    simp [ConstraintSink.feed, bitConstraintList, List.foldl_map, ConstraintSink.take,
      ConstraintSink.prover, List.range_eq_range']
  rw [pure_bind, ← feed_prover _ (by simp [zkHashInit]) (by simp [zkHashInit])]
  erw [hbits]
  rw [owfConstraints_eq_feed]
  simp only [constraintList, ConstraintSink.feed, List.foldl_append]
  rfl

/-- The verifier's wires: the masked witness bits and the keys' tags. -/
def verifierWires (d : ByteArray) (qRows : Array Nat) : Wires :=
  ⟨(Wires.ofBytes d).val.extract 0 p.ell, qRows.extract 0 p.ell⟩

/-- **The verifier hashes the constraint system's values at `Δ`**, adds the masks
`q* = Σ_{j<6} q̄_j Δ^j` and the prover's `Σ_{j=1}^{6} ã_j Δ^j`. -/
theorem verifyOwf_eq (d : ByteArray) (qRows qBar : Array Nat) (delta : Nat)
    (owfIn owfOut chall2 a1toi : ByteArray) :
    p.verifyOwf d qRows qBar delta owfIn owfOut chall2 a1toi =
      (List.range 6).foldl (fun acc j => acc ^^^ p.field.mul (p.elemAt a1toi j)
        (p.field.pow delta (j + 1)))
        (((p.zkHashInit chall2).updateAll
          ((p.constraintList p.proverCtx (p.verifierWires d qRows) owfIn owfOut).map
            (valueVector p.field delta (p.field.pow delta 5)))).finalize
          (#[(List.range 6).foldl
              (fun acc j => acc ^^^ p.field.mul qBar[j]! (p.field.pow delta j)) 0] ++
            Array.replicate 6 0))[0]! := by
  -- The bit loop feeds the verifier's sink; the rest is `owfConstraints_eq_feed`.
  unfold verifyOwf
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind]
  have hdp : ∀ j < 8, (Array.map (fun j => p.proverCtx.F.pow delta j) (Array.range 8))[j]! =
      p.field.pow delta j := fun j hj => by simp [hj, ParamSet.proverCtx]
  rw [hdp 5 (by omega), owfConstraints_eq_feed]
  have hbits : ∀ z : ZkHash, List.foldl (fun b a =>
      (ConstraintSink.verifier p.proverCtx.F delta (p.field.pow delta 5)).deg2 b
        (Poly.mul p.proverCtx.F ((p.verifierWires d qRows).poly a)
          (((p.verifierWires d qRows).poly a).add #[0, 1]))) z (List.range' 0 [:p.ell].size) =
      (ConstraintSink.verifier p.proverCtx.F delta (p.field.pow delta 5)).feed z
        (bitConstraintList p.proverCtx.F (p.verifierWires d qRows) p.ell) := by
    intro z
    simp [ConstraintSink.feed, bitConstraintList, List.foldl_map, ConstraintSink.take,
      List.range_eq_range']
  erw [hbits]
  rw [← ConstraintSink.feed_append, feed_verifier]
  change List.foldl _ (((p.zkHashInit chall2).updateAll
    ((p.constraintList p.proverCtx (p.verifierWires d qRows) owfIn owfOut).map
      (valueVector p.field delta (p.field.pow delta 5)))).finalize _)[0]! _ = _
  refine (List.foldl_ext _ (fun acc j => acc ^^^ p.field.mul (p.elemAt a1toi j)
    (p.field.pow delta (j + 1))) _ fun acc j hj => ?_).trans ?_
  · rw [hdp (j + 1) (by simp at hj; omega)]
    rfl
  · congr 6
    refine List.foldl_ext _ _ _ fun acc j hj => ?_
    rw [hdp j (by simp at hj; omega)]
    rfl
end ParamSet

/-- **The verifier's check value**: under the challenge `chall_2`, `ã_0` read in the field is
the constraint values batched by `zkBatch`, plus the masks `Σ_{i<6} q̄_i Δ^i`, plus the prover's
`Σ_{i<6} ã_{i+1} Δ^(i+1)`. -/
theorem elem_verifyOwf {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (r : p.ChallengeRest) (d : ByteArray) (qRows qBar : Array Nat) (delta : Nat)
    (owfIn owfOut a1toi : ByteArray) :
    let vs := (p.constraintList p.proverCtx (p.verifierWires d qRows) owfIn owfOut).map
      (valueVector p.field delta (p.field.pow delta 5))
    p.field.elem (p.verifyOwf d qRows qBar delta owfIn owfOut r.1 a1toi) =
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][0]! +
        ∑ i ∈ Finset.range 6, p.field.elem qBar[i]! * p.field.elem delta ^ i +
        ∑ i ∈ Finset.range 6,
          p.field.elem (p.elemAt a1toi i) * p.field.elem delta ^ (i + 1) := by
  -- Read `verifyOwf_eq` in the field: XOR folds are sums, and the ZK hash's coefficient zero is
  -- `elem_finalize_updateAll`.
  intro vs
  have hF := field_wellFormed hp
  rw [p.verifyOwf_eq, BinaryField.elem_foldl_xor, elem_finalize_updateAll hp r _ _ (by omega)]
  have hx : (#[(List.range 6).foldl (fun acc j => acc ^^^ p.field.mul qBar[j]!
      (p.field.pow delta j)) 0] ++ Array.replicate 6 0)[0]! =
      (List.range 6).foldl (fun acc j => acc ^^^ p.field.mul qBar[j]! (p.field.pow delta j)) 0 := by
    simp
  rw [hx, BinaryField.elem_foldl_xor, BinaryField.elem_zero, zero_add]
  simp only [BinaryField.elem_mul _ hF, BinaryField.elem_pow _ hF]
  rfl

/-- The rows of FAEST's six masks: mask `j` is key `j` of the mask block. -/
noncomputable def ParamSet.maskRows (p : ParamSet) : Fin 6 → Fin 6 → AdjoinRoot p.field.modulus :=
  fun j i => if j = i then 1 else 0

/-- **The prover's masks are Assay's mask polynomial**: with the masks' values `v̄` and tags
`ū`, the coefficients `x1_d = v̄_d + ū_{d-1}` are those of `Σ_j (ū_j Δ + v̄_j) Δ^j`. -/
theorem elem_maskCoefficients (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (uBar vBar : Array Nat) {d : ℕ} (hd : d < 7) :
    p.field.elem (ParamSet.maskCoefficients uBar vBar)[d]! =
      (Vole.maskPoly p.maskRows (fun i => p.field.elem vBar[(i : ℕ)]!)
        (fun i => p.field.elem uBar[(i : ℕ)]!)).coeff d := by
  -- Seven cases; in each, one or two terms of the mask polynomial reach degree `d`.
  rw [ParamSet.maskCoefficients, getElem!_pos _ d (by simp [hd]), Array.getElem_map,
    Array.getElem_range, BinaryField.elem_xor]
  simp only [Vole.maskPoly, Vole.hashF, ParamSet.maskRows, Fin.sum_univ_six,
    add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, ← pow_succ',
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  interval_cases d <;> simp [BinaryField.elem_zero, add_comm]

/-- **The prover's check coefficients**: under the challenge `chall_2`, coefficient `d` of the
prover's `ã` is the constraints' coefficient vectors batched by `zkBatch`, plus coefficient `d`
of the mask polynomial. -/
theorem elem_proveOwf {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (r : p.ChallengeRest) (witness : ByteArray) (tags uBar vBar : Array Nat)
    (owfIn owfOut : ByteArray) {d : ℕ} (hd : d < 7) :
    let vs := (p.constraintList p.proverCtx (p.proverWires witness tags) owfIn owfOut).map
      coeffVector
    p.field.elem (p.proveOwf witness tags uBar vBar owfIn owfOut r.1)[d]! =
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][d]! +
        (Vole.maskPoly p.maskRows
          (fun i => p.field.elem vBar[(i : ℕ)]!)
          (fun i => p.field.elem uBar[(i : ℕ)]!)).coeff d := by
  -- `proveOwf_eq`, then `elem_finalize_updateAll` and the masks.
  intro vs
  rw [p.proveOwf_eq, elem_finalize_updateAll hp r _ _ hd, elem_maskCoefficients p _ _ hd]

/-- **The verifier's masks are the mask polynomial at `Δ`**: when each mask key is
`q̄_i = v̄_i + ū_i Δ`, the verifier's `Σ_{i<6} q̄_i Δ^i` is the prover's mask polynomial at
`Δ`. -/
theorem sum_masks_eq_eval_maskPoly {p : ParamSet} [Fact (Irreducible p.field.modulus)]
    (q V U : Fin 6 → AdjoinRoot p.field.modulus) (Δ : AdjoinRoot p.field.modulus)
    (hq : ∀ i, q i = V i + U i * Δ) :
    ∑ i : Fin 6, q i * Δ ^ (i : ℕ) =
      (Vole.maskPoly p.maskRows V U).eval Δ := by
  -- `Assay.Vole.eval_maskPoly`, with the identity rows.
  rw [Vole.eval_maskPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Vole.hashF, ParamSet.maskRows, hq]

/-- **The verifier's QuickSilver check**: the recomputed `ã_0` is the prover's `a_0` exactly when
`Σ_{i≤6} ã_i Δ^i` equals the batched constraint values plus the masks: Assay's masked check
(`Assay.Vole.ResponseAccepts`) with the batched constraint's value read from the verifier's
constraint list. -/
theorem elem_verifyOwf_eq_iff {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (r : p.ChallengeRest) (d : ByteArray)
    (qRows qBar : Array Nat) (delta : Nat) (owfIn owfOut a1toi : ByteArray)
    (a0 : AdjoinRoot p.field.modulus) :
    let vs := (p.constraintList p.proverCtx (p.verifierWires d qRows) owfIn owfOut).map
      (valueVector p.field delta (p.field.pow delta 5))
    p.field.elem (p.verifyOwf d qRows qBar delta owfIn owfOut r.1 a1toi) = a0 ↔
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][0]! +
          ∑ i ∈ Finset.range 6, p.field.elem qBar[i]! * p.field.elem delta ^ i =
        a0 + ∑ i ∈ Finset.range 6,
          p.field.elem (p.elemAt a1toi i) * p.field.elem delta ^ (i + 1) := by
  -- In characteristic two, moving the prover's terms across is adding them.
  intro vs
  rw [elem_verifyOwf hp r]
  have h2 : ∀ x : AdjoinRoot p.field.modulus, x + x = 0 := Assay.adjoinRoot_add_self
  generalize (∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][0]! +
    ∑ i ∈ Finset.range 6, p.field.elem qBar[i]! * p.field.elem delta ^ i) = X
  generalize ∑ i ∈ Finset.range 6,
    p.field.elem (p.elemAt a1toi i) * p.field.elem delta ^ (i + 1) = Z
  constructor
  · rintro rfl
    simp only [add_assoc, h2, add_zero]
  · rintro rfl
    simp only [add_assoc, h2, add_zero]

end FAEST
