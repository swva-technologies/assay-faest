/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.MaskCorrelation
public import FAEST.VerifierTranscript

/-!
# The honest transcript

For an honest commitment, the verifier's reconstruction agrees with the prover:

* the lifted rows and masks satisfy the VOLE correlation `q = v + u · Δ` with
  `Δ = W_CRT · Δ'` (`elem_liftColumns_rowsCorrelated`, with `MaskCorrelation`);
* the verifier's `d` hash is the prover's `ṽ` (`honest_dHash`), since the VOLE hash is linear;
* the verifier's wires are keys of the prover's under `Δ` (`honest_wireKeys`), and the extended
  witness of an accepted key satisfies the constraint system (`satisfies_signatureConstraints`);
* so the verifier's QuickSilver value `ã_0` is the prover's `a_0` (`honest_a0`).

These are what the signing simulator needs: it computes `ṽ` and `a_0` the verifier's way,
from the opened seeds alone.
-/

@[expose] public section

open Polynomial Assay Finset
namespace FAEST

/-- **The VOLE hash keeps a VOLE correlation**: if each input satisfies `q_i = v_i + u_i · Δ`,
so does each output of the hash. -/
theorem elem_voleHash_correlation {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (sd : ByteArray) {xq xv xu : Array ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hq : xq.size = N + 4) (hv : xv.size = N + 4) (hu : xu.size = N + 4)
    (Δ : AdjoinRoot p.field.modulus)
    (h : ∀ i < N + 4, p.field.elem xq[i]! = p.field.elem xv[i]! + p.field.elem xu[i]! * Δ)
    (r : Fin 4) :
    p.field.elem (p.voleHash sd xq)[(r : ℕ)]! =
      p.field.elem (p.voleHash sd xv)[(r : ℕ)]! + p.field.elem (p.voleHash sd xu)[(r : ℕ)]! * Δ := by
  rw [elem_voleHash hp sd hN hq, elem_voleHash hp sd hN hv, elem_voleHash hp sd hN hu]
  simp only [Vole.hashF, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i i.2]; ring

/-- The lifted rows have `ℓ` entries. -/
theorem size_liftColumns (p : ParamSet) (t : Crt.Tables) (rows : Array ℕ) :
    (p.liftColumns t (columnsOf rows p.ellHat)).size = p.ell := by
  unfold ParamSet.liftColumns
  rw [Array.size_map, Array.size_extract, (columnsOf_spec _ _).1]
  unfold ParamSet.ellHat; omega

/-- **The rows' VOLE correlation in `F_{2^λ}`**: lifted row `x < ℓ` of the verifier is the
prover's plus `u_x · Δ`. -/
theorem elem_liftColumns_rowsCorrelated (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (Q : Array ℕ) (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((sv).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (sv).1[0]!.testBit x)
    {x : ℕ} (hx : x < p.ell) :
    p.field.elem (p.liftColumns t (columnsOf (Q)
        p.ellHat))[x]! =
      p.field.elem (p.liftColumns t (columnsOf (sv).2 p.ellHat))[x]! +
        p.field.elem (if bit (slice (sv).1[0]! 0 p.ell) x then 1 else 0) *
          p.field.elem (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) := by
  have hD : slice (bitsOf chall3) 0 (p.lambda - p.wGrind) < 2 ^ (p.lambda - p.wGrind) := by
    unfold slice; exact Nat.mod_lt _ (by positivity)
  rw [liftColumns_rowsCorrelated p hp t Q sv chall3 c hQ hcons x hx,
    matMulTbl_wCrt_lambda htab hcrt hD, BinaryField.elem_xor, bit_eq_testBit,
    testBit_slice _ _ _ _ hx, zero_add]
  split_ifs <;> simp [BinaryField.elem_one, BinaryField.elem_zero]

/-- **The verifier's `d` hash is the prover's `ṽ`**: with the prover's `ũ` sent as bytes, and
inputs in a VOLE correlation `q_i = v_i + u_i · Δ`, the verifier's `q̃_i ⊕ ũ_i · Δ` are the
prover's `ṽ_i`. -/
theorem dHash_eq_vTilde {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (sd : ByteArray) {xq xv xu : Array ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hq : xq.size = N + 4) (hv : xv.size = N + 4) (hu : xu.size = N + 4)
    (hqlt : ∀ i : ℕ, xq[i]! < 2 ^ p.lambda) (hvlt : ∀ i : ℕ, xv[i]! < 2 ^ p.lambda) (hult : ∀ i : ℕ, xu[i]! < 2 ^ p.lambda)
    {delta : ℕ}
    (h : ∀ i < N + 4, p.field.elem xq[i]! =
      p.field.elem xv[i]! + p.field.elem xu[i]! * p.field.elem delta) :
    (Array.range 4).map (fun i => (p.voleHash sd xq)[i]! ^^^
      p.field.mul (p.elemAt (p.elemsBytes (p.voleHash sd xu)) i) delta) = p.voleHash sd xv := by
  have hF := field_wellFormed hp
  have hb := field_bits p
  have hsz : ∀ xs, (p.voleHash sd xs).size = 4 := fun xs => by rw [voleHash_eq]; simp
  apply Array.ext (by simp [hsz])
  intro i hi _
  simp only [Array.size_map, Array.size_range] at hi
  simp only [Array.getElem_map, Array.getElem_range]
  have hut : p.elemAt (p.elemsBytes (p.voleHash sd xu)) i = (p.voleHash sd xu)[i]! := by
    rw [elemAt_elemsBytes hp _ (by rw [hsz]; exact hi)
      (by have := voleHash_lt hp sd xu hult i; rwa [getElem!_pos _ i (by rw [hsz]; exact hi)] at this)]
    rw [getElem!_pos _ i (by rw [hsz]; exact hi)]
  rw [hut, ← getElem!_pos (p.voleHash sd xv) i (by rw [hsz]; exact hi)]
  have hlt : ∀ y, y < 2 ^ p.field.bits ↔ y < 2 ^ p.lambda := fun y => by rw [hb]
  apply BinaryField.elem_inj _ hF
  · rw [hlt]; exact Nat.xor_lt_two_pow (voleHash_lt hp sd xq hqlt i)
      (by rw [← hb]; exact p.field.mul_lt hF _ _)
  · rw [hlt]; exact voleHash_lt hp sd xv hvlt i
  rw [BinaryField.elem_xor, BinaryField.elem_mul _ hF,
    elem_voleHash_correlation hp sd hN hq hv hu _ h ⟨i, hi⟩]
  have h2 : ∀ x : AdjoinRoot p.field.modulus, x + x = 0 := Assay.adjoinRoot_add_self
  simp only [add_assoc, h2, add_zero]

/-- **A constraint's coefficients**: if a constraint of degree `e ∈ {2, 7}` is the check
polynomial of `g` on tags `V` and values `w`, the coefficient vector the prover hashes for it
is that of QuickSilver's polynomial of `g` at degree seven, below degree seven. -/
theorem elem_coeffVector {p : ParamSet} [Fact (Irreducible p.field.modulus)]
    {σ : Type} (c : Constraint) (g : MvPolynomial σ (AdjoinRoot p.field.modulus))
    (V w : σ → AdjoinRoot p.field.modulus) {e : ℕ} (he : e = 7 ∨ e = 2)
    (hc : c.1 = decide (e = 7)) (hpoly : c.2.toPolynomial p.field = Vole.checkPoly g e V w)
    (hg : g.totalDegree ≤ e) {d : ℕ} (hd : d < 7) :
    p.field.elem (coeffVector c)[d]! = (Vole.checkPoly g 7 V w).coeff d := by
  rcases he with rfl | rfl
  · simp only [coeffVector, hc, decide_true, ite_true]
    rw [getElem!_pos _ d (by simp [hd]), Array.getElem_map, Array.getElem_range, ← hpoly,
      Poly.coeff_toPolynomial]
  · simp only [coeffVector, hc, show ¬ (2 = 7) by omega, decide_false, Bool.false_eq_true,
      ite_false]
    rw [show (7 : ℕ) = 5 + 2 from rfl, Vole.checkPoly_raise hg, ← hpoly, Polynomial.coeff_X_pow_mul',
      raisedVector]
    interval_cases d <;> simp [Poly.coeff_toPolynomial, BinaryField.elem_zero]

variable {p : ParamSet} [Fact (Irreducible p.field.modulus)]

/-- **The constraint coefficients are QuickSilver's.** On wires holding `ℓ` bits with their
tags, the list of coefficient vectors the prover hashes has one entry per constraint of
`signatureConstraints`, and coefficient `d < 7` of entry `j` is that of QuickSilver's polynomial
of constraint `j` at degree seven, on the tags and the values. -/
theorem elem_constraintCoeffs (hp : p ∈ allParamSets) {w : Wires} (hv : w.val.size = p.ell)
    (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1) (owfIn owfOut : ByteArray)
    {d : ℕ} (hd : d < 7) :
    ∃ hlen : ((p.constraintList p.proverCtx w owfIn owfOut).map coeffVector).length =
        p.ell + p.constraintCount owfIn owfOut,
      ∀ j : Fin (p.ell + p.constraintCount owfIn owfOut),
        p.field.elem (((p.constraintList p.proverCtx w owfIn owfOut).map
          coeffVector)[j.1]'(by rw [hlen]; exact j.2))[d]! =
        (Vole.checkPoly (p.signatureConstraints owfIn owfOut j) 7
          (fun i => p.field.elem w.tag[i.1]!) (fun i => p.field.elem w.val[i.1]!)).coeff d := by
  have hown := ParamSet.length_owfConstraintList hp hv ht hb owfIn owfOut
  have hbits : (ParamSet.bitConstraintList p.proverCtx.F w p.ell).length = p.ell := by
    simp [ParamSet.bitConstraintList]
  refine ⟨by simp [ParamSet.constraintList, hown, hbits], fun j => ?_⟩
  simp only [List.getElem_map]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · have hi : (i : ℕ) < (ParamSet.bitConstraintList p.proverCtx.F w p.ell).length := by
      rw [hbits]; exact i.2
    have hdeg : (p.bitPoly i).totalDegree ≤ 2 := by
      unfold ParamSet.bitPoly
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (MvPolynomial.X i : MvPolynomial (Fin p.ell)
          (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 := by simp
      exact add_le_add hx ((MvPolynomial.totalDegree_add _ _).trans (max_le hx (by simp)))
    simp only [ParamSet.signatureConstraints, Fin.append_left, Fin.val_castAdd,
      ParamSet.constraintList, List.getElem_append_left hi]
    simp only [ParamSet.bitConstraintList, List.getElem_map, List.getElem_range]
    rw [show p.proverCtx.F = p.field from rfl]
    have hpoly := toPolynomial_bitConstraint hp w i i (fun i => p.field.elem w.tag[i.1]!)
      (fun i => p.field.elem w.val[i.1]!) rfl rfl
    exact elem_coeffVector (false, Poly.mul p.field (w.poly ↑i) ((w.poly ↑i).add #[0, 1]))
      (p.bitPoly i) (fun i => p.field.elem w.tag[i.1]!)
      (fun i => p.field.elem w.val[i.1]!) (Or.inr rfl) (by simp) hpoly hdeg hd
  · obtain ⟨h1, h2, h3⟩ := ParamSet.toPolynomial_owfConstraintList hp hv ht hb owfIn owfOut k
    simp only [ParamSet.signatureConstraints, Fin.append_right, Fin.val_natAdd,
      ParamSet.constraintList]
    rw [List.getElem_append_right (by rw [hbits]; omega)]
    have hidx : p.ell + k.1 - (ParamSet.bitConstraintList p.proverCtx.F w p.ell).length = k.1 := by
      rw [hbits]; omega
    simp only [hidx]
    have hdeg : p.constraintDegree owfIn owfOut k = 7 ∨ p.constraintDegree owfIn owfOut k = 2 := by
      simp only [ParamSet.constraintDegree]
      split <;> simp
    exact elem_coeffVector _ (p.constraintPolys owfIn owfOut k)
      (fun i => p.field.elem w.tag[i.1]!) (fun i => p.field.elem w.val[i.1]!) hdeg h1 h2 h3 hd

/-- The signature's constraints have degree at most seven. -/
theorem totalDegree_signatureConstraints_le (hp : p ∈ allParamSets) (owfIn owfOut : ByteArray)
    (j : Fin (p.ell + p.constraintCount owfIn owfOut)) :
    (p.signatureConstraints owfIn owfOut j).totalDegree ≤ 7 := by
  -- Bit constraints have degree two, the circuit's two or seven.
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [ParamSet.signatureConstraints, Fin.append_left]
    unfold ParamSet.bitPoly
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : (MvPolynomial.X i : MvPolynomial (Fin p.ell)
        (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 := by simp
    have h1 : (1 : MvPolynomial (Fin p.ell) (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 := by
      simp
    have := add_le_add hx ((MvPolynomial.totalDegree_add _ _).trans (max_le hx h1))
    omega
  · simp only [ParamSet.signatureConstraints, Fin.append_right]
    exact ParamSet.totalDegree_constraintPolys_le hp owfIn owfOut k

omit [Fact (Irreducible p.field.modulus)] in
/-- `checkPoly` of a batch is the batch of the polynomials. -/
theorem checkPoly_batch {F : Type*} [Field F] {c L : ℕ} (f : Fin c → MvPolynomial (Fin L) F)
    (γ : Fin c → F) (d : ℕ) (V w : Fin L → F) :
    Vole.checkPoly (Vole.batch f γ) d V w = ∑ k, Polynomial.C (γ k) * Vole.checkPoly (f k) d V w := by
  simp only [Vole.batch, Vole.checkPoly_sum, Vole.checkPoly_C_mul]

/-- **The batched coefficients**: the ZK hash's batching of the prover's coefficient vectors,
at degree `d < 7`, is the coefficient of QuickSilver's polynomial of the batched
`signatureConstraints`. -/
theorem sum_zkBatch_constraintCoeffs (hp : p ∈ allParamSets) {w : Wires}
    (hv : w.val.size = p.ell) (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1)
    (owfIn owfOut : ByteArray) (r : p.ChallengeRest) {d : ℕ} (hd : d < 7) :
    let vs := (p.constraintList p.proverCtx w owfIn owfOut).map coeffVector
    ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][d]! =
      (Vole.checkPoly (Vole.batch (p.signatureConstraints owfIn owfOut)
          (p.zkBatch (p.ell + p.constraintCount owfIn owfOut) r)) 7
        (fun i => p.field.elem w.tag[i.1]!) (fun i => p.field.elem w.val[i.1]!)).coeff d := by
  intro vs
  obtain ⟨hlen, hval⟩ := elem_constraintCoeffs hp hv ht hb owfIn owfOut hd
  have key : ∀ (m : ℕ) (hm : vs.length = m),
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][d]! =
        ∑ k : Fin m, p.zkBatch m r k * p.field.elem (vs[k.1]'(by rw [hm]; exact k.2))[d]! := by
    rintro _ rfl
    rfl
  rw [key _ hlen, checkPoly_batch, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun k _ => by rw [hval k, Polynomial.coeff_C_mul]

/-- **QuickSilver completeness, byte level**: if the verifier's wires have the prover's keys
(`tag + val Δ`), its masks are the prover's in a VOLE correlation, the prover's bits satisfy the
constraints, and `ã_1, …, ã_6` are sent as the prover's, the verifier's `ã_0` is the prover's
`a_0`. -/
theorem elem_verifyOwf_eq_proveOwf (hp : p ∈ allParamSets) (r : p.ChallengeRest)
    (d witness : ByteArray) (qRows vRows qBar uBar vBar : Array ℕ) (delta : ℕ)
    (owfIn owfOut a1toi : ByteArray)
    (hvv : (p.verifierWires d qRows).val.size = p.ell)
    (hvt : (p.verifierWires d qRows).tag.size = p.ell)
    (hvb : ∀ i : ℕ, (p.verifierWires d qRows).val[i]! ≤ 1)
    (hpv : (p.proverWires witness vRows).val.size = p.ell)
    (hpt : (p.proverWires witness vRows).tag.size = p.ell)
    (hpb : ∀ i : ℕ, (p.proverWires witness vRows).val[i]! ≤ 1)
    (hkeys : ∀ i : Fin p.ell, p.field.elem (p.verifierWires d qRows).tag[i.1]! + p.field.elem (p.verifierWires d qRows).val[i.1]! * p.field.elem delta =
      p.field.elem (p.proverWires witness vRows).tag[i.1]! + p.field.elem (p.proverWires witness vRows).val[i.1]! * p.field.elem delta)
    (hmask : ∀ i < 6, p.field.elem qBar[i]! =
      p.field.elem vBar[i]! + p.field.elem uBar[i]! * p.field.elem delta)
    (hsat : Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.signatureConstraints owfIn owfOut)
      (fun i => p.field.elem (p.proverWires witness vRows).val[i.1]!))
    (ha : ∀ i < 6, p.field.elem (p.elemAt a1toi i) =
      p.field.elem (p.proveOwf witness vRows uBar vBar owfIn owfOut r.1)[i + 1]!) :
    p.field.elem (p.verifyOwf d qRows qBar delta owfIn owfOut r.1 a1toi) =
      p.field.elem (p.proveOwf witness vRows uBar vBar owfIn owfOut r.1)[0]! := by
  -- The prover's coefficients: the batched check polynomial's plus the masks'.
  have hcoef : ∀ k < 7, p.field.elem (p.proveOwf witness vRows uBar vBar owfIn owfOut r.1)[k]! =
      (Vole.checkPoly (Vole.batch (p.signatureConstraints owfIn owfOut)
        (p.zkBatch (p.ell + p.constraintCount owfIn owfOut) r)) 7
        (fun i => p.field.elem (p.proverWires witness vRows).tag[i.1]!) (fun i => p.field.elem (p.proverWires witness vRows).val[i.1]!)).coeff k +
      (Vole.maskPoly p.maskRows (fun i => p.field.elem vBar[(i : ℕ)]!)
        (fun i => p.field.elem uBar[(i : ℕ)]!)).coeff k := by
    intro k hk
    have h := elem_proveOwf hp r witness vRows uBar vBar owfIn owfOut hk
    simp only at h
    rw [h, ← sum_zkBatch_constraintCoeffs hp hpv hpt hpb owfIn owfOut r hk]
  -- The batch vanishes on the prover's bits.
  have hB : MvPolynomial.eval (fun i => p.field.elem (p.proverWires witness vRows).val[i.1]!)
      (Vole.batch (p.signatureConstraints owfIn owfOut)
        (p.zkBatch (p.ell + p.constraintCount owfIn owfOut) r)) = 0 := by
    simp only [Vole.batch, map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hsat k
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [this, mul_zero]
  -- The masks are the mask polynomial at `Δ`, of degree below seven.
  have hM : ∑ i ∈ Finset.range 6, p.field.elem qBar[i]! * p.field.elem delta ^ i =
      ∑ j ∈ Finset.range 7, (Vole.maskPoly p.maskRows (fun i => p.field.elem vBar[(i : ℕ)]!)
        (fun i => p.field.elem uBar[(i : ℕ)]!)).coeff j * p.field.elem delta ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => p.field.elem qBar[i]! * p.field.elem delta ^ i),
      sum_masks_eq_eval_maskPoly (fun i : Fin 6 => p.field.elem qBar[(i : ℕ)]!) _ _ _
        (fun i => hmask i i.2)]
    have hdeg := Vole.degree_maskPoly_lt (d := 7) p.maskRows (fun i => p.field.elem vBar[(i : ℕ)]!)
      (fun i => p.field.elem uBar[(i : ℕ)]!)
    refine Polynomial.eval_eq_sum_range' ?_ _
    by_cases h0 : Vole.maskPoly p.maskRows (fun i => p.field.elem vBar[(i : ℕ)]!)
      (fun i => p.field.elem uBar[(i : ℕ)]!) = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 hdeg
  refine (elem_verifyOwf_eq_iff hp r d qRows qBar delta owfIn owfOut a1toi _).2 ?_
  rw [sum_zkBatch_constraintValues hp hvv hvt hvb owfIn owfOut delta r, funext hkeys,
    Vole.check_complete (Vole.totalDegree_batch_le _ _
      (totalDegree_signatureConstraints_le hp owfIn owfOut)) hB, hM, ← Finset.sum_add_distrib]
  have hRHS : p.field.elem (p.proveOwf witness vRows uBar vBar owfIn owfOut r.1)[0]! +
      ∑ i ∈ Finset.range 6, p.field.elem (p.elemAt a1toi i) * p.field.elem delta ^ (i + 1) =
      ∑ j ∈ Finset.range 7, p.field.elem (p.proveOwf witness vRows uBar vBar owfIn owfOut r.1)[j]! *
        p.field.elem delta ^ j := by
    have hs : ∑ i ∈ Finset.range 6, p.field.elem (p.elemAt a1toi i) * p.field.elem delta ^ (i + 1) =
        ∑ i ∈ Finset.range 6, p.field.elem
          (p.proveOwf witness vRows uBar vBar owfIn owfOut r.1)[i + 1]! * p.field.elem delta ^ (i + 1) :=
      Finset.sum_congr rfl fun i hi => by rw [ha i (Finset.mem_range.1 hi)]
    rw [hs, Finset.sum_range_succ' (fun j => p.field.elem
      (p.proveOwf witness vRows uBar vBar owfIn owfOut r.1)[j]! * p.field.elem delta ^ j) 6,
      pow_zero, mul_one, add_comm]
  rw [hRHS]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hcoef j (Finset.mem_range.1 hj), add_mul]

omit [Fact (Irreducible p.field.modulus)] in
/-- Bit `i` of a byte string's wires is bit `i` of its little-endian value. -/
theorem getElem!_bytesBits_ofLE (b : ByteArray) (i : ℕ) :
    (bytesBits b.data)[i]! = (bitsOf b >>> i) % 2 := by
  have h : ∀ x j : ℕ, x >>> j % 2 = (x.testBit j).toNat := fun x j => by
    rcases Nat.mod_two_eq_zero_or_one (x >>> j) with h | h
    · rw [h]
      have : x.testBit j ≠ true := fun ht => by
        rw [← Assay.shiftRight_mod_two_eq_one_iff] at ht; omega
      simp_all
    · rw [h, (Assay.shiftRight_mod_two_eq_one_iff x j).1 h]; rfl
  rw [getElem!_bytesBits_eq, bitsOf, h, h, Assay.testBit_ofLE]
  rfl

omit [Fact (Irreducible p.field.modulus)] in
/-- In characteristic two, a key `q = v + u Δ` with value `w ⊕ u` is the key with value `w`. -/
theorem key_of_masked {p : ParamSet} (q v w u : ℕ) (Δ : AdjoinRoot p.field.modulus)
    (hq : p.field.elem q = p.field.elem v + p.field.elem u * Δ) :
    p.field.elem q + p.field.elem (w ^^^ u) * Δ = p.field.elem v + p.field.elem w * Δ := by
  rw [hq, BinaryField.elem_xor, add_mul]
  have h2 : ∀ x : AdjoinRoot p.field.modulus, x + x = 0 := Assay.adjoinRoot_add_self
  have : p.field.elem u * Δ + (p.field.elem w * Δ + p.field.elem u * Δ) = p.field.elem w * Δ := by
    rw [add_comm (p.field.elem w * Δ), ← add_assoc, h2, zero_add]
  rw [add_assoc, this]

/-- **The honest wires' keys**: with the masked witness `d = w ⊕ u` and consistent
corrections, the verifier's wire `i` (tag `q_i`, value `d_i`) has the key `v_i + w_i Δ` of the
prover's wire (tag `v_i`, value `w_i`). -/
theorem honest_wireKeys (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (Q : Array ℕ) (sv : Array ℕ × Array ℕ) (chall3 c witness : ByteArray)
    (hwit : witness.size = p.ell / 8)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((sv).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (sv).1[0]!.testBit x)
    (i : Fin p.ell) :
    let d := bytesOf (bitsOf witness ^^^ slice sv.1[0]! 0 p.ell) (p.ell / 8)
    let Δ := p.field.elem (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda)
    p.field.elem (p.verifierWires d (p.liftColumns t (columnsOf Q p.ellHat))).tag[i.1]! +
        p.field.elem (p.verifierWires d (p.liftColumns t (columnsOf Q p.ellHat))).val[i.1]! * Δ =
      p.field.elem (p.proverWires witness (p.liftColumns t (columnsOf sv.2 p.ellHat))).tag[i.1]! +
        p.field.elem (p.proverWires witness (p.liftColumns t (columnsOf sv.2 p.ellHat))).val[i.1]! * Δ := by
  intro d Δ
  have hl := eight_mul_ell_div hp
  have hX : bitsOf witness ^^^ slice sv.1[0]! 0 p.ell < 2 ^ (8 * (p.ell / 8)) := by
    rw [hl]
    refine Nat.xor_lt_two_pow ?_ (by unfold slice; exact Nat.mod_lt _ (by positivity))
    have := Assay.ofLE_lt witness; rwa [hwit, hl] at this
  have hd : bitsOf d = bitsOf witness ^^^ slice sv.1[0]! 0 p.ell := Assay.ofLE_toLE hX
  simp only [ParamSet.verifierWires, ParamSet.proverWires, val_ofBytes,
    Assay.getElem!_extract_eq, zero_add, i.2, ite_true, getElem!_bytesBits_ofLE, hd,
    bit_xor]
  have hu : (slice sv.1[0]! 0 p.ell >>> i.1) % 2 =
      if bit (slice sv.1[0]! 0 p.ell) i.1 then 1 else 0 := by
    unfold bit
    rcases Nat.mod_two_eq_zero_or_one (slice sv.1[0]! 0 p.ell >>> i.1) with h | h <;> simp [h]
  rw [hu]
  exact key_of_masked _ _ _ _ Δ
    (elem_liftColumns_rowsCorrelated p hp htab hcrt Q sv chall3 c hQ hcons i.2)

omit [Fact (Irreducible p.field.modulus)] in
/-- The commitment's corrections: `u ⊕ u_i` for the trees `1 ≤ i < τ`, as `ℓ/8` bytes each. -/
theorem voleCommitG_c (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) :
    (p.voleCommitG t hi bavc sv gv).c = (List.range' 1 (p.tau - 1)).foldl
      (fun c i => c ++ bytesOf (slice sv.1[0]! 0 p.ell ^^^ slice sv.1[i]! 0 p.ell) (p.ell / 8))
      ByteArray.empty := by
  unfold ParamSet.voleCommitG
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, bind_pure_comp, map_pure]
  show List.foldl _ _ (List.range' 1 ((p.tau - 1 + 1 - 1) / 1)) = _
  congr 2
  omega

omit [Fact (Irreducible p.field.modulus)] in
/-- **Honest corrections are consistent**: tree `i`'s `u_i` plus the correction `c_i` agrees with
`u_0` on the first `ℓ` bits. -/
theorem voleCommitG_consistent (hp : p ∈ allParamSets) (t : Crt.Tables) (hiB : ByteArray)
    (bavc : Bavc) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) :
    ∀ i < p.tau, ∀ x < p.ell,
      (sv.1[i]! ^^^ (if i = 0 then 0 else bitsOf ((p.voleCommitG t hiB bavc sv gv).c.extract
        ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x = sv.1[0]!.testBit x := by
  intro i hi x hx
  have hl := eight_mul_ell_div hp
  split_ifs with h0
  · subst h0; simp
  have hmap : ∀ (l : List ℕ) (e : ByteArray), l.foldl (fun c i => c ++ bytesOf
      (slice sv.1[0]! 0 p.ell ^^^ slice sv.1[i]! 0 p.ell) (p.ell / 8)) e =
      (l.map fun i => bytesOf (slice sv.1[0]! 0 p.ell ^^^ slice sv.1[i]! 0 p.ell)
        (p.ell / 8)).foldl (· ++ ·) e := by
    intro l; induction l with
    | nil => simp
    | cons y l ih => intro e; simp [ih]
  have hc : bitsOf ((p.voleCommitG t hiB bavc sv gv).c.extract ((i - 1) * (p.ell / 8))
      (i * (p.ell / 8))) = slice sv.1[0]! 0 p.ell ^^^ slice sv.1[i]! 0 p.ell := by
    rw [voleCommitG_c, hmap, show i * (p.ell / 8) = (p.ell / 8) * (i - 1 + 1) by
        rw [Nat.sub_add_cancel (by omega), Nat.mul_comm],
      Nat.mul_comm (i - 1), Assay.Kat.Bytes.extract_foldl_append_block _ (fun b hb => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb; exact size_toLE _ _) (i - 1)
        (by simp; omega)]
    rw [List.getElem_map, List.getElem_range']
    rw [show 1 + 1 * (i - 1) = i by omega]
    exact ofLE_toLE (by
      rw [hl]; exact Nat.xor_lt_two_pow (by unfold slice; exact Nat.mod_lt _ (by positivity))
        (by unfold slice; exact Nat.mod_lt _ (by positivity)))
  rw [hc, Nat.testBit_xor, Nat.testBit_xor, testBit_slice _ _ _ _ hx, testBit_slice _ _ _ _ hx,
    zero_add]
  cases sv.1[i]!.testBit x <;> cases sv.1[0]!.testBit x <;> rfl

/-- **The witness satisfies the signature's constraints**: the bit constraints, and the one-way
function's on the extended witness of an accepted key. -/
theorem satisfies_signatureConstraints (hp : p ∈ allParamSets) {key x : ByteArray}
    (hkey : key.size = p.lambda / 8) (hx : x.size = p.owfInputBytes)
    (hacc : keyAccepted key = true) (tags : Array ℕ) :
    Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.signatureConstraints x (owf p key x))
      (fun i => p.field.elem (p.proverWires (p.extendWitness key x) tags).val[i.1]!) := by
  have hval : ∀ i : Fin p.ell, (p.proverWires (p.extendWitness key x) tags).val[i.1]! =
      (bytesBits (p.extendWitness key x).data)[i.1]! := fun i => by
    simp only [ParamSet.proverWires, val_ofBytes, Assay.getElem!_extract_eq, zero_add, i.2,
      ite_true]
  intro k
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hval]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [ParamSet.signatureConstraints, Fin.append_left, ParamSet.bitPoly, map_mul, map_add,
      MvPolynomial.eval_X, map_one]
    rw [getElem!_bytesBits_eq]
    rcases Nat.mod_two_eq_zero_or_one ((p.extendWitness key x).data[i.1 / 8]!.toNat >>> (i.1 % 8))
      with h | h <;> rw [h]
    · simp [BinaryField.elem_zero]
    · rw [BinaryField.elem_one, one_mul, Assay.adjoinRoot_add_self]
  · simp only [ParamSet.signatureConstraints, Fin.append_right]
    have := ParamSet.satisfies_extendedBits hp hkey hx hacc j
    simpa [ParamSet.extendedBits] using this

omit [Fact (Irreducible p.field.modulus)] in
/-- Lifted rows are below `2^λ`. -/
theorem liftColumns_lt (hp : p ∈ allParamSets) (t : Crt.Tables) (cols : Array ℕ) (i : ℕ) :
    (p.liftColumns t cols)[i]! < 2 ^ p.lambda := by
  have hw := wGrind_le_lambda p hp
  unfold ParamSet.liftColumns
  by_cases hi : i < ((cols.extract 0 p.ell).map fun col => matMulTbl t.wCrt col
      (p.lambda - p.wGrind)).size
  · rw [getElem!_pos _ i hi, Array.getElem_map]
    exact lt_of_lt_of_le (matMulTbl_lt _ _ _) (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [getElem!_neg _ i hi]; exact Nat.two_pow_pos _

omit [Fact (Irreducible p.field.modulus)] in
/-- Masks of the form `W_TREE · r ⊕ W_GATE · g` are below `2^λ`. -/
theorem getElem!_map_mask_lt (f g : ℕ → ℕ) (t : Crt.Tables) (i : ℕ) :
    ((Array.range nMaskCount).map fun m => matMulTbl t.wTree (f m) p.lambda ^^^
      matMulTbl t.wGate (g m) p.lambda)[i]! < 2 ^ p.lambda := by
  by_cases hi : i < nMaskCount
  · rw [Assay.getElem!_map_range _ hi]
    exact Nat.xor_lt_two_pow (matMulTbl_lt _ _ _) (matMulTbl_lt _ _ _)
  · rw [getElem!_neg _ i (by simpa using hi)]; exact Nat.two_pow_pos _

omit [Fact (Irreducible p.field.modulus)] in
/-- `λ` is positive. -/
theorem lambda_pos : ∀ p ∈ allParamSets, 0 < p.lambda := by decide

omit [Fact (Irreducible p.field.modulus)] in
/-- The commitment's `u`: the first `ℓ` bits of tree `0`'s `u_0`. -/
theorem voleCommitG_u (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) :
    (p.voleCommitG t hi bavc sv gv).u = slice sv.1[0]! 0 p.ell := by
  unfold ParamSet.voleCommitG; rfl

omit [Fact (Irreducible p.field.modulus)] in
/-- The response's lifted masks have ten entries. -/
theorem size_voleResponseG_snd (t : Crt.Tables) (chall3 : ByteArray) (rows : Array ℕ)
    (cMult : ByteArray) (hk : Array ℕ) : (p.voleResponseG t chall3 rows cMult hk).2.size = 10 := by
  unfold ParamSet.voleResponseG; simp [nMaskCount]

omit [Fact (Irreducible p.field.modulus)] in
/-- The response's lifted rows have `ℓ` entries. -/
theorem size_voleResponseG_fst (t : Crt.Tables) (chall3 : ByteArray) (rows : Array ℕ)
    (cMult : ByteArray) (hk : Array ℕ) : (p.voleResponseG t chall3 rows cMult hk).1.size = p.ell :=
  size_liftColumns p t rows

omit [Fact (Irreducible p.field.modulus)] in
/-- The commitment's `ū` has ten entries. -/
theorem size_voleCommitG_uBar (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) : (p.voleCommitG t hi bavc sv gv).uBar.size = 10 := by
  unfold ParamSet.voleCommitG; simp [nMaskCount]

omit [Fact (Irreducible p.field.modulus)] in
/-- The commitment's `v̄` has ten entries. -/
theorem size_voleCommitG_vBar (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) : (p.voleCommitG t hi bavc sv gv).vBar.size = 10 := by
  unfold ParamSet.voleCommitG; simp [nMaskCount]

omit [Fact (Irreducible p.field.modulus)] in
/-- The commitment's lifted rows have `ℓ` entries. -/
theorem size_voleCommitG_vRows (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) : (p.voleCommitG t hi bavc sv gv).vRows.size = p.ell :=
  size_liftColumns p t sv.2

/-- **The verifier's `d` hash of an honest commitment is the prover's `ṽ`.** -/
theorem honest_dHash (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true)
    (hash5 : ByteArray → ByteArray) (hi : ByteArray) (bavc : Bavc) (iv : ByteArray)
    (sv : Array ℕ × Array ℕ) (Q : Array ℕ) (chall3 chall1 h : ByteArray)
    (hQ : p.RowsCorrelated chall3 (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c Q sv) :
    let vc := p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)
    let resp := p.voleResponseG t chall3 Q vc.cMult (p.keyValues hash5 t iv Q)
    let vr : VoleReconstruction :=
      ⟨matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda, h, resp.1, resp.2⟩
    let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
    p.verifierDHash chall1 vr (p.elemsBytes (p.voleHash chall1 (uBits ++ vc.uBar))) =
      p.elemsBytes (p.voleHash chall1 (vc.vRows ++ vc.vBar)) := by
  intro vc resp vr uBits
  have hcons := voleCommitG_consistent hp t hi bavc sv (p.gateValues hash5 t iv sv)
  have hD : slice (bitsOf chall3) 0 (p.lambda - p.wGrind) < 2 ^ (p.lambda - p.wGrind) := by
    unfold slice; exact Nat.mod_lt _ (by positivity)
  have hsize : ∀ rows : Array ℕ, (p.liftColumns t (columnsOf rows p.ellHat)).size = p.ell :=
    size_liftColumns p t
  have hqr : vr.qRows = p.liftColumns t (columnsOf Q p.ellHat) := rfl
  have hvr : vc.vRows = p.liftColumns t (columnsOf sv.2 p.ellHat) := rfl
  have hmsz : ∀ f : ℕ → ℕ, ((Array.range nMaskCount).map f).size = 10 := fun f => by
    simp [nMaskCount]
  unfold ParamSet.verifierDHash
  congr 1
  refine dHash_eq_vTilde hp chall1 (N := p.ell + 6) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show (resp.1 ++ resp.2).size = _
    rw [Array.size_append, size_voleResponseG_fst, size_voleResponseG_snd]
  · rw [Array.size_append, size_voleCommitG_vRows, size_voleCommitG_vBar]
  · rw [Array.size_append, size_voleCommitG_uBar]; simp [uBits]
  · intro i
    show (resp.1 ++ resp.2)[i]! < _
    rw [Assay.getElem!_append_eq]
    split_ifs
    · exact liftColumns_lt hp t _ i
    · unfold resp ParamSet.voleResponseG; exact getElem!_map_mask_lt _ _ t _
  · intro i
    rw [Assay.getElem!_append_eq]
    split_ifs
    · exact liftColumns_lt hp t _ i
    · unfold vc ParamSet.voleCommitG; exact getElem!_map_mask_lt _ _ t _
  · intro i
    rw [Assay.getElem!_append_eq]
    split_ifs with h1
    · have h1' : i < p.ell := by simpa [uBits] using h1
      simp only [uBits, Assay.getElem!_map_range _ h1']
      have hb : (if bit vc.u i then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
      have hl0 : 0 < p.lambda := lambda_pos p hp
      exact lt_of_le_of_lt hb (Nat.one_lt_two_pow (by omega))
    · by_cases hm : i - uBits.size < nMaskCount
      · rw [voleCommitG_uBar p t hi bavc sv _ hm]
        exact uBar_lt p hp htab hshape _ _ (by unfold slice; exact Nat.mod_lt _ (by positivity))
      · rw [getElem!_neg _ _ (by rw [size_voleCommitG_uBar]; exact hm)]; exact Nat.two_pow_pos _
  · intro i hi'
    have hus : uBits.size = p.ell := by simp [uBits]
    show p.field.elem (resp.1 ++ resp.2)[i]! = _
    rw [Assay.getElem!_append_eq, Assay.getElem!_append_eq, Assay.getElem!_append_eq,
      size_voleResponseG_fst, size_voleCommitG_vRows, hus]
    split_ifs with h1
    · simp only [uBits, Assay.getElem!_map_range _ h1]
      exact elem_liftColumns_rowsCorrelated p hp htab hcrt Q sv chall3 vc.c hQ
        hcons h1
    · exact elem_qBar p hp htab hcrt hbasis hshape hash5 hi bavc iv Q sv chall3 vc.c hQ
        hcons (m := i - p.ell) (by unfold nMaskCount; omega)

omit [Fact (Irreducible p.field.modulus)] in
/-- The ZK hash's outputs are below `2^λ` when its masks are. -/
theorem finalize_lt (hp : p ∈ allParamSets) (sd : ByteArray) (vs : List (Array ℕ))
    (x1 : Array ℕ) (hx : ∀ d : ℕ, x1[d]! < 2 ^ p.lambda) (d : ℕ) :
    (((p.zkHashInit sd).updateAll vs).finalize x1)[d]! < 2 ^ p.lambda := by
  have hF := field_wellFormed hp
  have hb := field_bits p
  have hfield := (ZkHash.updateAll_keys (p.zkHashInit sd) vs).1
  unfold ZkHash.finalize
  by_cases hd : d < 7
  · rw [Assay.getElem!_map_range _ hd, hfield]
    show _ < _
    refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ?_ ?_) (hx d) <;>
      (rw [← hb]; exact p.field.mul_lt hF _ _)
  · rw [getElem!_neg _ d (by simpa using hd)]; exact Nat.two_pow_pos _

omit [Fact (Irreducible p.field.modulus)] in
/-- The prover's coefficients are below `2^λ` when its masks are. -/
theorem proveOwf_lt (hp : p ∈ allParamSets) (witness : ByteArray) (tags uBar vBar : Array ℕ)
    (owfIn owfOut chall2 : ByteArray) (hu : ∀ i : ℕ, uBar[i]! < 2 ^ p.lambda)
    (hv : ∀ i : ℕ, vBar[i]! < 2 ^ p.lambda) (d : ℕ) :
    (p.proveOwf witness tags uBar vBar owfIn owfOut chall2)[d]! < 2 ^ p.lambda := by
  rw [p.proveOwf_eq]
  refine finalize_lt hp _ _ _ (fun j => ?_) d
  unfold ParamSet.maskCoefficients
  by_cases hj : j < 7
  · rw [Assay.getElem!_map_range _ hj]
    refine Nat.xor_lt_two_pow ?_ ?_ <;> split_ifs <;> first | exact hv _ | exact hu _ |
      exact Nat.two_pow_pos _
  · rw [getElem!_neg _ j (by simpa using hj)]; exact Nat.two_pow_pos _

omit [Fact (Irreducible p.field.modulus)] in
/-- The verifier's `ã_0` is below `2^λ`. -/
theorem verifyOwf_lt (hp : p ∈ allParamSets) (d : ByteArray) (qRows qBar : Array ℕ)
    (delta : ℕ) (owfIn owfOut chall2 a1toi : ByteArray) :
    p.verifyOwf d qRows qBar delta owfIn owfOut chall2 a1toi < 2 ^ p.lambda := by
  have hF := field_wellFormed hp
  have hb := field_bits p
  rw [p.verifyOwf_eq]
  refine foldl_xor_lt_of_mem _ (fun j _ => by rw [← hb]; exact p.field.mul_lt hF _ _)
    (finalize_lt hp _ _ _ (fun j => ?_) 0)
  rw [Assay.getElem!_append_eq]
  split_ifs with hj
  · have : j = 0 := by simpa using hj
    subst this
    rw [getElem!_pos _ 0 (by simp)]
    exact foldl_xor_lt_of_mem _ (fun j _ => by rw [← hb]; exact p.field.mul_lt hF _ _)
      (Nat.two_pow_pos _)
  · by_cases hj' : j - 1 < 6
    · rw [getElem!_pos _ _ (by simpa using hj')]; simp
    · rw [getElem!_neg _ _ (by simpa using hj')]; exact Nat.two_pow_pos _

/-- **The verifier's `ã_0` of an honest signature is the prover's `a_0`**: for the extended
witness of an accepted key and an honest commitment, at every `chall_2`. -/
theorem honest_a0 (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true)
    (hash5 : ByteArray → ByteArray) (hi : ByteArray) (bavc : Bavc) (iv : ByteArray)
    (sv : Array ℕ × Array ℕ) (Q : Array ℕ) (chall3 : ByteArray) (c2 : p.ChallengeRest)
    (hQ : p.RowsCorrelated chall3 (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c Q sv)
    {key owfIn : ByteArray} (hkey : key.size = p.lambda / 8) (hx : owfIn.size = p.owfInputBytes)
    (hacc : keyAccepted key = true) :
    let vc := p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)
    let resp := p.voleResponseG t chall3 Q vc.cMult (p.keyValues hash5 t iv Q)
    let witness := p.extendWitness key owfIn
    let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
    let a := p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn (owf p key owfIn) c2.1
    p.verifyOwf d resp.1 resp.2
        (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda)
        owfIn (owf p key owfIn) c2.1 (p.elemsBytes (a.extract 1 7)) = a[0]! := by
  intro vc resp witness d a
  have hF := field_wellFormed hp
  have hb := field_bits p
  have hl := eight_mul_ell_div hp
  have hcons := voleCommitG_consistent hp t hi bavc sv (p.gateValues hash5 t iv sv)
  have hws : 8 * witness.data.size = p.ell :=
    (ParamSet.owfConstraints_extendWitness hp hkey hx hacc).1
  have hwit : witness.size = p.ell / 8 := by
    show witness.data.size = _; omega
  have hD : slice (bitsOf chall3) 0 (p.lambda - p.wGrind) < 2 ^ (p.lambda - p.wGrind) := by
    unfold slice; exact Nat.mod_lt _ (by positivity)
  have hu : ∀ i : ℕ, vc.uBar[i]! < 2 ^ p.lambda := fun i => by
    by_cases hm : i < nMaskCount
    · rw [voleCommitG_uBar p t hi bavc sv _ hm]
      exact uBar_lt p hp htab hshape _ _ (by unfold slice; exact Nat.mod_lt _ (by positivity))
    · rw [getElem!_neg _ _ (by rw [size_voleCommitG_uBar]; exact hm)]; exact Nat.two_pow_pos _
  have hv : ∀ i : ℕ, vc.vBar[i]! < 2 ^ p.lambda := fun i => by
    unfold vc ParamSet.voleCommitG; exact getElem!_map_mask_lt _ _ t _
  have hasz : a.size = 7 := by
    show (p.proveOwf _ _ _ _ _ _ _).size = 7
    rw [p.proveOwf_eq]; simp [ZkHash.finalize]
  have hdsz : d.data.size = p.ell / 8 := size_toLE _ _
  have hvw : ∀ x : ByteArray, x.data.size = p.ell / 8 → ∀ rows : Array ℕ, rows.size = p.ell →
      ((Wires.ofBytes x).val.extract 0 p.ell).size = p.ell ∧
        (rows.extract 0 p.ell).size = p.ell ∧
        ∀ i : ℕ, ((Wires.ofBytes x).val.extract 0 p.ell)[i]! ≤ 1 := by
    intro x hxs rows hr
    refine ⟨by simp [val_ofBytes, size_bytesBits, hxs]; omega, by simp [hr], fun i => ?_⟩
    rw [val_ofBytes, Assay.getElem!_extract_eq]
    split_ifs
    · rw [getElem!_bytesBits_eq]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    · exact Nat.zero_le _
  obtain ⟨hvv, hvt, hvb⟩ := hvw d hdsz resp.1 (size_voleResponseG_fst t _ _ _ _)
  obtain ⟨hpv, hpt, hpb⟩ := hvw witness hwit vc.vRows (size_voleCommitG_vRows t _ _ _ _)
  apply BinaryField.elem_inj _ hF
  · rw [hb]; exact verifyOwf_lt hp _ _ _ _ _ _ _ _
  · rw [hb]; exact proveOwf_lt hp _ _ _ _ _ _ _ hu hv 0
  refine elem_verifyOwf_eq_proveOwf hp c2 d witness resp.1 vc.vRows resp.2 vc.uBar vc.vBar _ owfIn
    (owf p key owfIn) _ hvv hvt hvb hpv hpt hpb ?_ ?_ ?_ ?_
  · intro i
    have := honest_wireKeys hp htab hcrt Q sv chall3 vc.c witness hwit hQ hcons i
    have hu0 : vc.u = slice sv.1[0]! 0 p.ell := voleCommitG_u t hi bavc sv _
    have hd : d = bytesOf (bitsOf witness ^^^ slice sv.1[0]! 0 p.ell) (p.ell / 8) := by
      show bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8) = _; rw [hu0]
    rw [hd]
    exact this
  · intro i hi6
    exact elem_qBar p hp htab hcrt hbasis hshape hash5 hi bavc iv Q sv chall3 vc.c hQ
      hcons (m := i) (by unfold nMaskCount; omega)
  · exact satisfies_signatureConstraints hp hkey hx hacc vc.vRows
  · intro i hi6
    have hlt : (a.extract 1 7)[i]'(by simp [hasz]; omega) < 2 ^ p.lambda := by
      rw [Array.getElem_extract]
      have := proveOwf_lt hp witness vc.vRows vc.uBar vc.vBar owfIn (owf p key owfIn) c2.1 hu hv (1 + i)
      rwa [getElem!_pos _ _ (by rw [hasz]; omega)] at this
    rw [elemAt_elemsBytes hp _ (by simp [hasz]; omega) hlt, Array.getElem_extract,
      getElem!_pos a (i + 1) (by rw [hasz]; omega)]
    simp only [Nat.add_comm 1 i]

end FAEST

end
