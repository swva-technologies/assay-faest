/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.MaskShift

/-!
# How the masks enter the signature

The witness swap moves the masks `ū` and must leave `ũ` and `ã_1, …, ã_6` unchanged. Two
facts make the masks free to move: the VOLE hash is linear, so inputs whose difference it sends
to zero hash alike (`voleHash_eq_of_hashF_sub`), so its last four inputs can undo any change of
the others (`exists_voleHash_tail_shift`), and the masks enter the prover's `ã` only when
its ZK hash is finalized (`exists_proveOwf_eq_finalize`, `proveOwf_getElem`), so moving the
masks by the triangular solve `maskDelta` keeps `ã_1, …, ã_6` (`coeff_maskDelta`). The mask tags follow the masks: two provers whose rows are correlated with
the same verifier rows, and who give it the same response, have tags differing by
`(ū_m ⊕ ū'_m) · Δ` (`vBar_of_same_response`). `c_mult` stays when the gate hashes absorb
`F · δ_m` (`voleCommitG_cMult_shift`).
-/

@[expose] public section

namespace FAEST

open Finset Assay


/-- **Inputs whose difference the hash sends to zero hash alike**: two input arrays of
`N + 4` values below `2^λ` whose difference in `F_{2^λ}` has zero `polyHash`. -/
theorem voleHash_eq_of_hashF_sub {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (sd : ByteArray) {xs xs' : Array ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hs : xs.size = N + 4) (hs' : xs'.size = N + 4)
    (hlt : ∀ i : ℕ, xs[i]! < 2 ^ p.lambda) (hlt' : ∀ i : ℕ, xs'[i]! < 2 ^ p.lambda)
    (h : ∀ r : Fin 4, Vole.hashF (Vole.polyHash (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
      (p.voleHashKey sd)) (fun i : Fin (N + 4) => p.field.elem xs'[(i : ℕ)]! -
        p.field.elem xs[(i : ℕ)]!) r = 0) (r : Fin 4) :
    (p.voleHash sd xs')[(r : ℕ)]! = (p.voleHash sd xs)[(r : ℕ)]! := by
  -- Read both in the field; the hash is linear.
  have hF := field_wellFormed hp
  have hb := field_bits p
  refine BinaryField.elem_inj _ hF (by rw [hb]; exact voleHash_lt hp _ _ hlt' _)
    (by rw [hb]; exact voleHash_lt hp _ _ hlt _) ?_
  rw [elem_voleHash hp sd hN hs', elem_voleHash hp sd hN hs, ← sub_eq_zero]
  have := congrFun (Assay.Vole.hashF_sub (Vole.polyHash (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
      (p.voleHashKey sd)) (fun i : Fin (N + 4) => p.field.elem xs'[(i : ℕ)]!)
      (fun i : Fin (N + 4) => p.field.elem xs[(i : ℕ)]!)) r
  rw [Pi.sub_apply] at this
  rw [← this]
  exact h r

/-- A field element is the image of a number below `2^λ`. -/
theorem exists_elem_eq {p : ParamSet} (hp : p ∈ allParamSets) (y : AdjoinRoot p.field.modulus) :
    ∃ c < 2 ^ p.lambda, p.field.elem c = y := by
  obtain ⟨⟨c, hc⟩, h⟩ := (BinaryField.elem_bijective _ (field_wellFormed hp)).2 y
  exact ⟨c, by rw [← field_bits p]; exact hc, h⟩


/-- The prover's ZK hash state does not read the masks: `proveOwf` is one state finalized with
the masks' combination `x1`. -/
theorem exists_proveOwf_eq_finalize (p : ParamSet) (witness : ByteArray) (tags : Array ℕ)
    (owfIn owfOut chall2 : ByteArray) : ∃ z : ZkHash, ∀ uBar vBar : Array ℕ,
      p.proveOwf witness tags uBar vBar owfIn owfOut chall2 = z.finalize ((Array.range 7).map
        fun j => (if j < 6 then vBar[j]! else 0) ^^^ (if j ≥ 1 then uBar[j - 1]! else 0)) :=
  ⟨_, fun _ _ => rfl⟩

/-- **The masks enter the prover's `ã` only at the end**: coefficient `d` is the unmasked one
plus `v̄_d` (for `d < 6`) and `ū_{d-1}` (for `d ≥ 1`). -/
theorem proveOwf_getElem (p : ParamSet) (witness : ByteArray) (tags uBar vBar : Array ℕ)
    (owfIn owfOut chall2 : ByteArray) {d : ℕ} (hd : d < 7) :
    (p.proveOwf witness tags uBar vBar owfIn owfOut chall2)[d]! =
      (p.proveOwf witness tags #[] #[] owfIn owfOut chall2)[d]! ^^^
        ((if d < 6 then vBar[d]! else 0) ^^^ (if d ≥ 1 then uBar[d - 1]! else 0)) := by
  obtain ⟨z, hz⟩ := exists_proveOwf_eq_finalize p witness tags owfIn owfOut chall2
  rw [hz, hz]
  unfold ZkHash.finalize
  rw [Assay.getElem!_map_range _ hd, Assay.getElem!_map_range _ hd, Assay.getElem!_map_range _ hd, Assay.getElem!_map_range _ hd]
  simp [Nat.xor_assoc]

/-- The mask shifts that keep `ã_1, …, ã_6` when the unmasked coefficients move from `Z` to
`Z'`, solved from the top: `δ_5 = Z_6 ⊕ Z'_6`, and `δ_{m-1} = Z_m ⊕ Z'_m ⊕ δ_m · Δ`. Entry `k`
is `δ_{5-k}`. -/
def maskSolve (F : BinaryField) (Z Z' : ℕ → ℕ) (D : ℕ) : ℕ → ℕ
  | 0 => Z 6 ^^^ Z' 6
  | k + 1 => Z (5 - k) ^^^ Z' (5 - k) ^^^ F.mul (maskSolve F Z Z' D k) D

/-- The shift of mask `m < 6`. -/
def maskDelta (F : BinaryField) (Z Z' : ℕ → ℕ) (D : ℕ) (m : ℕ) : ℕ := maskSolve F Z Z' D (5 - m)

/-- **The triangular solve**: with the masks `ū_m` moved by `δ_m` and their tags `v̄_m` by
`δ_m · Δ` (`m < 6`), coefficient `d ∈ [1, 6]` of the moved prover is the original's. -/
theorem coeff_maskDelta (F : BinaryField) (Z Z' : ℕ → ℕ) (D : ℕ) (uBar uBar' vBar vBar' : ℕ → ℕ)
    (hu : ∀ m < 6, uBar' m = uBar m ^^^ maskDelta F Z Z' D m)
    (hv : ∀ m < 6, vBar' m = vBar m ^^^ F.mul (maskDelta F Z Z' D m) D)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : d < 7) :
    Z' d ^^^ ((if d < 6 then vBar' d else 0) ^^^ uBar' (d - 1)) =
      Z d ^^^ ((if d < 6 then vBar d else 0) ^^^ uBar (d - 1)) := by
  rw [hu (d - 1) (by omega)]
  by_cases h6 : d < 6
  · simp only [h6, ↓reduceIte]
    rw [hv d h6]
    have : maskDelta F Z Z' D (d - 1) = Z d ^^^ Z' d ^^^ F.mul (maskDelta F Z Z' D d) D := by
      unfold maskDelta
      rw [show 5 - (d - 1) = (5 - d) + 1 by omega, maskSolve, show 5 - (5 - d) = d by omega]
    rw [this]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (Z d).testBit i <;> cases (Z' d).testBit i <;> cases (vBar d).testBit i <;>
      cases (uBar (d - 1)).testBit i <;> cases (F.mul (maskDelta F Z Z' D d) D).testBit i <;> rfl
  · obtain rfl : d = 6 := by omega
    simp only [h6, ↓reduceIte]
    have : maskDelta F Z Z' D 5 = Z 6 ^^^ Z' 6 := rfl
    rw [show 6 - 1 = 5 from rfl, this]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.zero_testBit]
    cases (Z 6).testBit i <;> cases (Z' 6).testBit i <;> cases (uBar 5).testBit i <;> rfl


/-- The prover's mask tags `v̄_m` are below `2^λ`. -/
theorem vBar_lt (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) {m : ℕ} (hm : m < nMaskCount) :
    (p.voleCommitG t hi bavc sv gv).vBar[m]! < 2 ^ p.lambda := by
  rw [voleCommitG_vBar p t hi bavc sv gv hm]
  exact Nat.xor_lt_two_pow (matMulTbl_lt _ _ _) (matMulTbl_lt _ _ _)

/-- **Two provers, one verifier: the mask tags.** Two commitments whose rows are correlated with
the same verifier rows, with the same `c_mult` and the same verifier gate hashes, have mask tags
differing by `(ū_m ⊕ ū'_m) · Δ`. -/
theorem vBar_of_same_response (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true)
    (hash5 hash5' : ByteArray → ByteArray) (hi hi' : ByteArray) (bavc bavc' : Bavc)
    (iv : ByteArray) (Q : Array ℕ) (sv sv' : Array ℕ × Array ℕ) (chall3 c : ByteArray)
    (hQ : p.RowsCorrelated chall3 c Q sv) (hQ' : p.RowsCorrelated chall3 c Q sv')
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      (sv.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv.1[0]!.testBit x)
    (hcons' : ∀ i < p.tau, ∀ x < p.ell,
      (sv'.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv'.1[0]!.testBit x)
    (hcMult : (p.voleCommitG t hi' bavc' sv' (p.gateValues hash5' t iv sv')).cMult =
      (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).cMult)
    (hkey : p.keyValues hash5' t iv Q = p.keyValues hash5 t iv Q) {m : ℕ} (hm : m < nMaskCount) :
    (p.voleCommitG t hi' bavc' sv' (p.gateValues hash5' t iv sv')).vBar[m]! =
      (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).vBar[m]! ^^^
        p.field.mul ((p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).uBar[m]! ^^^
          (p.voleCommitG t hi' bavc' sv' (p.gateValues hash5' t iv sv')).uBar[m]!)
          (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) := by
  -- Both tags plus their masks times `Δ` are the same verifier response; read in the field.
  have hF := field_wellFormed hp
  have hb := field_bits p
  have h1 := elem_qBar p hp htab hcrt hbasis hshape hash5 hi bavc iv Q sv chall3 c hQ hcons hm
  have h2 := elem_qBar p hp htab hcrt hbasis hshape hash5' hi' bavc' iv Q sv' chall3 c hQ' hcons' hm
  simp only at h1 h2
  rw [hcMult, hkey, h1] at h2
  have hu : ∀ (hi : ByteArray) (bavc : Bavc) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)),
      (p.voleCommitG t hi bavc sv gv).uBar[m]! < 2 ^ p.lambda := fun hi bavc sv gv => by
    rw [voleCommitG_uBar p t hi bavc sv gv hm]
    exact uBar_lt p hp htab hshape _ _ (by unfold slice; exact Nat.mod_lt _ (by positivity))
  have hl : p.field.mul ((p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).uBar[m]! ^^^
      (p.voleCommitG t hi' bavc' sv' (p.gateValues hash5' t iv sv')).uBar[m]!)
      (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) <
        2 ^ p.field.bits := p.field.mul_lt hF _ _
  rw [hb] at hl
  refine BinaryField.elem_inj _ hF (by rw [hb]; exact vBar_lt p t _ _ _ _ hm)
    (by rw [hb]; exact Nat.xor_lt_two_pow (vBar_lt p t _ _ _ _ hm) hl) ?_
  rw [BinaryField.elem_xor, BinaryField.elem_mul _ hF, BinaryField.elem_xor]
  have hz : p.field.elem (p.voleCommitG t hi' bavc' sv' (p.gateValues hash5' t iv sv')).uBar[m]! +
      p.field.elem (p.voleCommitG t hi' bavc' sv' (p.gateValues hash5' t iv sv')).uBar[m]! = 0 := by
    rw [← BinaryField.elem_xor, Nat.xor_self, BinaryField.elem_zero]
  linear_combination -h2 - hz *
    p.field.elem (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda)


/-- `c_mult` as the masks `F · ū_m ⊕ (gate bits)` written one after the other. -/
theorem voleCommitG_cMult_eq (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) :
    (p.voleCommitG t hi bavc sv gv).cMult = ((Array.range nMaskCount).map fun m =>
      matMulTbl t.f (p.voleCommitG t hi bavc sv gv).uBar[m]! p.nMult ^^^
        bitMask p.nMult fun e => bit (gv[e]!.1 ^^^ gv[e]!.2) m).foldl
      (fun acc x => acc ++ bytesOf x ((p.nMult + 7) / 8)) ByteArray.empty := by
  unfold ParamSet.voleCommitG
  rfl

/-- **`c_mult` is unchanged** when each mask `ū_m` moves by `δ_m` and bit `m` of each gate's
hash difference by bit `e` of `F · δ_m`. -/
theorem voleCommitG_cMult_shift (p : ParamSet) (t : Crt.Tables) (hi hi' : ByteArray)
    (bavc bavc' : Bavc) (sv sv' : Array ℕ × Array ℕ) (gv gv' : Array (ℕ × ℕ)) (δ : ℕ → ℕ)
    (hu : ∀ m < nMaskCount, (p.voleCommitG t hi' bavc' sv' gv').uBar[m]! =
      (p.voleCommitG t hi bavc sv gv).uBar[m]! ^^^ δ m)
    (hg : ∀ m < nMaskCount, ∀ e < p.nMult, bit (gv'[e]!.1 ^^^ gv'[e]!.2) m =
      (bit (gv[e]!.1 ^^^ gv[e]!.2) m ^^ (matMulTbl t.f (δ m) p.nMult).testBit e)) :
    (p.voleCommitG t hi' bavc' sv' gv').cMult = (p.voleCommitG t hi bavc sv gv).cMult := by
  rw [voleCommitG_cMult_eq p t hi' bavc' sv' gv', voleCommitG_cMult_eq p t hi bavc sv gv]
  generalize hA : (p.voleCommitG t hi' bavc' sv' gv').uBar = A at hu
  generalize hB : (p.voleCommitG t hi bavc sv gv).uBar = B at hu
  suffices h : ((Array.range nMaskCount).map fun m => matMulTbl t.f A[m]! p.nMult ^^^
      bitMask p.nMult fun e => bit (gv'[e]!.1 ^^^ gv'[e]!.2) m) =
      ((Array.range nMaskCount).map fun m => matMulTbl t.f B[m]! p.nMult ^^^
        bitMask p.nMult fun e => bit (gv[e]!.1 ^^^ gv[e]!.2) m) by rw [h]
  refine Array.ext (by simp only [Array.size_map, Array.size_range]) fun m h1 _ => ?_
  have hm : m < nMaskCount := by simpa using h1
  simp only [Array.getElem_map, Array.getElem_range]
  rw [hu m hm, matMulTbl_xor]
  apply Nat.eq_of_testBit_eq; intro e
  simp only [Nat.testBit_xor, testBit_bitMask]
  by_cases he : e < p.nMult
  · rw [hg m hm e he]
    simp only [he, decide_true, Bool.true_and]
    cases (matMulTbl t.f B[m]! p.nMult).testBit e <;>
      cases (matMulTbl t.f (δ m) p.nMult).testBit e <;> cases bit (gv[e]!.1 ^^^ gv[e]!.2) m <;> rfl
  · have : (matMulTbl t.f (δ m) p.nMult).testBit e = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (matMulTbl_lt _ _ _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [he, this]


/-- **Fixing the VOLE hash with its last four inputs**: for inputs `xs` and new first `N`
inputs `xs'`, some shifts `δ_r < 2^λ` of the last four inputs make the hash of the new inputs
the old hash. -/
theorem exists_voleHash_tail_shift {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (sd : ByteArray) (xs xs' : Array ℕ) {N : ℕ} :
    ∃ δ : ℕ → ℕ, (∀ r, δ r < 2 ^ p.lambda) ∧ ∀ xs'' : Array ℕ, 1 ≤ N → xs.size = N + 4 →
      xs''.size = N + 4 → (∀ i : ℕ, xs[i]! < 2 ^ p.lambda) → (∀ i : ℕ, xs''[i]! < 2 ^ p.lambda) →
      (∀ i < N, xs''[i]! = xs'[i]!) → (∀ r < 4, xs''[N + r]! = xs[N + r]! ^^^ δ r) →
      ∀ r < 4, (p.voleHash sd xs'')[r]! = (p.voleHash sd xs)[r]! := by
  -- The shifts cancel the polynomial part of the hash of the difference; in characteristic two
  -- a value plus itself vanishes.
  let e : Fin (N + 4) → AdjoinRoot p.field.modulus := fun i =>
    p.field.elem xs'[(i : ℕ)]! - p.field.elem xs[(i : ℕ)]!
  let k := p.voleHashKey sd
  have hy : ∀ r : ℕ, ∃ c < 2 ^ p.lambda, p.field.elem c =
      (if h : r < 4 then k.1 ⟨r, h⟩ * Vole.hornerValue e k.2.1 + Vole.hornerValue e (k.2.2 ⟨r, h⟩)
        else 0) := fun r => exists_elem_eq hp _
  choose δ hδ hδe using hy
  refine ⟨δ, hδ, fun xs'' hN hs hs'' hlt hlt'' hfirst hlast r hr => ?_⟩
  refine voleHash_eq_of_hashF_sub hp sd hN hs hs'' hlt hlt'' (fun r' => ?_) ⟨r, hr⟩
  rw [Vole.hashF_polyHash]
  have hh : ∀ t, Vole.hornerValue (fun i : Fin (N + 4) => p.field.elem xs''[(i : ℕ)]! -
      p.field.elem xs[(i : ℕ)]!) t = Vole.hornerValue e t := fun t => by
    unfold Vole.hornerValue
    refine sum_congr rfl fun i _ => ?_
    simp only [e, Fin.val_castAdd, hfirst i i.2]
  have hz : ∀ a : AdjoinRoot p.field.modulus, a + a = 0 := fun a => by
    obtain ⟨c, -, rfl⟩ := exists_elem_eq hp a
    rw [← BinaryField.elem_xor, Nat.xor_self, BinaryField.elem_zero]
  rw [hh, hh]
  simp only [Fin.val_natAdd]
  rw [hlast r' r'.2, BinaryField.elem_xor, add_sub_cancel_left, hδe r']
  simp only [r'.2, ↓reduceDIte]
  exact hz _


end FAEST
