/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.VerifierA0
public import FAEST.GateShift

/-!
# The witness swap at given challenges

The simulator signs with the zero witness `w0` and must reproduce what the real signer shows the
verifier. Fix the challenges `chall_1`, `chall_2`, `chall_3`. The swap moves each tree's hidden
leaf expansion by `maskShift ρ i ⊕ L`, with `L = w ⊕ w0` on the first `ℓ` bits and the masks'
CRT shifts `ρ` above them; it moves the masks' high bits by `η` (`hiShift`, `slice_hiShift`), and
answers each gate's derived point by the original answer moved by `S e` (`h5Override`).
`a0Phase_swapped` proves that the swapped prover shows the same corrections, `d`, `c_mult`, `ũ`,
`ṽ`, `ã_1, …, ã_6` and `ã_0` as the real one, provided the masks' shifts `δ` solve the
triangular system (`maskDelta`) and fix the VOLE hash, and `u'` stays nonzero.

The shifts exist and read only the unmasked coefficients, the challenges and `L`
(`swapDelta`, `swapDelta_spec`, `maskPreimage_spec`), so they are the same before and after the
mask part of the swap.
-/

@[expose] public section

namespace FAEST

open Finset Assay

variable (p : ParamSet)

/-- The masks' high bits with mask `m`'s `w_grind` bits moved by `η m`. -/
def ParamSet.hiShift (hi : ByteArray) (η : ℕ → ℕ) : ByteArray :=
  bytesOf (bitsOf hi ^^^ bitBlocks (fun _ => p.wGrind) η nMaskCount) p.hiBytes

/-- Mask `m`'s high bits after `hiShift` move by `η m`. -/
theorem ParamSet.slice_hiShift {hi : ByteArray} (hhi : hi.size = p.hiBytes) (η : ℕ → ℕ)
    (hη : ∀ m < nMaskCount, η m < 2 ^ p.wGrind) {m : ℕ} (hm : m < nMaskCount) :
    slice (bitsOf (p.hiShift hi η)) (m * p.wGrind) p.wGrind =
      slice (bitsOf hi) (m * p.wGrind) p.wGrind ^^^ η m := by
  have hb : bitBlocks (fun _ => p.wGrind) η nMaskCount < 2 ^ (8 * p.hiBytes) := by
    refine lt_of_lt_of_le (bitBlocks_lt hη) (Nat.pow_le_pow_right (by omega) ?_)
    simp only [bitBlockOff, sum_const, card_range, smul_eq_mul, ParamSet.hiBytes]
    omega
  have hh : Assay.ofLE hi < 2 ^ (8 * p.hiBytes) := by
    have := Assay.ofLE_lt hi; rwa [hhi] at this
  unfold ParamSet.hiShift
  simp only [bitsOf, bytesOf]
  rw [Assay.ofLE_toLE (Nat.xor_lt_two_pow hh hb), slice_xor]
  congr 1
  have := slice_bitBlocks (w := fun _ => p.wGrind) hη hm
  simpa [bitBlockOff, mul_comm] using this


/-- The left points of the gates are below `2^λ`. -/
theorem ParamSet.gateLeft_lt (p : ParamSet) (t : Crt.Tables) (rows : Array ℕ) (e : ℕ) :
    p.gateLeft t rows e < 2 ^ p.lambda := by
  unfold ParamSet.gateLeft
  have h : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ p.lambda →
      l.foldl (fun acc r => if r < p.lambda - p.wGrind then
        acc ^^^ slice rows[r]! 0 p.lambda else acc) acc < 2 ^ p.lambda := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih =>
      intro acc hacc
      refine ih _ ?_
      dsimp only
      split_ifs
      · exact Nat.xor_lt_two_pow hacc (by unfold slice; exact Nat.mod_lt _ (by positivity))
      · exact hacc
  exact h _ 0 (by positivity)

/-- `u'`, the first `λ` bits of `u`, is below `2^λ`. -/
theorem ParamSet.uLam_lt (p : ParamSet) (sv : Array ℕ × Array ℕ) :
    p.uLam sv < 2 ^ p.lambda := by
  unfold ParamSet.uLam slice; exact Nat.mod_lt _ (by positivity)

/-- Fewer than `2^32` gates in every parameter set. -/
theorem nMult_le_two_pow : ∀ p ∈ allParamSets, p.nMult ≤ 2 ^ 32 := by decide

variable (t : Crt.Tables)

/-- **The swap at given challenges.** The real prover (witness `w`, leaf expansions `r`, masks'
high bits `hi`, table `g`) and the swapped one (witness `w0`; each tree's hidden expansion moved
by `maskShift ρ i ⊕ L` with `L = w ⊕ w0`; high bits moved by `η`; each gate's other point
answered with its XOR moved by `S e`) give the same challenge-phase pieces at `chall_1`,
`chall_2`, when the mask shifts `δ = W_CRT · ρ ⊕ η · M_tree` solve the triangular system
(`maskDelta`) and fix the VOLE hash, and `S e` carries bit `e` of `F · δ_m`. -/
theorem ParamSet.a0Phase_swapped (hp : p ∈ allParamSets) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) (g : p.H5In → H5Out)
    (w w0 owfIn owfOut mu ivPre hi iv : ByteArray) (hiv : iv.size = ivBytes)
    (hhi : hi.size = p.hiBytes) (hw : w.size = p.ell / 8) (hw0 : w0.size = p.ell / 8)
    (bavc : Bavc) (r : ℕ → Array ℕ) (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i)
    (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (ρ η δ S : ℕ → ℕ)
    (hρ : ∀ m < nMaskCount, ρ m < 2 ^ (p.lambda - p.wGrind))
    (hη : ∀ m < nMaskCount, η m < 2 ^ p.wGrind)
    (hδ : ∀ m < nMaskCount, matMulTbl t.wCrt (ρ m) p.lambda ^^^ Crt.pmul (η m) t.mTree = δ m)
    (hS : ∀ e, S e = bitMask nMaskCount fun m => (matMulTbl t.f (δ m) p.nMult).testBit e) :
    let chall3 := (gr.map Prod.fst).getD ByteArray.empty
    let L := bitsOf w ^^^ bitsOf w0
    let shift := fun (x : ℕ → ℕ) (i : ℕ) =>
      (r i).setIfInBounds (p.decodeChallenge chall3)[i]!
      ((r i)[(p.decodeChallenge chall3)[i]!]! ^^^ x i)
    let sv := p.smallVolesOf r
    let sv' := p.smallVolesOf (shift fun i => p.maskShift ρ i ^^^ L)
    let svL := p.smallVolesOf (shift fun _ => L)
    let vc := p.voleCommitG t hi bavc sv (p.gateValues (p.hash5Of g) t iv sv)
    let Q := p.qRowsOf chall3 vc.c sv
    let g' := p.h5Override g iv (fun e => p.gateKey t chall3 sv e ^^^ p.uLam sv') (fun e =>
      ⟨bytesOf (bitsOf (g ⟨p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv),
        p.size_h5Point hiv e _⟩).1 ^^^ S e) 2, by simp [bytesOf, Assay.size_toLE]⟩)
    let hi' := p.hiShift hi η
    let D := matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda
    let Z := fun d => (p.proveOwf w vc.vRows #[] #[] owfIn owfOut c2.1)[d]!
    let Z' := fun d => (p.proveOwf w0 (p.liftColumns t (columnsOf svL.2 p.ellHat)) #[] #[] owfIn
      owfOut c2.1)[d]!
    let kv := p.keyValues (p.hash5Of g) t iv Q
    let X := p.a0Phase t w owfIn owfOut mu ivPre hi bavc sv (p.gateValues (p.hash5Of g) t iv sv)
      kv gr
    let X' := p.a0Phase t w0 owfIn owfOut mu ivPre hi' bavc sv'
      (p.gateValues (p.hash5Of g') t iv sv') kv gr
    p.uLam sv' ≠ 0 →
    (∀ m < 6, δ m = maskDelta p.field Z Z' D m) →
    p.voleHash c1.1 (((Array.range p.ell).map fun i => if bit (vc.u ^^^ L) i then 1 else 0) ++
        (Array.range nMaskCount).map fun m => vc.uBar[m]! ^^^ δ m) =
      p.voleHash c1.1 (((Array.range p.ell).map fun i => if bit vc.u i then 1 else 0) ++
        vc.uBar) →
    X'.1 = X.1 ∧ X'.2.1 c1 = X.2.1 c1 ∧ X'.2.2.1 c1 c2 = X.2.2.1 c1 c2 ∧
      X'.2.2.2 c1 c2 = X.2.2.2 c1 c2 := by
  intro chall3 L shift sv sv' svL vc Q g' hi' D Z Z' kv X X' hne hδa hδu
  have : Fact (Irreducible p.field.modulus) := ⟨irreducible_field hp⟩
  have hl := eight_mul_ell_div hp
  have hL : L < 2 ^ p.ell := by
    have h1 := Assay.ofLE_lt w; have h2 := Assay.ofLE_lt w0
    rw [hw, hl] at h1; rw [hw0, hl] at h2
    exact Nat.xor_lt_two_pow h1 h2
  have htau : 0 < p.tau := (tau_pos_two_le_leaves p hp).1
  -- The small VOLEs before and after the shifts.
  obtain ⟨hs0, -, -⟩ := smallVolesOf_spec p r hr
  obtain ⟨hs', hu', hv'⟩ := smallVolesOf_shift p chall3 r hr fun i => p.maskShift ρ i ^^^ L
  obtain ⟨hsL, -, hvL⟩ := smallVolesOf_shift p chall3 r hr fun _ => L
  have hus : ∀ i < p.tau, sv'.1[i]! = sv.1[i]! ^^^ p.maskShift ρ i ^^^ L := fun i hi => by
    rw [hu' i hi, Nat.xor_assoc]
  -- The rows: the verifier's, from the real prover, and the swapped prover's correlation.
  have hQ : p.RowsCorrelated chall3 vc.c Q sv := rowsCorrelated_qRowsOf p chall3 vc.c sv hs0
  have hQ' : p.RowsCorrelated chall3 vc.c Q sv' :=
    rowsCorrelated_smallVolesOf_shift r hr hQ _
  have hcons := voleCommitG_consistent hp t hi bavc sv (p.gateValues (p.hash5Of g) t iv sv)
  -- The corrections are unchanged, so the swapped prover is consistent with them too.
  have hc : (p.voleCommitG t hi' bavc sv' (p.gateValues (p.hash5Of g') t iv sv')).c = vc.c :=
    voleCommitG_c_shift p t hi hi' bavc bavc sv sv' _ _ ρ L hus hL htau
  have hcons' : ∀ i < p.tau, ∀ x < p.ell,
      (sv'.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (vc.c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv'.1[0]!.testBit x := by
    have := voleCommitG_consistent hp t hi' bavc sv' (p.gateValues (p.hash5Of g') t iv sv')
    rwa [hc] at this
  -- Both provers' verifier points are the verifier's.
  have hkeyQ : ∀ (sv0 : Array ℕ × Array ℕ), p.RowsCorrelated chall3 vc.c Q sv0 →
      (∀ i < p.tau, ∀ x < p.ell, (sv0.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (vc.c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv0.1[0]!.testBit x) → ∀ e, p.gateKey t chall3 sv0 e = p.gateLeft t Q e :=
    fun sv0 h0 hc0 e => by
      rw [gateLeft_verifierRows p hp t Q sv0 chall3 vc.c h0 hc0 e]
      unfold ParamSet.gateKey
      split <;> simp_all
  have hgk : ∀ e < p.nMult, p.gateKey t chall3 sv' e = p.gateKey t chall3 sv e := fun e _ => by
    rw [hkeyQ sv' hQ' hcons' e, hkeyQ sv hQ hcons e]
  have hlam := eight_mul_lambda_div hp
  have hR : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)) := fun e _ => by
    rw [hlam, hkeyQ sv hQ hcons e]; exact p.gateLeft_lt t Q e
  have hS16 : ∀ e, S e < 2 ^ 16 := fun e => by
    rw [hS e]; exact lt_of_lt_of_le (bitMask_lt _ _) (by decide)
  obtain ⟨hrev, hxor⟩ := p.gateValues_h5Override t g hiv chall3 sv sv' S hS16
    (nMult_le_two_pow p hp) hgk hR (by rw [hlam]; exact p.uLam_lt sv') hne
  -- The verifier's gate hashes are unchanged.
  have hkey : p.keyValues (p.hash5Of g') t iv Q = p.keyValues (p.hash5Of g) t iv Q := by
    unfold ParamSet.keyValues
    refine Array.ext (by simp) fun e h1 _ => ?_
    have he : e < p.nMult := by simpa using h1
    simp only [Array.getElem_map, Array.getElem_range]
    rw [← hkeyQ sv hQ hcons e]
    exact hrev e he
  -- The masks move by `δ`.
  have hbo : bitBlockOff p.depth p.tau = p.lambda - p.wGrind := sum_depth_tau p hp
  have huBar : ∀ m < nMaskCount,
      (p.voleCommitG t hi' bavc sv' (p.gateValues (p.hash5Of g') t iv sv')).uBar[m]! =
        vc.uBar[m]! ^^^ δ m := fun m hm => by
    rw [voleCommitG_uBar_shift p t hi hi' bavc bavc sv sv' _ _ ρ (fun _ => L) η hus
      (fun _ _ => hL) (fun m hm => p.slice_hiShift hhi η hη hm) hm (by rw [hbo]; exact hρ m hm),
      hδ m hm]
  -- `c_mult` is unchanged.
  have hcm : (p.voleCommitG t hi' bavc sv' (p.gateValues (p.hash5Of g') t iv sv')).cMult =
      vc.cMult := by
    refine voleCommitG_cMult_shift p t hi hi' bavc bavc sv sv' _ _ δ huBar fun m hm e he => ?_
    rw [hxor e he, bit_eq_testBit, bit_eq_testBit, Nat.testBit_xor, hS e, testBit_bitMask]
    simp [hm]
  -- `d` is unchanged.
  have hd : bitsOf w0 ^^^ (p.voleCommitG t hi' bavc sv' (p.gateValues (p.hash5Of g') t iv sv')).u =
      bitsOf w ^^^ vc.u := by
    rw [voleCommitG_u_shift p t hi hi' bavc bavc sv sv' _ _ ρ (fun _ => L) (hus 0 htau) hL]
    show bitsOf w0 ^^^ (vc.u ^^^ (bitsOf w ^^^ bitsOf w0)) = bitsOf w ^^^ vc.u
    apply Nat.eq_of_testBit_eq; intro x
    simp only [Nat.testBit_xor]
    cases (bitsOf w0).testBit x <;> cases (bitsOf w).testBit x <;> cases vc.u.testBit x <;> rfl
  set vc' := p.voleCommitG t hi' bavc sv' (p.gateValues (p.hash5Of g') t iv sv') with hvc'
  -- The VOLE hash is unchanged.
  have huv : vc'.u = vc.u ^^^ L :=
    voleCommitG_u_shift p t hi hi' bavc bavc sv sv' _ _ ρ (fun _ => L) (hus 0 htau) hL
  have huBarA : vc'.uBar = (Array.range nMaskCount).map fun m => vc.uBar[m]! ^^^ δ m :=
    Array.ext (by rw [size_voleCommitG_uBar]; simp [nMaskCount]) fun m h1 _ => by
      have hm : m < nMaskCount := by rw [size_voleCommitG_uBar] at h1; exact h1
      rw [← getElem!_pos _ m h1, huBar m hm]; simp
  have hu : p.voleHash c1.1 (((Array.range p.ell).map fun i => if bit vc'.u i then 1 else 0) ++
      vc'.uBar) = p.voleHash c1.1 (((Array.range p.ell).map fun i => if bit vc.u i then 1 else 0) ++
      vc.uBar) := by
    rw [huv, huBarA]; exact hδu
  -- The swapped prover's lifted rows are those of the `L`-shifted trees.
  have hlow : ∀ i, ∀ x < p.ell, (p.maskShift ρ i).testBit x = false := fun i x hx => by
    unfold ParamSet.maskShift; simp [Nat.testBit_shiftLeft, hx]
  have hrows : vc'.vRows = p.liftColumns t (columnsOf svL.2 p.ellHat) := by
    show p.liftColumns t (columnsOf sv'.2 p.ellHat) = _
    refine liftColumns_congr_low p t svL.2 sv'.2 (by rw [hs', hsL]) fun k hk x hx => ?_
    rw [hsL] at hk
    obtain ⟨i, hi, d, hd, rfl⟩ := exists_block p.depth p.tau k hk
    rw [hv' i hi d hd, hvL i hi d hd]
    split_ifs <;> simp [Nat.testBit_xor, hlow i x hx]
  have hsz : ∀ (w : ByteArray) tags uBar vBar,
      (p.proveOwf w tags uBar vBar owfIn owfOut c2.1).size = 7 := fun w tags uBar vBar => by
    obtain ⟨z, hz⟩ := exists_proveOwf_eq_finalize p w tags owfIn owfOut c2.1
    rw [hz]; unfold ZkHash.finalize; simp
  -- The masks' tags move by `δ_m · Δ`.
  have hvBar : ∀ m < nMaskCount, vc'.vBar[m]! = vc.vBar[m]! ^^^ p.field.mul (δ m) D :=
    fun m hm => by
      rw [vBar_of_same_response p hp htab hcrt hbasis hshape (p.hash5Of g) (p.hash5Of g') hi hi'
        bavc bavc iv Q sv sv' chall3 vc.c hQ hQ' hcons hcons' hcm hkey hm, huBar m hm,
        ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have ha : (p.proveOwf w0 vc'.vRows vc'.uBar vc'.vBar owfIn owfOut c2.1).extract 1 7 =
      (p.proveOwf w vc.vRows vc.uBar vc.vBar owfIn owfOut c2.1).extract 1 7 := by
    refine Array.ext (by simp [hsz]) fun j h1 _ => ?_
    have hj : j < 6 := by simpa [hsz] using h1
    simp only [Array.getElem_extract]
    rw [← getElem!_pos _ _ (by rw [hsz]; omega), ← getElem!_pos _ _ (by rw [hsz]; omega),
      proveOwf_getElem p w0 vc'.vRows vc'.uBar vc'.vBar _ _ _ (by omega),
      proveOwf_getElem p w vc.vRows vc.uBar vc.vBar _ _ _ (by omega), hrows]
    simp only [show 1 + j ≥ 1 by omega, ↓reduceIte]
    exact coeff_maskDelta p.field Z Z' D (fun m => vc.uBar[m]!) (fun m => vc'.uBar[m]!)
      (fun m => vc.vBar[m]!) (fun m => vc'.vBar[m]!)
      (fun m hm => by rw [huBar m (by unfold nMaskCount; omega), hδa m hm])
      (fun m hm => by rw [hvBar m (by unfold nMaskCount; omega), hδa m hm])
      (d := 1 + j) (by omega) (by omega)
  exact p.a0Phase_swap t hp htab hcrt hbasis hshape (p.hash5Of g) (p.hash5Of g') w w0 owfIn owfOut
    mu ivPre hi hi' iv bavc sv sv' gr c1 c2 hs0 hQ' hc hcm hd hu ha hkey

/-- **Fixing the VOLE hash from the differences alone**: for a difference `e` of the first `N`
inputs, some shifts `δ_r < 2^λ` of the last four inputs, depending only on `e` and the seed,
keep the hash of every input pair whose first `N` inputs differ by `e`. -/
theorem exists_voleHash_tail_shift_diff {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (sd : ByteArray) {N : ℕ}
    (e : Fin (N + 4) → AdjoinRoot p.field.modulus) :
    ∃ δ : ℕ → ℕ, (∀ r, δ r < 2 ^ p.lambda) ∧ ∀ xs xs'' : Array ℕ, 1 ≤ N → xs.size = N + 4 →
      xs''.size = N + 4 → (∀ i : ℕ, xs[i]! < 2 ^ p.lambda) → (∀ i : ℕ, xs''[i]! < 2 ^ p.lambda) →
      (∀ i : Fin (N + 4), (i : ℕ) < N →
        p.field.elem xs''[(i : ℕ)]! - p.field.elem xs[(i : ℕ)]! = e i) →
      (∀ r < 4, xs''[N + r]! = xs[N + r]! ^^^ δ r) →
      ∀ r < 4, (p.voleHash sd xs'')[r]! = (p.voleHash sd xs)[r]! := by
  -- The shifts cancel the polynomial part of the hash of the difference; in characteristic two
  -- a value plus itself vanishes.
  let k := p.voleHashKey sd
  have hy : ∀ r : ℕ, ∃ c < 2 ^ p.lambda, p.field.elem c =
      (if h : r < 4 then k.1 ⟨r, h⟩ * Vole.hornerValue e k.2.1 + Vole.hornerValue e (k.2.2 ⟨r, h⟩)
        else 0) := fun r => exists_elem_eq hp _
  choose δ hδ hδe using hy
  refine ⟨δ, hδ, fun xs xs'' hN hs hs'' hlt hlt'' hfirst hlast r hr => ?_⟩
  refine voleHash_eq_of_hashF_sub hp sd hN hs hs'' hlt hlt'' (fun r' => ?_) ⟨r, hr⟩
  rw [Vole.hashF_polyHash]
  have hh : ∀ t, Vole.hornerValue (fun i : Fin (N + 4) => p.field.elem xs''[(i : ℕ)]! -
      p.field.elem xs[(i : ℕ)]!) t = Vole.hornerValue e t := fun t => by
    unfold Vole.hornerValue
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [hfirst (Fin.castAdd 4 i) (by simp)]
  have hz : ∀ a : AdjoinRoot p.field.modulus, a + a = 0 := fun a => by
    obtain ⟨c, -, rfl⟩ := exists_elem_eq hp a
    rw [← BinaryField.elem_xor, Nat.xor_self, BinaryField.elem_zero]
  rw [hh, hh]
  simp only [Fin.val_natAdd]
  rw [hlast r' r'.2, BinaryField.elem_xor, add_sub_cancel_left, hδe r']
  simp only [r'.2, ↓reduceDIte]
  exact hz _


/-- The tail shifts of `exists_voleHash_tail_shift_diff`, as a function of the seed and the
difference. -/
noncomputable def ParamSet.tailShift (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (sd : ByteArray) {N : ℕ} (e : Fin (N + 4) → AdjoinRoot p.field.modulus) : ℕ → ℕ :=
  Classical.choose (exists_voleHash_tail_shift_diff hp sd e)

/-- The difference of the VOLE hash's inputs under the swap: bit `i` of `L` on the witness
part, the first six mask shifts `δ` after it. -/
noncomputable def ParamSet.hashDiff (L : ℕ) (δ : ℕ → ℕ) :
    Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus := fun i =>
  if (i : ℕ) < p.ell then p.field.elem (if bit L i then 1 else 0)
  else p.field.elem (δ ((i : ℕ) - p.ell))

/-- **The swap's mask shifts**: the triangular solve for the first six masks, then the tail
shifts that fix the VOLE hash. They read only the unmasked coefficients `Z`, `Z'`, the point
`D`, the seed and `L`. -/
noncomputable def ParamSet.swapDelta (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (sd : ByteArray) (Z Z' : ℕ → ℕ) (D L : ℕ) (m : ℕ) : ℕ :=
  if m < 6 then maskDelta p.field Z Z' D m
  else p.tailShift hp sd (p.hashDiff L (maskDelta p.field Z Z' D)) (m - 6)

/-- A preimage `(ρ, η)` of `x` under `(ρ, η) ↦ W_CRT · ρ ⊕ η · M_tree`, when there is one. -/
noncomputable def ParamSet.maskPreimage (t : Crt.Tables) (x : ℕ) : ℕ × ℕ :=
  open Classical in
  if h : ∃ q : ℕ × ℕ, q.1 < 2 ^ (p.lambda - p.wGrind) ∧ q.2 < 2 ^ p.wGrind ∧
      matMulTbl t.wCrt q.1 p.lambda ^^^ Crt.pmul q.2 t.mTree = x then Classical.choose h
  else (0, 0)

/-- `maskPreimage` is a preimage, for every `x < 2^λ`. -/
theorem ParamSet.maskPreimage_spec (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hshape : p.tableShapeHolds t = true) {x : ℕ} (hx : x < 2 ^ p.lambda) :
    (p.maskPreimage t x).1 < 2 ^ (p.lambda - p.wGrind) ∧ (p.maskPreimage t x).2 < 2 ^ p.wGrind ∧
      matMulTbl t.wCrt (p.maskPreimage t x).1 p.lambda ^^^
        Crt.pmul (p.maskPreimage t x).2 t.mTree = x := by
  have h : ∃ q : ℕ × ℕ, q.1 < 2 ^ (p.lambda - p.wGrind) ∧ q.2 < 2 ^ p.wGrind ∧
      matMulTbl t.wCrt q.1 p.lambda ^^^ Crt.pmul q.2 t.mTree = x := by
    obtain ⟨ρ, hρ, η, hη, he⟩ := exists_uBar_preimage p hp htab hcrt hshape hx
    exact ⟨(ρ, η), hρ, hη, he⟩
  unfold ParamSet.maskPreimage
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- The triangular solve stays below `2^λ`. -/
theorem maskSolve_lt (hp : p ∈ allParamSets) {Z Z' : ℕ → ℕ} (hZ : ∀ d, Z d < 2 ^ p.lambda)
    (hZ' : ∀ d, Z' d < 2 ^ p.lambda) (D : ℕ) : ∀ k, maskSolve p.field Z Z' D k < 2 ^ p.lambda
  | 0 => Nat.xor_lt_two_pow (hZ 6) (hZ' 6)
  | k + 1 => by
    have hm := p.field.mul_lt (field_wellFormed hp) (maskSolve p.field Z Z' D k) D
    rw [field_bits] at hm
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hZ _) (hZ' _)) hm

/-- The witness bits as VOLE-hash inputs. -/
def ParamSet.bitInputs (x : ℕ) : Array ℕ :=
  (Array.range p.ell).map fun i => if bit x i then 1 else 0

/-- **The swap's mask shifts work**: they stay below `2^λ`, the first six are the triangular
solve, and moving the witness bits by `L` and the masks by them keeps the VOLE hash. -/
theorem ParamSet.swapDelta_spec (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (sd : ByteArray) {Z Z' : ℕ → ℕ} (hZ : ∀ d, Z d < 2 ^ p.lambda)
    (hZ' : ∀ d, Z' d < 2 ^ p.lambda) (D L u : ℕ) (uBar : Array ℕ)
    (hsz : uBar.size = nMaskCount) (hlt : ∀ i : ℕ, uBar[i]! < 2 ^ p.lambda) :
    (∀ m, p.swapDelta hp sd Z Z' D L m < 2 ^ p.lambda) ∧
      (∀ m < 6, p.swapDelta hp sd Z Z' D L m = maskDelta p.field Z Z' D m) ∧
      p.voleHash sd (p.bitInputs (u ^^^ L) ++
          (Array.range nMaskCount).map fun m => uBar[m]! ^^^ p.swapDelta hp sd Z Z' D L m) =
        p.voleHash sd (p.bitInputs u ++ uBar) := by
  set e := p.hashDiff L (maskDelta p.field Z Z' D)
  obtain ⟨hδt, hspec⟩ := Classical.choose_spec (exists_voleHash_tail_shift_diff hp sd e)
  have htail : ∀ r, p.tailShift hp sd e r =
      Classical.choose (exists_voleHash_tail_shift_diff hp sd e) r := fun _ => rfl
  have hlow : ∀ m < 6, p.swapDelta hp sd Z Z' D L m = maskDelta p.field Z Z' D m :=
    fun m hm => by unfold ParamSet.swapDelta; simp [hm]
  have hhigh : ∀ r, p.swapDelta hp sd Z Z' D L (6 + r) =
      Classical.choose (exists_voleHash_tail_shift_diff hp sd e) r := fun r => by
    unfold ParamSet.swapDelta; simp [e, htail]
  have hδ : ∀ m, p.swapDelta hp sd Z Z' D L m < 2 ^ p.lambda := fun m => by
    by_cases hm : m < 6
    · rw [hlow m hm]; exact maskSolve_lt p hp hZ hZ' D _
    · obtain ⟨r, rfl⟩ : ∃ r, m = 6 + r := ⟨m - 6, by omega⟩
      rw [hhigh r]; exact hδt r
  refine ⟨hδ, hlow, ?_⟩
  have hbsz : ∀ x, (p.bitInputs x).size = p.ell := fun x => by simp [ParamSet.bitInputs]
  have hbit : ∀ x i, (p.bitInputs x)[i]! = if i < p.ell then (if bit x i then 1 else 0) else 0 :=
    fun x i => by unfold ParamSet.bitInputs; rw [Assay.getElem!_map_range_eq]; rfl
  have hpos : 1 < 2 ^ p.lambda := Nat.one_lt_two_pow (by have := lambda_div_pos hp; omega)
  set xs := p.bitInputs u ++ uBar
  set xs'' := p.bitInputs (u ^^^ L) ++
    (Array.range nMaskCount).map fun m => uBar[m]! ^^^ p.swapDelta hp sd Z Z' D L m
  have hx : ∀ i : ℕ, xs[i]! = if i < p.ell then (if bit u i then 1 else 0) else uBar[i - p.ell]! :=
    fun i => by
      simp only [xs]; rw [Assay.getElem!_append_eq, hbsz, hbit]
      split_ifs <;> rfl
  have hx'' : ∀ i : ℕ, xs''[i]! = if i < p.ell then (if bit (u ^^^ L) i then 1 else 0) else
      if i - p.ell < nMaskCount then uBar[i - p.ell]! ^^^ p.swapDelta hp sd Z Z' D L (i - p.ell)
      else 0 := fun i => by
    simp only [xs'']; rw [Assay.getElem!_append_eq, hbsz, hbit, Assay.getElem!_map_range_eq]
    split_ifs <;> rfl
  have hs : xs.size = p.ell + 6 + 4 := by simp [xs, hbsz, hsz, nMaskCount]
  have hs'' : xs''.size = p.ell + 6 + 4 := by simp [xs'', hbsz, nMaskCount]
  have hxl : ∀ i : ℕ, xs[i]! < 2 ^ p.lambda := fun i => by
    rw [hx]; split_ifs <;> first | omega | exact hlt _
  have hxl'' : ∀ i : ℕ, xs''[i]! < 2 ^ p.lambda := fun i => by
    rw [hx'']; split_ifs <;> first | omega | exact Nat.xor_lt_two_pow (hlt _) (hδ _)
  have hz : ∀ a : AdjoinRoot p.field.modulus, a + a = 0 := fun a => by
    obtain ⟨c, -, rfl⟩ := exists_elem_eq hp a
    rw [← BinaryField.elem_xor, Nat.xor_self, BinaryField.elem_zero]
  have hsub : ∀ a b : ℕ, p.field.elem a - p.field.elem b = p.field.elem (a ^^^ b) := fun a b => by
    rw [BinaryField.elem_xor, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (hz _)]
  have hdiff : ∀ i : Fin (p.ell + 6 + 4), (i : ℕ) < p.ell + 6 →
      p.field.elem xs''[(i : ℕ)]! - p.field.elem xs[(i : ℕ)]! = e i := fun i hi => by
    rw [hsub, hx, hx'']
    simp only [e, ParamSet.hashDiff]
    by_cases hl : (i : ℕ) < p.ell
    · simp only [hl, ↓reduceIte]
      congr 1
      rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit, Nat.testBit_xor]
      cases u.testBit i <;> cases L.testBit i <;> rfl
    · have h6 : (i : ℕ) - p.ell < 6 := by omega
      simp only [hl, ↓reduceIte, show (i : ℕ) - p.ell < nMaskCount by unfold nMaskCount; omega]
      rw [hlow _ h6, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hlast : ∀ r < 4, xs''[p.ell + 6 + r]! = xs[p.ell + 6 + r]! ^^^
      Classical.choose (exists_voleHash_tail_shift_diff hp sd e) r := fun r hr => by
    rw [hx, hx'']
    simp only [show ¬ (p.ell + 6 + r < p.ell) by omega, ↓reduceIte,
      show p.ell + 6 + r - p.ell = 6 + r by omega, hhigh,
      show 6 + r < nMaskCount by unfold nMaskCount; omega]
  have h4 : ∀ xs : Array ℕ, (p.voleHash sd xs).size = 4 := fun xs => by
    unfold ParamSet.voleHash; simp
  refine Array.ext (by rw [h4, h4]) fun r h1 _ => ?_
  rw [h4] at h1
  rw [← getElem!_pos _ r (by rw [h4]; exact h1), ← getElem!_pos _ r (by rw [h4]; exact h1)]
  exact hspec xs xs'' (by omega) hs hs'' hxl hxl'' hdiff hlast r h1


end FAEST
