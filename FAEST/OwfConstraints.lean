/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.KeySchedule
public import FAEST.ConstraintList

/-!
# The one-way function's constraints are the AES circuit

scratch
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Assay.Vole Polynomial VCVio.Algorithms.Rijndael

/-! ## Constraints that hold, and their polynomials -/

theorem feed_holdsSink_iff (F : BinaryField) (z : Prop) (l : List Constraint) :
    (holdsSink F).feed z l ↔ z ∧ ∀ c ∈ l, Poly.Top F (if c.1 then 7 else 2) c.2 0 := by
  -- A fold of conjunctions.
  induction l generalizing z with
  | nil => simp [ConstraintSink.feed]
  | cons c l ih =>
    simp only [ConstraintSink.feed, List.foldl_cons] at ih ⊢
    rw [ih]
    obtain ⟨b, c⟩ := c
    unfold ConstraintSink.take holdsSink
    cases b <;> simp [and_assoc]

namespace ParamSet

/-- The shape of the one-way function's witness: one block or two (never two for FAEST-EM), the
key part a whole number of bytes, each block's states `R/2 - 1` states of `4 N_st` bytes. -/
theorem owfShape (p : ParamSet) (hp : p ∈ allParamSets) :
    (p.beta = 1 ∨ (p.beta = 2 ∧ p.em = false)) ∧ p.lke = 8 * (p.lke / 8) ∧
    p.lenc = 8 * (4 * p.nst * (p.rounds / 2 - 1)) ∧ p.ell = p.lke + p.beta * p.lenc ∧
    (p.em = false → p.lke = p.lambda + 8 * p.ske ∧ p.nst = 4) ∧
    (p.em = true → p.lke = p.lambda ∧ 32 * p.nst = p.lambda) := by
  simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

variable {p : ParamSet}

section

variable [Fact (Irreducible p.field.modulus)]

/-- **The constraints hold on the wires exactly when every constraint polynomial vanishes at the
witness's bits.** -/
theorem owfConstraints_holds_iff_eval (hp : p ∈ allParamSets) {w : Wires}
    (hv : w.val.size = p.ell) (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1)
    (owfIn owfOut : ByteArray) :
    p.owfConstraints p.proverCtx (holdsSink p.field) True w owfIn owfOut ↔
      ∀ j, MvPolynomial.eval (fun i : Fin p.ell => p.field.elem w.val[i.1]!)
        (p.constraintPolys owfIn owfOut j) = 0 := by
  -- Each constraint's polynomial in `Δ` is `checkPoly` of its polynomial, whose top
  -- coefficient is the polynomial at the bits.
  rw [owfConstraints_eq_feed, feed_holdsSink_iff, true_and, List.forall_mem_iff_getElem]
  have hlen := length_owfConstraintList hp hv ht hb owfIn owfOut
  constructor
  · intro h j
    obtain ⟨h1, h2, h3⟩ := toPolynomial_owfConstraintList hp hv ht hb owfIn owfOut j
    have h' := (h j.1 (by rw [hlen]; exact j.2)).2
    rw [h1, h2] at h'
    have hd : (if decide (p.constraintDegree owfIn owfOut j = 7) = true then 7 else 2) =
        p.constraintDegree owfIn owfOut j := by
      unfold constraintDegree; split <;> simp_all
    rw [hd, coeff_checkPoly h3, BinaryField.elem_zero] at h'
    exact h'
  · intro h i hi
    obtain ⟨h1, h2, h3⟩ := toPolynomial_owfConstraintList hp hv ht hb owfIn owfOut ⟨i, by rw [← hlen]; exact hi⟩
    have hd : (if decide (p.constraintDegree owfIn owfOut ⟨i, by rw [← hlen]; exact hi⟩ = 7) = true then 7 else 2) =
        p.constraintDegree owfIn owfOut ⟨i, by rw [← hlen]; exact hi⟩ := by
      unfold constraintDegree; split <;> simp_all
    simp only at h1 h2
    rw [Poly.Top, h1, h2, hd, coeff_checkPoly h3, BinaryField.elem_zero]
    exact ⟨natDegree_checkPoly_le _ _ _ _, h _⟩

end

/-- The constraints with one block. -/
theorem owfConstraints_one {σ : Type} (ctx : ProverCtx) (s : ConstraintSink σ) (z : σ) (w : Wires)
    (x y : ByteArray) (hβ : p.beta = 1) :
    p.owfConstraints ctx s z w x y =
      if p.em then
        p.encConstraints ctx s (s.deg2 z (Poly.mul ctx.F (w.poly 0) (w.poly 1))) (w.extract 0 (32 * p.nst))
          (((w.extract 0 (32 * p.nst)).addConst (Wires.ofBytes y).val).extract 0 (32 * p.nst))
          (w.extract p.lke p.lenc)
          (Wires.ofBytes ⟨(expandKey p.cipher x).extract 0 ((p.rounds + 1) * (32 * p.nst / 8))⟩)
      else
        p.encConstraints ctx s (p.expkeyConstraints ctx s (s.deg2 z (Poly.mul ctx.F (w.poly 0) (w.poly 1))) w).1
          (Wires.ofBytes x) ((Wires.ofBytes y).extract 0 (32 * p.nst)) (w.extract p.lke p.lenc)
          (p.expkeyConstraints ctx s (s.deg2 z (Poly.mul ctx.F (w.poly 0) (w.poly 1))) w).2 := by
  unfold owfConstraints
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, Nat.sub_zero, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    Assay.ite_pure_yield, hβ]
  simp only [List.range', List.foldl, ↓reduceIte, zero_ne_one, Nat.zero_mul, Nat.add_zero, id_pure_eq]
  split <;> rfl

/-- The constraints with two blocks, the second with the low bit of the input flipped. -/
theorem owfConstraints_two {σ : Type} (ctx : ProverCtx) (s : ConstraintSink σ) (z : σ) (w : Wires)
    (x y : ByteArray) (hβ : p.beta = 2) (hem : p.em = false) :
    p.owfConstraints ctx s z w x y =
      p.encConstraints ctx s
        (p.encConstraints ctx s (p.expkeyConstraints ctx s (s.deg2 z (Poly.mul ctx.F (w.poly 0) (w.poly 1))) w).1
          (Wires.ofBytes x) ((Wires.ofBytes y).extract 0 (32 * p.nst)) (w.extract p.lke p.lenc)
          (p.expkeyConstraints ctx s (s.deg2 z (Poly.mul ctx.F (w.poly 0) (w.poly 1))) w).2)
        ((Wires.ofBytes x).addConst #[1]) ((Wires.ofBytes y).extract (32 * p.nst) (32 * p.nst))
        (w.extract (p.lke + p.lenc) p.lenc)
        (p.expkeyConstraints ctx s (s.deg2 z (Poly.mul ctx.F (w.poly 0) (w.poly 1))) w).2 := by
  unfold owfConstraints
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, Nat.sub_zero, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    Assay.ite_pure_yield, hβ, hem]
  simp only [List.range', List.foldl, Bool.false_eq_true, ↓reduceIte, zero_ne_one, Nat.zero_add,
    Nat.one_mul, Nat.zero_mul, Nat.add_zero, id_pure_eq]
  rfl

/-- The witness's states of one block, read from its bytes. -/
theorem encBlock_sound (hp : p ∈ allParamSets) {z : Prop} {input output k w : Wires}
    {D W X Y : Array UInt8} {off : ℕ} (hw : w.val = bytesBits D)
    (hoff : off + 4 * p.nst * (p.rounds / 2 - 1) ≤ D.size)
    (hX : X.size = 4 * p.nst) (hin : input.val = bytesBits X) (hk : k.val = bytesBits W)
    (hW : 4 * p.nst * (p.rounds + 1) ≤ W.size) (hout : output.val = bytesBits Y)
    (hY : Y.size = 4 * p.nst)
    (h : p.encConstraints p.proverCtx (holdsSink p.field) z input output (w.extract (8 * off) p.lenc) k) :
    z ∧ Y = addRoundKey p.cipher W p.rounds
      (shiftRows p.cipher (subBytes (aesState p.cipher W X (p.rounds - 1)))) := by
  -- `encConstraints_sound` with the states `4 N_st` bytes each from byte `off` of the witness.
  obtain ⟨-, -, hlenc, -⟩ := owfShape p hp
  set Ss : ℕ → Array UInt8 := fun r => if r < p.rounds / 2 - 1 then
    (D.extract off (off + 4 * p.nst * (p.rounds / 2 - 1))).extract (4 * p.nst * r) (4 * p.nst * r + 4 * p.nst)
    else Array.replicate (4 * p.nst) 0
  have hblk : (w.extract (8 * off) p.lenc).val =
      bytesBits (D.extract off (off + 4 * p.nst * (p.rounds / 2 - 1))) :=
    val_extract_of hw off _ rfl hlenc
  have hwit : ∀ r < p.rounds / 2 - 1, ((w.extract (8 * off) p.lenc).extract (32 * p.nst * r) (32 * p.nst)).val =
      bytesBits (Ss r) := fun r hr => by
    simp only [Ss, ite_pos_eq hr]
    exact val_extract_of hblk (4 * p.nst * r) (4 * p.nst) (by ring) (by ring)
  have hSs : ∀ r, (Ss r).size = 4 * p.nst := fun r => by
    simp only [Ss]
    split_ifs with hr
    · simp only [Array.size_extract]
      have : 4 * p.nst * r + 4 * p.nst ≤ 4 * p.nst * (p.rounds / 2 - 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
      omega
    · simp
  obtain ⟨hz, -, hy⟩ := encConstraints_sound hp hX hin hk hW hwit hSs hout hY h
  exact ⟨hz, hy⟩

end ParamSet

theorem val_addConst_one {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) (hA : 0 < A.size) :
    (a.addConst #[1]).val = bytesBits (A.set! 0 (A[0]! ^^^ 1)) := by
  -- Bit `0` flips; every other bit stays.
  apply getElem!_eq_of_ext (by simp [Wires.addConst, ha, size_bytesBits])
  intro i hi
  have hi' : i < 8 * A.size := by simpa [Wires.addConst, ha, size_bytesBits] using hi
  simp only [Wires.addConst, ha]
  rw [getElem!_map_range _ (by rw [size_bytesBits]; exact hi'), getElem!_bytesBits_eq, getElem!_bytesBits_eq]
  by_cases h8 : i / 8 = 0
  · rw [h8, show (A.set! 0 (A[0]! ^^^ 1))[0]! = A[0]! ^^^ 1 by
      rw [Array.set!_eq_setIfInBounds, getElem!_pos _ 0 (by simpa using hA), Array.getElem_setIfInBounds_self]]
    rw [UInt8.toNat_xor, bit_xor]
    congr 1
    have : i < 8 := by omega
    interval_cases i <;> rfl
  · rw [show (A.set! 0 (A[0]! ^^^ 1))[i / 8]! = A[i / 8]! by
      rw [Array.set!_eq_setIfInBounds]
      by_cases hl : i / 8 < A.size
      · rw [getElem!_pos (A.setIfInBounds 0 (A[0]! ^^^ 1)) (i / 8) (by simpa using hl),
          Array.getElem_setIfInBounds_ne hl (by omega : (0 : ℕ) ≠ i / 8), ← getElem!_pos]
      · rw [getElem!_neg (A.setIfInBounds 0 (A[0]! ^^^ 1)) (i / 8) (by simpa using hl),
          getElem!_neg A _ hl]]
    rw [show (#[1] : Array ℕ).getD i 0 = 0 by
      rw [Array.getD_eq_getD_getElem?, getElem?_neg _ _ (by simp; omega)]; rfl, Nat.xor_zero]

theorem map_range_get! (b : ByteArray) {n : ℕ} (hb : b.size = n) :
    (Array.range n).map (fun i => b.get! i) = b.data := by
  apply Array.ext (by simp [← hb])
  intro i h1 h2
  rw [Array.getElem_map, Array.getElem_range]
  exact getElem!_pos b.data i h2

namespace ParamSet

variable {p : ParamSet}

/-- One block of AES under the schedule `E`, in the states of `aesState`. -/
theorem encryptWithSchedule_eq_aesState (hp : p ∈ allParamSets) (hem : p.em = false)
    (E : Array UInt8) {b : ByteArray} (hb : b.size = 16) :
    encryptWithSchedule p.cipher E b = ⟨addRoundKey p.cipher E p.rounds (shiftRows p.cipher
      (subBytes (aesState p.cipher E b.data (p.rounds - 1))))⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcnb, hcr⟩ := keyShape p hp hem
  rw [encryptWithSchedule_eq, Shape.blockBytes, hcnb, hcr, map_range_get! b hb]

/-- **Soundness of the AES circuit (FAEST-λ)**: if the constraints hold on wires that carry
the bytes `D`, the one-way function of the key in `D` maps the input to the output. -/
theorem owf_of_holds (hp : p ∈ allParamSets) (hem : p.em = false) {w : Wires} {D : Array UInt8}
    (hw : w.val = bytesBits D) (hD : 8 * D.size = p.ell) {z : Prop} (x y : ByteArray)
    (hx : x.size = 16) (hy : y.size = 16 * p.beta)
    (h : p.owfConstraints p.proverCtx (holdsSink p.field) z w x y) :
    owf p ⟨D.extract 0 (p.lambda / 8)⟩ x = y := by
  -- The key schedule's constraints make the round keys AES's; each block's constraints then
  -- make its output AES of its input.
  obtain ⟨hβ, hlke, hlenc, hell, hnem, -⟩ := owfShape p hp
  obtain ⟨hlke', hnst⟩ := hnem hem
  obtain ⟨-, -, -, -, -, -, -, -, hske0, hcnk, hcnb, hcr⟩ := keyShape p hp hem
  have hDk : p.lambda / 8 + p.ske ≤ D.size := by
    have := lambda_eq p hp; rcases hβ with h1 | ⟨h1, -⟩ <;> rw [h1] at hell <;> omega
  set z1 := (holdsSink p.field).deg2 z (Poly.mul p.proverCtx.F (w.poly 0) (w.poly 1))
  set kz := p.expkeyConstraints p.proverCtx (holdsSink p.field) z1 w
  obtain ⟨hkz1, hkz2⟩ := expkeyConstraints_holds_iff hp hem hw hDk z1
  obtain ⟨hFs, -⟩ := keySchedule_facts hp hem hDk
  have hEs := (witnessSchedule_spec hp hem D).1
  have hFE : kz.1 → p.keyForwardBytes D = p.witnessSchedule D := fun hk => by
    have hc := (hkz1.1 hk).2
    have := (keySchedule_iff hp hem hDk).2 ((keySchedule_iff hp hem hDk).1.1 hc)
    exact Array.ext (by rw [hFs, hEs]) fun i h1 h2 => by
      rw [← getElem!_pos, ← getElem!_pos]; exact this i (by rw [hFs] at h1; exact h1)
  have hW : 4 * p.nst * (p.rounds + 1) ≤ (p.keyForwardBytes D).size := by rw [hFs, hnst]
  have hin : (Wires.ofBytes x).val = bytesBits x.data := val_ofBytes x
  have hxs : x.data.size = 4 * p.nst := by rw [hnst]; exact hx
  have hout : ∀ b, ((Wires.ofBytes y).extract (32 * p.nst * b) (32 * p.nst)).val =
      bytesBits (y.data.extract (16 * b) (16 * b + 16)) := fun b =>
    val_extract_of (val_ofBytes y) (16 * b) 16 (by rw [hnst]; ring) (by rw [hnst])
  have hys : ∀ b < p.beta, (y.data.extract (16 * b) (16 * b + 16)).size = 4 * p.nst := fun b hb => by
    simp only [Array.size_extract, hnst]
    have : y.data.size = 16 * p.beta := hy
    have : 16 * b + 16 ≤ 16 * p.beta := by omega
    omega
  have hst : p.lke / 8 + 4 * p.nst * (p.rounds / 2 - 1) ≤ D.size := by
    rcases hβ with h1 | ⟨h1, -⟩ <;> rw [h1] at hell <;> omega
  rcases hβ with h1 | ⟨h1, -⟩
  · rw [owfConstraints_one _ _ _ _ _ _ h1, hem, ite_neg_eq (by simp), hlke] at h
    have hb := encBlock_sound hp hw hst hxs hin hkz2 hW (hout 0) (hys 0 (by omega)) h
    have hy1 := hb.2
    rw [hFE hb.1] at hy1
    unfold owf
    rw [hem]
    simp only [Bool.false_eq_true, ↓reduceIte, owfBlocks, h1, List.foldl_cons, List.foldl_nil]
    rw [show expandKey p.cipher ⟨D.extract 0 (p.lambda / 8)⟩ = p.witnessSchedule D from rfl,
      encryptWithSchedule_eq_aesState hp hem _ hx, ← hy1]
    apply ByteArray.ext
    rw [ByteArray.data_append]
    simp only [ByteArray.empty, ByteArray.emptyWithCapacity, Nat.mul_zero, Nat.zero_add]
    rw [Array.extract_eq_self_of_le (by simp [h1] at hy; rw [← ByteArray.size_data] at hy; omega)]
    exact Array.empty_append
  · have e1 : w.extract p.lke p.lenc = w.extract (8 * (p.lke / 8)) p.lenc := by rw [← hlke]
    have e2 : w.extract (p.lke + p.lenc) p.lenc =
        w.extract (8 * (p.lke / 8 + 4 * p.nst * (p.rounds / 2 - 1))) p.lenc := by
      congr 1; omega
    rw [owfConstraints_two _ _ _ _ _ _ h1 hem, e1, e2] at h
    have hx0 : 0 < x.data.size := by rw [ByteArray.size_data, hx]; omega
    have hb2 := encBlock_sound hp hw (by rw [h1] at hell; omega)
      (by simp only [Array.size_set!]; exact hxs) (val_addConst_one hin hx0) hkz2 hW
      (by have := hout 1; rwa [Nat.mul_one] at this) (hys 1 (by omega)) h
    have hb1 := encBlock_sound hp hw hst hxs hin hkz2 hW (hout 0) (hys 0 (by omega)) hb2.1
    have hy0 := hb1.2
    have hy1 := hb2.2
    rw [hFE hb1.1] at hy0 hy1
    unfold owf
    rw [hem]
    simp only [Bool.false_eq_true, ↓reduceIte, owfBlocks, h1]
    rw [ite_neg_eq (by decide)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show expandKey p.cipher ⟨D.extract 0 (p.lambda / 8)⟩ = p.witnessSchedule D from rfl,
      encryptWithSchedule_eq_aesState hp hem _ hx,
      encryptWithSchedule_eq_aesState hp hem _ (b := x.set! 0 (x.get! 0 ^^^ 1)) (by
        obtain ⟨xd⟩ := x; simp only [ByteArray.set!, ByteArray.size] at hx ⊢; simp [hx])]
    have hxd : (x.set! 0 (x.get! 0 ^^^ 1)).data = x.data.set! 0 (x.data[0]! ^^^ 1) := by
      obtain ⟨xd⟩ := x; rfl
    rw [hxd, ← hy0, ← hy1]
    apply ByteArray.ext
    rw [ByteArray.data_append, ByteArray.data_append]
    simp only [ByteArray.empty, ByteArray.emptyWithCapacity, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    rw [Array.append_assoc, Array.extract_append_extract, Nat.min_def, Nat.max_def, ite_pos_eq (by omega),
      ite_pos_eq (by omega),
      Array.extract_eq_self_of_le (by simp [h1] at hy; rw [← ByteArray.size_data] at hy; omega)]
    exact Array.empty_append

end ParamSet

end FAEST
