/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.KeySchedule
public import FAEST.ConstraintList
public import FAEST.KeyGen
public import FAEST.Witness
public import Assay.Vole.Protocol
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The one-way function's constraints are the AES circuit

FAEST's constraint polynomials (`constraintPolys`) say exactly that the witness holds a key the
one-way function maps from the input to the output:

* `owfConstraints_holds_iff_eval`: the executable constraints hold on wires of bits exactly when
  every constraint polynomial vanishes at those bits;
* `owf_of_holds` and `owf_witnessKey` (soundness): a binary witness at which every constraint
  polynomial vanishes holds a key `k` with `owf k x = y`, for FAEST-λ (one or two blocks) and
  FAEST-EM;
* `owfConstraints_extendWitness` and `satisfies_extendedBits` (completeness): the bits of the
  extended witness of an accepted key satisfy every constraint polynomial for the input and the
  one-way function's output.
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Assay.Vole Polynomial VCVio.Algorithms.Rijndael

/-! ## Constraints that hold, and their polynomials -/

/-- Feeding constraints to `holdsSink` holds exactly when the start holds and every constraint's
polynomial has degree at most its bound (2 or 7) and top coefficient zero. -/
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
    (p.em = true → p.lke = p.lambda ∧ 32 * p.nst = p.lambda ∧ p.cipher.nk = p.nst ∧ 1 ≤ p.nst) := by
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

/-- Adding the constant `1` to wires carrying the bits of `A` flips the low bit of its first byte. -/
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

/-- Reading the first `b.size` bytes of `b` one by one gives its data. -/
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
theorem owf_of_holds_aes (hp : p ∈ allParamSets) (hem : p.em = false) {w : Wires} {D : Array UInt8}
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

/-- AES's key schedule has `4 N_b (R + 1)` bytes. -/
theorem expandKey_size (s : Shape) (hk : 1 ≤ s.nk) (hle : s.nk ≤ s.nb * (s.rounds + 1))
    (key : ByteArray) : (expandKey s key).size = 4 * s.nb * (s.rounds + 1) := by
  rw [expandKey_eq, (expandKey_spec_aux s hk key _).1]; rw [Nat.mul_assoc]; congr 1; omega

/-- **Soundness of the circuit for FAEST-EM**: if the constraints hold on wires that carry the
bytes `D`, the one-way function of the key in `D` maps the input to the output. -/
theorem owf_of_holds_em (hp : p ∈ allParamSets) (hem : p.em = true) {w : Wires} {D : Array UInt8}
    (hw : w.val = bytesBits D) (hD : 8 * D.size = p.ell) {z : Prop} (x y : ByteArray)
    (hy : y.size = 4 * p.nst)
    (h : p.owfConstraints p.proverCtx (holdsSink p.field) z w x y) :
    owf p ⟨D.extract 0 (p.lambda / 8)⟩ x = y := by
  -- The block's input is the witness's key `K`, its output `K ⊕ y`; so `E_x(K) ⊕ K = y`.
  obtain ⟨hβ, hlke, hlenc, hell, -, hemf⟩ := owfShape p hp
  obtain ⟨hlke', hlam, hcnk, hnst1⟩ := hemf hem
  obtain ⟨hcnb, hcr, -⟩ := cipher_facts p hp
  have h1 : p.beta = 1 := by
    rcases hβ with h | ⟨-, h⟩
    · exact h
    · rw [hem] at h; exact absurd h (by decide)
  rw [owfConstraints_one _ _ _ _ _ _ h1, hem, ite_pos_eq rfl] at h
  obtain ⟨K, hK⟩ : ∃ K, K = D.extract 0 (4 * p.nst) := ⟨_, rfl⟩
  have hKs : K.size = 4 * p.nst := by rw [hK, Array.size_extract]; rw [h1] at hell; omega
  have hin : (w.extract 0 (32 * p.nst)).val = bytesBits K :=
    by
      have := val_extract_of hw (o' := 0) (n' := 32 * p.nst) 0 (4 * p.nst) rfl (by ring)
      rwa [Nat.zero_add, ← hK] at this
  have hys : y.data.size = 4 * p.nst := hy
  have hout : (((w.extract 0 (32 * p.nst)).addConst (Wires.ofBytes y).val).extract 0 (32 * p.nst)).val =
      bytesBits ((xorBytes K y.data).extract 0 (0 + 4 * p.nst)) := by
    rw [val_ofBytes]
    exact val_extract_of (val_addConst hin (by rw [hKs, hys])) (o' := 0) (n' := 32 * p.nst) 0 (4 * p.nst)
      rfl (by ring)
  obtain ⟨E, hE⟩ : ∃ E, E = expandKey p.cipher x := ⟨_, rfl⟩
  have hEs : E.size = 4 * p.nst * (p.rounds + 1) := by
    rw [hE, expandKey_size _ (by omega) (by rw [hcnk, hcnb, hcr]; nlinarith), hcnb, hcr]
  rw [← hE] at h
  have hk : (Wires.ofBytes ⟨E.extract 0 ((p.rounds + 1) * (32 * p.nst / 8))⟩).val = bytesBits E := by
    rw [val_ofBytes, show (p.rounds + 1) * (32 * p.nst / 8) = E.size by
      rw [hEs, show 32 * p.nst / 8 = 4 * p.nst by omega]; ring,
      Array.extract_size]
  have hoff : w.extract p.lke p.lenc = w.extract (8 * (p.lambda / 8)) p.lenc := by
    rw [hlke']; congr 1; omega
  rw [hoff] at h
  have hb := encBlock_sound hp hw (off := p.lambda / 8) (by rw [h1] at hell; omega) hKs hin hk
    (by rw [hEs]) hout (by simp [size_xorBytes, hKs]) h
  have hY := hb.2
  unfold owf owfEm
  rw [hem, ite_pos_eq rfl]
  apply ByteArray.ext
  simp only
  rw [encryptBlock, ← hE, encryptWithSchedule_eq, Shape.blockBytes, hcnb, hcr]
  have hkd : ((Array.range (4 * p.nst)).map fun i => (ByteArray.mk (D.extract 0 (p.lambda / 8))).get! i) = K := by
    rw [map_range_get! _ (by
      show (D.extract 0 (p.lambda / 8)).size = _
      rw [Array.size_extract]; rw [h1] at hell; omega)]
    show D.extract 0 (p.lambda / 8) = K
    rw [hK, show p.lambda / 8 = 4 * p.nst by omega]
  rw [hkd, ← hY]
  show ((((xorBytes K y.data).extract 0 (0 + 4 * p.nst))).zip (D.extract 0 (p.lambda / 8))).map _ = y.data
  rw [show p.lambda / 8 = 4 * p.nst by omega, ← hK]
  apply Array.ext (by simp [size_xorBytes, hKs, hys])
  intro i h1 h2
  rw [Array.getElem_map, Array.getElem_zip, Array.getElem_extract]
  simp only [Nat.zero_add]
  rw [← getElem!_pos (xorBytes K y.data) i (by simp [size_xorBytes, hKs]; omega),
    getElem!_xorBytes _ _ (by omega)]
  show K[i]! ^^^ y.data[i]! ^^^ K[i] = y.data[i]
  rw [← getElem!_pos K i (by omega), ← getElem!_pos y.data i h2, UInt8.xor_comm K[i]!, UInt8.xor_assoc,
    UInt8.xor_self, UInt8.xor_zero]

/-- **Soundness of the one-way function's circuit**: if its constraints hold on wires that
carry the bytes `D`, the one-way function of the key in `D`'s first `λ/8` bytes maps the input
to the output. -/
theorem owf_of_holds (hp : p ∈ allParamSets) {w : Wires} {D : Array UInt8}
    (hw : w.val = bytesBits D) (hD : 8 * D.size = p.ell) {z : Prop} (x y : ByteArray)
    (hx : x.size = 4 * p.nst) (hy : y.size = 4 * p.nst * p.beta)
    (h : p.owfConstraints p.proverCtx (holdsSink p.field) z w x y) :
    owf p ⟨D.extract 0 (p.lambda / 8)⟩ x = y := by
  -- FAEST-λ and FAEST-EM-λ separately.
  obtain ⟨hβ, -, -, -, hnem, -⟩ := owfShape p hp
  cases hem : p.em
  · have hnst := (hnem hem).2
    rw [hnst] at hx hy
    exact owf_of_holds_aes hp hem hw hD x y hx hy h
  · have h1 : p.beta = 1 := by
      rcases hβ with h | ⟨-, h⟩
      · exact h
      · rw [hem] at h; exact absurd h (by decide)
    rw [h1, Nat.mul_one] at hy
    exact owf_of_holds_em hp hem hw hD x y hy h

end ParamSet

/-! ## Witnesses of bits -/

/-- Every byte of eight bits, as a sum of powers of two, reads back its bits (checked by the
kernel). -/
theorem byte_bit_all : ∀ a : Fin 8 → Fin 2, ∀ i : Fin 8,
    ((∑ k : Fin 8, (a k : ℕ) * 2 ^ (k : ℕ)) >>> (i : ℕ)) % 2 = a i ∧
      ∑ k : Fin 8, (a k : ℕ) * 2 ^ (k : ℕ) < 256 := by
  decide +kernel

/-- The bytes of the bits `b`: byte `j` holds bits `8 j, …, 8 j + 7`, least significant first. -/
def packBits (n : ℕ) (b : ℕ → ℕ) : Array UInt8 :=
  (Array.range n).map fun j => (∑ k : Fin 8, b (8 * j + k) * 2 ^ (k : ℕ)).toUInt8

/-- The bits of `packBits n b` are the first `8 n` values of `b`, when each is a bit. -/
theorem bytesBits_packBits {n : ℕ} {b : ℕ → ℕ} (hb : ∀ i, b i ≤ 1) :
    bytesBits (packBits n b) = (Array.range (8 * n)).map b := by
  -- Bit `i` of byte `i / 8` is `b i`.
  apply getElem!_eq_of_ext (by simp [size_bytesBits, packBits])
  intro i hi
  have hi : i < 8 * n := by simpa [size_bytesBits, packBits] using hi
  rw [getElem!_bytesBits_eq, getElem!_map_range _ hi, packBits, getElem!_map_range _ (by omega)]
  have h := byte_bit_all (fun k => ⟨b (8 * (i / 8) + k), by have := hb (8 * (i / 8) + k); omega⟩)
    ⟨i % 8, by omega⟩
  simp only at h
  have h3 : ∀ m < 256, m.toUInt8.toNat = m := fun m hm => by simp; omega
  rw [h3 _ h.2, h.1, show 8 * (i / 8) + i % 8 = i by omega]

namespace ParamSet

variable {p : ParamSet}

/-- Bit `i` of a witness of field elements: `0` for zero, `1` otherwise. -/
noncomputable def bitOf (w : Fin p.ell → AdjoinRoot p.field.modulus) (i : ℕ) : ℕ :=
  if h : i < p.ell then (if w ⟨i, h⟩ = 0 then 0 else 1) else 0

/-- The witness's bytes: its `ℓ` bits, eight to a byte. -/
noncomputable def witnessBytes (w : Fin p.ell → AdjoinRoot p.field.modulus) : Array UInt8 :=
  packBits (p.ell / 8) (bitOf w)

/-- The key a witness holds: its first `λ / 8` bytes. -/
noncomputable def witnessKey (w : Fin p.ell → AdjoinRoot p.field.modulus) : ByteArray :=
  ⟨(witnessBytes w).extract 0 (p.lambda / 8)⟩

variable [Fact (Irreducible p.field.modulus)]

/-- **Soundness of the one-way function's constraints**: a binary witness at which every
constraint polynomial vanishes holds a key that the one-way function maps from the input to
the output. -/
theorem owf_witnessKey (hp : p ∈ allParamSets) (x y : ByteArray) (hx : x.size = 4 * p.nst)
    (hy : y.size = 4 * p.nst * p.beta) (w : Fin p.ell → AdjoinRoot p.field.modulus)
    (hbin : ∀ i, w i = 0 ∨ w i = 1)
    (h : ∀ j, MvPolynomial.eval w (p.constraintPolys x y j) = 0) :
    owf p (p.witnessKey w) x = y := by
  -- The bits as wires with zero tags; their constraints hold, and soundness on bytes applies.
  obtain ⟨-, hlke, hlenc, hell, -⟩ := owfShape p hp
  have h8 : 8 * (p.ell / 8) = p.ell := by
    have : p.beta * p.lenc = 8 * (p.beta * (4 * p.nst * (p.rounds / 2 - 1))) := by rw [hlenc]; ring
    omega
  have hbit : ∀ i, bitOf w i ≤ 1 := fun i => by unfold bitOf; split_ifs <;> omega
  set wv : Wires := ⟨bytesBits (witnessBytes w), Array.replicate p.ell 0⟩
  have hval : wv.val = (Array.range p.ell).map (bitOf w) := by
    show bytesBits (packBits (p.ell / 8) (bitOf w)) = _
    rw [bytesBits_packBits hbit, h8]
  have hv : wv.val.size = p.ell := by rw [hval]; simp
  have ht : wv.tag.size = p.ell := by simp [wv]
  have hb : ∀ i : ℕ, wv.val[i]! ≤ 1 := fun i => by
    rw [hval]
    by_cases hi : i < p.ell
    · rw [getElem!_map_range _ hi]; exact hbit i
    · rw [getElem!_neg _ i (by simpa using hi)]; exact Nat.zero_le 1
  have hw : (fun i : Fin p.ell => p.field.elem wv.val[i.1]!) = w := by
    funext i
    rw [hval, getElem!_map_range _ i.2]
    unfold bitOf
    simp only [i.2, dite_true]
    rcases hbin i with h0 | h1
    · rw [ite_pos_eq h0, BinaryField.elem_zero, ← h0]
    · rw [ite_neg_eq (by rw [h1]; exact one_ne_zero), BinaryField.elem_one, ← h1]
  have hholds := (owfConstraints_holds_iff_eval hp hv ht hb x y).2 (by rw [hw]; exact h)
  exact owf_of_holds hp rfl (by simp [witnessBytes, packBits, h8]) x y hx hy hholds

end ParamSet

/-! ## Completeness -/

/-- An accepted key's first byte does not have both low bits set (checked on every byte). -/
theorem keyAccepted_bits_all : ∀ b : UInt8, (b &&& 3 != 3) = true →
    b.toNat % 2 = 0 ∨ (b.toNat >>> 1) % 2 = 0 := by decide

/-- The key-bit constraint holds on an accepted key: its two low bits are not both set. -/
theorem keyBit_holds {F : BinaryField} (hF : F.WellFormed) {w : Wires} {D : Array UInt8}
    (hw : w.val = bytesBits D) (hD : 0 < D.size) (hk : (D[0]! &&& 3 != 3) = true) :
    Poly.Top F 2 (Poly.mul F (w.poly 0) (w.poly 1)) 0 := by
  -- The top value is the product of the two bits.
  have h := (Poly.top_pair F w.tag[0]! w.val[0]!).mul hF (Poly.top_pair F w.tag[1]! w.val[1]!)
  refine h.zero_iff.2 ?_
  rw [F.elem_mul hF, hw, getElem!_bytesBits D (by omega), getElem!_bytesBits D (by omega)]
  simp only [Nat.zero_mod, Nat.shiftRight_zero, show (1 : ℕ) / 8 = 0 from rfl,
    show (1 : ℕ) % 8 = 1 from rfl]
  rcases keyAccepted_bits_all _ hk with h0 | h1
  · rw [h0, BinaryField.elem_zero, zero_mul]
  · rw [h1, BinaryField.elem_zero, mul_zero]

/-- Appending blocks to `a` in a fold over `range n` appends their concatenation. -/
theorem data_foldl_append (g : ℕ → ByteArray) (a : ByteArray) (n : ℕ) :
    ((List.range n).foldl (fun acc i => acc ++ g i) a).data =
      a.data ++ concatBlocks (fun i => (g i).data) n := by
  induction n with
  | zero => simp [concatBlocks]
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ByteArray.data_append, ih, concatBlocks, Array.append_assoc]

/-- `getElem!` of an append, below the left part's size, reads the left part. -/
theorem getElem!_append_lt {A B : Array UInt8} {i : ℕ} (h : i < A.size) : (A ++ B)[i]! = A[i]! := by
  simp only [getElem!_def]; rw [Array.getElem?_append_left h]

/-- `getElem!` of an append, at or past the left part's size, reads the right part. -/
theorem getElem!_append_ge {A B : Array UInt8} {i : ℕ} (h : A.size ≤ i) :
    (A ++ B)[i]! = B[i - A.size]! := by
  simp only [getElem!_def]; rw [Array.getElem?_append_right h]

/-- The middle part of a three-way append, extracted at its offset. -/
theorem extract_append_mid (A B C : Array UInt8) {n : ℕ} (hn : A.size = n) :
    (A ++ B ++ C).extract n (n + B.size) = B := by
  subst hn
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_extract]
  rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
  simp

/-- The right part of an append, extracted at its offset. -/
theorem extract_append_last (A B : Array UInt8) {n : ℕ} (hn : A.size = n) :
    (A ++ B).extract n (n + B.size) = B := by
  have := extract_append_mid A B #[] hn
  rwa [Array.append_empty] at this

/-- A fold that appends to `a` appends to `a` what the same fold appends to the empty array. -/
theorem data_foldl_append_list {α : Type} (g : α → ByteArray) (l : List α) (a : ByteArray) :
    (l.foldl (fun acc b => acc ++ g b) a).data =
      a.data ++ (l.foldl (fun acc b => acc ++ g b) ByteArray.empty).data := by
  induction l generalizing a with
  | nil => exact Array.append_empty.symm
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (ByteArray.empty ++ g b), ByteArray.data_append,
      ByteArray.data_append, show ByteArray.empty.data = #[] from rfl, Array.empty_append, Array.append_assoc]

/-- Appending blocks to the empty array in a fold over `range n` gives their concatenation. -/
theorem data_foldl_range_append (g : ℕ → ByteArray) (n : ℕ) :
    ((List.range n).foldl (fun acc i => acc ++ g i) ByteArray.empty).data =
      concatBlocks (fun i => (g i).data) n := by
  rw [data_foldl_append, show ByteArray.empty.data = #[] from rfl, Array.empty_append]

/-- `concatBlocks` reads only its first `n` blocks. -/
theorem concatBlocks_congr {f g : ℕ → Array UInt8} {n : ℕ} (h : ∀ q < n, f q = g q) :
    concatBlocks f n = concatBlocks g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concatBlocks, concatBlocks, ih fun q hq => h q (by omega), h n (by omega)]

/-- `getElem!_concatBlocks` when only the first `n` blocks have size `b`. -/
theorem getElem!_concatBlocks_of {f : ℕ → Array UInt8} {b n q i : ℕ} (h : ∀ q < n, (f q).size = b)
    (hq : q < n) (hi : i < b) : (concatBlocks f n)[b * q + i]! = (f q)[i]! := by
  -- Pad the blocks past `n`.
  have hc := concatBlocks_congr (n := n) (f := f)
    (g := fun q => if q < n then f q else Array.replicate b 0) fun q hq => by simp [hq]
  rw [hc, getElem!_concatBlocks (fun q => by by_cases hq : q < n <;> simp [hq, h]) hq hi]
  simp [hq]

/-- `size_concatBlocks` when only the first `n` blocks have size `b`. -/
theorem size_concatBlocks_of {f : ℕ → Array UInt8} {b n : ℕ} (h : ∀ q < n, (f q).size = b) :
    (concatBlocks f n).size = b * n := by
  have hc := concatBlocks_congr (n := n) (f := f)
    (g := fun q => if q < n then f q else Array.replicate b 0) fun q hq => by simp [hq]
  rw [hc, size_concatBlocks (b := b) (fun q => by by_cases hq : q < n <;> simp [hq, h])]

/-- Consecutive four-byte words of `E` concatenate to its prefix. -/
theorem concatBlocks_extract (E : Array UInt8) {n : ℕ} (hn : 4 * n ≤ E.size) :
    concatBlocks (fun i => E.extract (4 * i) (4 * i + 4)) n = E.extract 0 (4 * n) := by
  induction n with
  | zero => simp [concatBlocks]
  | succ n ih =>
    rw [concatBlocks, ih (by omega), Array.extract_append_extract]
    congr 1; omega

namespace ParamSet
/-- The extended witness's shape for FAEST-λ: `N_k = λ/32`, the stride between S-box words is
`IWD_INC/32`, and `R/2 - 1` states are recorded. -/
theorem witnessShape : ∀ p ∈ allParamSets, p.em = false → p.lambda / 32 = p.nk ∧
    (if p.lambda = 192 then 6 else 4) = p.iwdInc / 32 ∧ p.rounds / 2 - 1 = (p.rounds - 1) / 2 := by
  intro p hp
  simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

variable {p : ParamSet}

/-- **The extended witness of FAEST-λ, as bytes**: the key's words of the schedule, the schedule's
S-box words, then each block's recorded states. -/
theorem extendWitness_aes (hp : p ∈ allParamSets) (hem : p.em = false) (key x : ByteArray) :
    (p.extendWitness key x).data =
      concatBlocks (fun i => (expandKey p.cipher key).extract (4 * i) (4 * i + 4)) p.nk ++
      concatBlocks (fun j => (expandKey p.cipher key).extract (4 * (p.nk + j * (p.iwdInc / 32)))
        (4 * (p.nk + j * (p.iwdInc / 32)) + 4)) (p.ske / 4) ++
      ((owfBlocks p x).foldl (fun acc b => acc ++ recordedStates p.cipher (expandKey p.cipher key) b)
        ByteArray.empty).data := by
  obtain ⟨h1, h2, -⟩ := witnessShape p hp hem
  unfold extendWitness
  simp only [hem, Bool.false_eq_true, ↓reduceIte]
  rw [data_foldl_append_list, ByteArray.data_append, data_foldl_range_append,
    data_foldl_range_append, h1, h2]
  simp only [Nat.mul_comm (p.iwdInc / 32)]

/-- A state after SubBytes and ShiftRows has `4 N_st` bytes. -/
theorem size_shiftRows_subBytes {p : ParamSet} (hp : p ∈ allParamSets) (st : Array UInt8) :
    (shiftRows p.cipher (subBytes st)).size = 4 * p.nst := by
  obtain ⟨hnb, -, -⟩ := cipher_facts p hp
  simp [shiftRows, Shape.blockBytes, hnb]

/-- **Completeness of one block**: the encryption constraints hold on wires carrying the input,
the key schedule, the output of AES and, from byte `off` of the witness, the block's recorded
states. -/
theorem encBlock_complete (hp : p ∈ allParamSets) {z : Prop} (hz : z) {input output k w : Wires}
    {D W X : Array UInt8} {off : ℕ} (hw : w.val = bytesBits D)
    (hX : X.size = 4 * p.nst) (hin : input.val = bytesBits X) (hk : k.val = bytesBits W)
    (hW : 4 * p.nst * (p.rounds + 1) ≤ W.size)
    (hst : D.extract off (off + 4 * p.nst * (p.rounds / 2 - 1)) = concatBlocks
      (fun q => shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * q + 1)))) (p.rounds / 2 - 1))
    (hout : output.val = bytesBits (addRoundKey p.cipher W p.rounds
      (shiftRows p.cipher (subBytes (aesState p.cipher W X (p.rounds - 1)))))) :
    p.encConstraints p.proverCtx (holdsSink p.field) z input output (w.extract (8 * off) p.lenc) k := by
  -- The states are the blocks of `concatBlocks`.
  obtain ⟨-, -, hlenc, -⟩ := owfShape p hp
  have hblk : (w.extract (8 * off) p.lenc).val =
      bytesBits (D.extract off (off + 4 * p.nst * (p.rounds / 2 - 1))) :=
    val_extract_of hw off _ rfl hlenc
  rw [hst] at hblk
  refine encConstraints_holds hp hz hX hin hk hW (fun r hr => ?_) hout
  rw [val_extract_of hblk (4 * p.nst * r) (4 * p.nst) (by ring) (by ring),
    extract_concatBlocks (fun q => size_shiftRows_subBytes hp _) hr]

/-- The AES key schedule starts with the key. -/
theorem extract_expandKey (hp : p ∈ allParamSets) (hem : p.em = false) {key : ByteArray}
    (hkey : key.size = p.lambda / 8) :
    (expandKey p.cipher key).extract 0 (p.lambda / 8) = key.data := by
  obtain ⟨hl, -, -, hnk, -⟩ := keyShape p hp hem
  have hks : key.data.size = p.lambda / 8 := hkey
  obtain ⟨hEs, hEk, -⟩ := witnessSchedule_spec hp hem key.data
  have hW : p.witnessSchedule key.data = expandKey p.cipher key := by
    unfold witnessSchedule; rw [Array.extract_eq_self_of_le (by omega)]
  rw [hW] at hEs hEk
  apply Array.ext (by simp [hEs, hks]; omega)
  intro i h1 h2
  rw [Array.getElem_extract, ← getElem!_pos, ← getElem!_pos, Nat.zero_add, hEk i (by omega)]


/-- **Completeness of the circuit for FAEST-λ**: the extended witness of an accepted key fills the
`ℓ` witness bits, and the constraints hold on its wires for the input and the one-way function's
output. -/
theorem owfConstraints_extendWitness_aes (hp : p ∈ allParamSets) (hem : p.em = false)
    {key x : ByteArray} (hkey : key.size = p.lambda / 8) (hx : x.size = 16)
    (hacc : keyAccepted key = true) :
    8 * (p.extendWitness key x).data.size = p.ell ∧ ∀ w : Wires,
      w.val = bytesBits (p.extendWitness key x).data →
        p.owfConstraints p.proverCtx (holdsSink p.field) True w x (owf p key x) := by
  -- The witness is the key, the schedule's S-box words and each block's states.
  obtain ⟨hβ, hlke, hlenc, hell, hnem, -⟩ := owfShape p hp
  obtain ⟨hlke', hnst⟩ := hnem hem
  obtain ⟨hl, hinc, hsh, hnk, -, -, -, h4, -, hcnk, hcnb, hcr⟩ := keyShape p hp hem
  obtain ⟨-, -, hR⟩ := witnessShape p hp hem
  obtain ⟨E, hE⟩ : ∃ E, E = expandKey p.cipher key := ⟨_, rfl⟩
  have hEs : E.size = 16 * (p.rounds + 1) := by
    rw [hE, expandKey_size _ (by rw [hcnk]; rcases hsh with h | h | h <;> omega)
      (by rw [hcnk, hcnb, hcr]; omega), hcnb, hcr]
  have hks : key.data.size = p.lambda / 8 := hkey
  obtain ⟨SP, hSP⟩ : ∃ SP, SP = concatBlocks (fun j => E.extract (4 * (p.nk + j * (p.iwdInc / 32)))
      (4 * (p.nk + j * (p.iwdInc / 32)) + 4)) (p.ske / 4) := ⟨_, rfl⟩
  have hst : (p.nk = 4 ∧ p.iwdInc / 32 = 4) ∨ (p.nk = 6 ∧ p.iwdInc / 32 = 6) ∨
      (p.nk = 8 ∧ p.iwdInc / 32 = 4) := by
    rcases hsh with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  obtain ⟨-, -, -, -, -, hske, -⟩ := keyShape p hp hem
  have hbd : ∀ jj < p.ske / 4, p.nk + jj * (p.iwdInc / 32) < 4 * (p.rounds + 1) := by
    intro jj hjj
    have : jj * (p.iwdInc / 32) ≤ (p.ske / 4 - 1) * (p.iwdInc / 32) := Nat.mul_le_mul_right _ (by omega)
    rw [← hske] at hjj this
    rcases hst with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h6] at hjj this ⊢ <;> omega
  have hSPb : ∀ j < p.ske / 4, (E.extract (4 * (p.nk + j * (p.iwdInc / 32)))
      (4 * (p.nk + j * (p.iwdInc / 32)) + 4)).size = 4 := fun j hj => by
    have := hbd j hj; simp only [Array.size_extract, hEs]; omega
  have hSPs : SP.size = p.ske := by rw [hSP, size_concatBlocks_of hSPb]; omega
  -- the witness's bytes
  obtain ⟨D, hD⟩ : ∃ D, D = (p.extendWitness key x).data := ⟨_, rfl⟩
  obtain ⟨Rd, hRd⟩ : ∃ Rd, Rd = ((owfBlocks p x).foldl
      (fun acc b => acc ++ recordedStates p.cipher E b) ByteArray.empty).data := ⟨_, rfl⟩
  have hDeq : D = key.data ++ SP ++ Rd := by
    rw [hD, extendWitness_aes hp hem, ← hE, concatBlocks_extract E (by rw [hEs]; omega), ← hl,
      hE, extract_expandKey hp hem hkey, ← hE, ← hSP, hRd]
  have hD0 : D.extract 0 (p.lambda / 8) = key.data := by
    rw [hDeq, Array.append_assoc]
    have := extract_append_mid #[] key.data (SP ++ Rd) (n := 0) rfl
    rwa [Array.empty_append, Nat.zero_add, hks] at this
  have hWS : p.witnessSchedule D = E := by
    rw [witnessSchedule, hD0, hE]
  have hDk : p.lambda / 8 + p.ske ≤ D.size := by
    rw [hDeq, Array.size_append, Array.size_append, hks, hSPs]; omega
  have hske' : ∀ jj < p.ske / 4, ∀ r < 4,
      D[p.lambda / 8 + 4 * jj + r]! = (p.witnessSchedule D)[4 * (p.nk + jj * (p.iwdInc / 32)) + r]! := by
    intro jj hjj r hr
    rw [hWS, hDeq, Array.append_assoc, getElem!_append_ge (by omega), hks,
      show p.lambda / 8 + 4 * jj + r - p.lambda / 8 = 4 * jj + r by omega,
      getElem!_append_lt (by omega), hSP, getElem!_concatBlocks_of hSPb hjj hr, getElem!_extract_eq,
      ite_pos_eq (by omega)]
  have hFE : p.keyForwardBytes D = E := by
    have h := (keySchedule_iff hp hem hDk).2 hske'
    obtain ⟨hFs, -⟩ := keySchedule_facts hp hem hDk
    rw [hWS] at h
    exact Array.ext (by rw [hFs, hEs]) fun i h1 h2 => by
      rw [← getElem!_pos, ← getElem!_pos]; exact h i (by rw [hFs] at h1; exact h1)
  have hrec : ∀ b : ByteArray, b.size = 16 → (recordedStates p.cipher E b).data = concatBlocks
      (fun q => shiftRows p.cipher (subBytes (aesState p.cipher E b.data (2 * q + 1)))) (p.rounds / 2 - 1) := by
    intro b hb
    rw [data_recordedStates, Shape.blockBytes, hcnb, map_range_get! b hb, hcr, hR]
  have hrs : ∀ X, (concatBlocks (fun q => shiftRows p.cipher (subBytes (aesState p.cipher E X (2 * q + 1))))
      (p.rounds / 2 - 1)).size = 4 * p.nst * (p.rounds / 2 - 1) := fun X =>
    size_concatBlocks (fun q => size_shiftRows_subBytes hp _) _
  have hx's0 : (x.set! 0 (x.get! 0 ^^^ 1)).size = 16 := by
    obtain ⟨xd⟩ := x; simp only [ByteArray.set!, ByteArray.size] at hx ⊢; simp [hx]
  have hRds : Rd.size = p.beta * (4 * p.nst * (p.rounds / 2 - 1)) := by
    rcases hβ with h1 | ⟨h1, -⟩
    · rw [hRd]
      simp only [owfBlocks, h1, ↓reduceIte, List.foldl_cons, List.foldl_nil, ByteArray.data_append]
      rw [show ByteArray.empty.data = #[] from rfl, Array.empty_append, hrec x hx, hrs, Nat.one_mul]
    · rw [hRd]
      simp only [owfBlocks, h1, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.foldl_cons, List.foldl_nil,
        ByteArray.data_append]
      rw [show ByteArray.empty.data = #[] from rfl, Array.empty_append, Array.size_append, hrec x hx,
        hrec _ hx's0, hrs, hrs]
      ring
  refine ⟨by
    have := lambda_eq p hp
    rw [← hD, hDeq, Array.size_append, Array.size_append, hks, hSPs, hRds, hell, hlenc, hlke',
      Nat.mul_left_comm p.beta 8]; omega,
    fun w hw => ?_⟩
  have hw' : w.val = bytesBits D := hD ▸ hw
  -- the key-bit constraint and the key schedule's constraints
  have hD00 : D[0]! = key.data[0]! := by
    rw [hDeq, Array.append_assoc, getElem!_append_lt (by rw [hks, hl]; omega)]
  have hkb : (holdsSink p.field).deg2 True (Poly.mul p.proverCtx.F (w.poly 0) (w.poly 1)) := by
    refine ⟨trivial, keyBit_holds (field_wellFormed hp) hw' (by omega) ?_⟩
    rw [hD00]; exact hacc
  have hkz := (expkeyConstraints_holds_iff hp hem hw' hDk _).1.2
    ⟨hkb, (keySchedule_iff hp hem hDk).1.2 hske'⟩
  have hk2 := (expkeyConstraints_holds_iff hp hem hw' hDk
    ((holdsSink p.field).deg2 True (Poly.mul p.proverCtx.F (w.poly 0) (w.poly 1)))).2
  rw [hFE] at hk2
  have hW : 4 * p.nst * (p.rounds + 1) ≤ E.size := by rw [hEs, hnst]
  have hin : (Wires.ofBytes x).val = bytesBits x.data := val_ofBytes x
  have hxs : x.data.size = 4 * p.nst := by rw [hnst]; exact hx
  have hA : (key.data ++ SP).size = p.lke / 8 := by simp only [Array.size_append, hks, hSPs]; omega
  have hout : ∀ (y : ByteArray) (b : ℕ), ((Wires.ofBytes y).extract (32 * p.nst * b) (32 * p.nst)).val =
      bytesBits (y.data.extract (16 * b) (16 * b + 16)) := fun y b =>
    val_extract_of (val_ofBytes y) (16 * b) 16 (by rw [hnst]; ring) (by rw [hnst])
  have henc : ∀ b : ByteArray, b.size = 16 → (encryptWithSchedule p.cipher E b).data =
      addRoundKey p.cipher E p.rounds (shiftRows p.cipher (subBytes (aesState p.cipher E b.data (p.rounds - 1)))) :=
    fun b hb => by rw [encryptWithSchedule_eq_aesState hp hem E hb]
  have hencs : ∀ b : ByteArray, b.size = 16 → (encryptWithSchedule p.cipher E b).data.size = 16 :=
    fun b hb => by
      rw [henc b hb]; simp [addRoundKey, shiftRows, Shape.blockBytes, hcnb]
  rcases hβ with h1 | ⟨h1, -⟩
  · have hRd1 : Rd = (recordedStates p.cipher E x).data := by
      rw [hRd]
      simp only [owfBlocks, h1, ↓reduceIte, List.foldl_cons, List.foldl_nil, ByteArray.data_append]
      exact Array.empty_append
    have hstate : D.extract (p.lke / 8) (p.lke / 8 + 4 * p.nst * (p.rounds / 2 - 1)) = concatBlocks
        (fun q => shiftRows p.cipher (subBytes (aesState p.cipher E x.data (2 * q + 1)))) (p.rounds / 2 - 1) := by
      rw [hDeq, hRd1, hrec x hx, ← hrs x.data, extract_append_last _ _ hA]
    have hy : (owf p key x).data = (encryptWithSchedule p.cipher E x).data := by
      unfold owf
      rw [hem]
      simp only [Bool.false_eq_true, ↓reduceIte, owfBlocks, h1, List.foldl_cons, List.foldl_nil, ← hE,
        ByteArray.data_append]
      exact Array.empty_append
    rw [owfConstraints_one _ _ _ _ _ _ h1, hem, ite_neg_eq (by simp), hlke]
    refine encBlock_complete hp hkz hw' hxs hin hk2 hW hstate ?_
    have := hout (owf p key x) 0
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, hy, Array.extract_eq_self_of_le (by rw [hencs x hx]),
      henc x hx] at this
    exact this
  · have hxd : ∀ x : ByteArray, (x.set! 0 (x.get! 0 ^^^ 1)).data = x.data.set! 0 (x.data[0]! ^^^ 1) :=
      fun ⟨_⟩ => rfl
    obtain ⟨x', hx'⟩ : ∃ x', x' = x.set! 0 (x.get! 0 ^^^ 1) := ⟨_, rfl⟩
    have hx's : x'.size = 16 := by
      rw [hx']; obtain ⟨xd⟩ := x; simp only [ByteArray.set!, ByteArray.size] at hx ⊢; simp [hx]
    have hRd2 : Rd = (recordedStates p.cipher E x).data ++ (recordedStates p.cipher E x').data := by
      rw [hRd, hx']
      simp only [owfBlocks, h1, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.foldl_cons, List.foldl_nil,
        ByteArray.data_append]
      rw [show ByteArray.empty.data = #[] from rfl, Array.empty_append]
    have hs1 : (recordedStates p.cipher E x).data.size = 4 * p.nst * (p.rounds / 2 - 1) := by
      rw [hrec x hx, hrs]
    have hstate1 : D.extract (p.lke / 8) (p.lke / 8 + 4 * p.nst * (p.rounds / 2 - 1)) = concatBlocks
        (fun q => shiftRows p.cipher (subBytes (aesState p.cipher E x.data (2 * q + 1)))) (p.rounds / 2 - 1) := by
      rw [hDeq, hRd2, ← Array.append_assoc, ← hs1, extract_append_mid _ _ _ hA, hrec x hx]
    have hstate2 : D.extract (p.lke / 8 + 4 * p.nst * (p.rounds / 2 - 1))
        (p.lke / 8 + 4 * p.nst * (p.rounds / 2 - 1) + 4 * p.nst * (p.rounds / 2 - 1)) = concatBlocks
        (fun q => shiftRows p.cipher (subBytes (aesState p.cipher E x'.data (2 * q + 1)))) (p.rounds / 2 - 1) := by
      rw [hDeq, hRd2, ← Array.append_assoc, ← hrs x'.data, ← hrec x' hx's,
        extract_append_last _ _ (by rw [Array.size_append, hA, hs1, hrec x' hx's, hrs])]
    have hy : (owf p key x).data = (encryptWithSchedule p.cipher E x).data ++
        (encryptWithSchedule p.cipher E x').data := by
      unfold owf
      rw [hem]
      simp only [Bool.false_eq_true, ↓reduceIte, owfBlocks, h1, show (2 : ℕ) ≠ 1 by decide,
        List.foldl_cons, List.foldl_nil, ← hE, ← hx', ByteArray.data_append]
      rw [show ByteArray.empty.data = #[] from rfl, Array.empty_append]
    have e1 : w.extract p.lke p.lenc = w.extract (8 * (p.lke / 8)) p.lenc := by rw [← hlke]
    have e2 : w.extract (p.lke + p.lenc) p.lenc =
        w.extract (8 * (p.lke / 8 + 4 * p.nst * (p.rounds / 2 - 1))) p.lenc := by
      congr 1; omega
    rw [owfConstraints_two _ _ _ _ _ _ h1 hem, e1, e2]
    have hx0 : 0 < x.data.size := by rw [hxs]; omega
    have ho1 := hout (owf p key x) 0
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, hy, ← hencs x hx, Array.extract_append_left,
      Array.extract_size, henc x hx] at ho1
    have ho2 := hout (owf p key x) 1
    rw [Nat.mul_one, Nat.mul_one, hy, ← hencs x hx, Array.extract_append_right, hencs x hx, ← hencs x' hx's,
      Array.extract_size, henc x' hx's, hx', hxd] at ho2
    rw [hx', hxd] at hstate2
    exact encBlock_complete hp (encBlock_complete hp hkz hw' hxs hin hk2 hW hstate1 ho1) hw'
      (by simp only [Array.size_set!]; exact hxs) (val_addConst_one hin hx0) hk2 hW hstate2 ho2

/-- **Completeness of the circuit for FAEST-EM**: the extended witness of an accepted key fills
the `ℓ` witness bits, and the constraints hold on its wires for the input and the one-way
function's output. -/
theorem owfConstraints_extendWitness_em (hp : p ∈ allParamSets) (hem : p.em = true)
    {key x : ByteArray} (hkey : key.size = p.lambda / 8) (hacc : keyAccepted key = true) :
    8 * (p.extendWitness key x).data.size = p.ell ∧ ∀ w : Wires,
      w.val = bytesBits (p.extendWitness key x).data →
        p.owfConstraints p.proverCtx (holdsSink p.field) True w x (owf p key x) := by
  -- The witness is the key, the cipher's input, and its states under the schedule of `x`.
  obtain ⟨hβ, hlke, hlenc, hell, -, hemf⟩ := owfShape p hp
  obtain ⟨hlke', hlam, hcnk, hnst1⟩ := hemf hem
  obtain ⟨hcnb, hcr, -⟩ := cipher_facts p hp
  obtain ⟨hR2, hR4⟩ := rounds_facts p hp
  have h1 : p.beta = 1 := by
    rcases hβ with h | ⟨-, h⟩
    · exact h
    · rw [hem] at h; exact absurd h (by decide)
  have hks : key.data.size = 4 * p.nst := by rw [ByteArray.size_data, hkey]; omega
  obtain ⟨E, hE⟩ : ∃ E, E = expandKey p.cipher x := ⟨_, rfl⟩
  have hEs : E.size = 4 * p.nst * (p.rounds + 1) := by
    rw [hE, expandKey_size _ (by omega) (by rw [hcnk, hcnb, hcr]; nlinarith), hcnb, hcr]
  have hrec : (recordedStates p.cipher E key).data = concatBlocks
      (fun q => shiftRows p.cipher (subBytes (aesState p.cipher E key.data (2 * q + 1)))) (p.rounds / 2 - 1) := by
    rw [data_recordedStates, Shape.blockBytes, hcnb, map_range_get! key (by omega), hcr,
      show (p.rounds - 1) / 2 = p.rounds / 2 - 1 by omega]
  obtain ⟨D, hD⟩ : ∃ D, D = (p.extendWitness key x).data := ⟨_, rfl⟩
  have hDeq : D = key.data ++ (recordedStates p.cipher E key).data := by
    rw [hD]
    unfold extendWitness
    simp only [hem, ↓reduceIte, ← hE, ByteArray.data_append, ByteArray.data_extract]
    rw [Array.extract_eq_self_of_le (by omega)]
  have hrs : (recordedStates p.cipher E key).data.size = 4 * p.nst * (p.rounds / 2 - 1) := by
    rw [hrec, size_concatBlocks (fun q => size_shiftRows_subBytes hp _)]
  refine ⟨by rw [← hD, hDeq, Array.size_append, hks, hrs, hell, h1, hlenc, hlke']; omega, fun w hw => ?_⟩
  have hw' : w.val = bytesBits D := hD ▸ hw
  have hin : (w.extract 0 (32 * p.nst)).val = bytesBits key.data := by
    have := val_extract_of hw' (o' := 0) (n' := 32 * p.nst) 0 (4 * p.nst) rfl (by ring)
    rwa [Nat.zero_add, hDeq, ← hks, Array.extract_append_left, Array.extract_size] at this
  have hk : (Wires.ofBytes ⟨E.extract 0 ((p.rounds + 1) * (32 * p.nst / 8))⟩).val = bytesBits E := by
    rw [val_ofBytes, show (p.rounds + 1) * (32 * p.nst / 8) = E.size by
      rw [hEs, show 32 * p.nst / 8 = 4 * p.nst by omega]; ring,
      Array.extract_size]
  have hst : D.extract (p.lambda / 8) (p.lambda / 8 + 4 * p.nst * (p.rounds / 2 - 1)) = concatBlocks
      (fun q => shiftRows p.cipher (subBytes (aesState p.cipher E key.data (2 * q + 1)))) (p.rounds / 2 - 1) := by
    rw [← hrs, ← hrec, hDeq, extract_append_last _ _ (by omega)]
  obtain ⟨C, hC⟩ : ∃ C, C = addRoundKey p.cipher E p.rounds
      (shiftRows p.cipher (subBytes (aesState p.cipher E key.data (p.rounds - 1)))) := ⟨_, rfl⟩
  have hCs : C.size = 4 * p.nst := by
    rw [hC]; simp [addRoundKey, shiftRows, Shape.blockBytes, hcnb]
  have hy : (owf p key x).data = (C.zip key.data).map fun (u, v) => u ^^^ v := by
    unfold owf owfEm
    rw [hem, ite_pos_eq rfl]
    show ((encryptWithSchedule p.cipher (expandKey p.cipher x) key).data.zip key.data).map _ = _
    rw [← hE, encryptWithSchedule_eq, Shape.blockBytes, hcnb, hcr, map_range_get! key (by omega), ← hC]
  have hys : (owf p key x).data.size = 4 * p.nst := by rw [hy]; simp [hCs, hks]
  have hxor : xorBytes key.data (owf p key x).data = C := by
    apply Array.ext (by rw [size_xorBytes, hks, hCs])
    intro i h1 h2
    rw [size_xorBytes] at h1
    have hYi : (owf p key x).data[i]! = C[i]! ^^^ key.data[i]! := by
      rw [hy, getElem!_pos C i h2, getElem!_pos key.data i h1]
      simp only [getElem!_def, Array.getElem?_map]
      rw [getElem?_pos (C.zip key.data) i (by simp; omega)]
      simp
    rw [← getElem!_pos (xorBytes key.data (owf p key x).data) i (by rw [size_xorBytes]; exact h1),
      getElem!_xorBytes _ _ h1, hYi, ← getElem!_pos C i h2, UInt8.xor_comm C[i]!, ← UInt8.xor_assoc,
      UInt8.xor_self, UInt8.zero_xor]
  have hout : (((w.extract 0 (32 * p.nst)).addConst (Wires.ofBytes (owf p key x)).val).extract 0
      (32 * p.nst)).val = bytesBits C := by
    rw [val_ofBytes]
    have := val_extract_of (val_addConst (C := (owf p key x).data) hin (by rw [hks, hys])) (o' := 0) (n' := 32 * p.nst) 0 (4 * p.nst)
      rfl (by ring)
    rwa [Nat.zero_add, hxor, ← hCs, Array.extract_size] at this
  have hD00 : D[0]! = key.data[0]! := by
    rw [hDeq, getElem!_append_lt (by omega)]
  have hkb : (holdsSink p.field).deg2 True (Poly.mul p.proverCtx.F (w.poly 0) (w.poly 1)) := by
    refine ⟨trivial, keyBit_holds (field_wellFormed hp) hw' (by rw [hDeq]; simp; omega) ?_⟩
    rw [hD00]; exact hacc
  have hoff : w.extract p.lke p.lenc = w.extract (8 * (p.lambda / 8)) p.lenc := by
    rw [hlke']; congr 1; omega
  rw [owfConstraints_one _ _ _ _ _ _ h1, hem, ite_pos_eq rfl, ← hE, hoff]
  exact encBlock_complete hp hkb hw' hks hin hk (by rw [hEs]) hst (hC ▸ hout)

/-- **Completeness of the one-way function's circuit on bytes**: the extended witness of an
accepted key fills the witness's `ℓ` bits, and the constraints hold on its wires for the
input and the one-way function's output. -/
theorem owfConstraints_extendWitness (hp : p ∈ allParamSets) {key x : ByteArray}
    (hkey : key.size = p.lambda / 8) (hx : x.size = p.owfInputBytes) (hacc : keyAccepted key = true) :
    8 * (p.extendWitness key x).data.size = p.ell ∧ ∀ w : Wires,
      w.val = bytesBits (p.extendWitness key x).data →
        p.owfConstraints p.proverCtx (holdsSink p.field) True w x (owf p key x) := by
  -- FAEST-λ and FAEST-EM-λ separately.
  cases hem : p.em
  · exact owfConstraints_extendWitness_aes hp hem hkey (by rw [hx, owfInputBytes, hem]; rfl) hacc
  · exact owfConstraints_extendWitness_em hp hem hkey hacc

/-- The extended witness's bits as field elements. -/
noncomputable def extendedBits (p : ParamSet) (key x : ByteArray) : Fin p.ell → AdjoinRoot p.field.modulus :=
  fun i => p.field.elem (bytesBits (p.extendWitness key x).data)[i.1]!

/-- **Completeness of the one-way function's constraints**: the bits of the extended witness of
an accepted key satisfy every constraint polynomial for the input and the one-way function's
output. -/
theorem satisfies_extendedBits [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    {key x : ByteArray} (hkey : key.size = p.lambda / 8) (hx : x.size = p.owfInputBytes)
    (hacc : keyAccepted key = true) :
    Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.constraintPolys x (owf p key x))
      (p.extendedBits key x) := by
  -- The wires of the witness's bits with zero tags; the constraints' polynomials then vanish.
  obtain ⟨hs, hc⟩ := owfConstraints_extendWitness hp hkey hx hacc
  have hv : (bytesBits (p.extendWitness key x).data).size = p.ell := by rw [size_bytesBits, hs]
  have hb : ∀ i : ℕ, (bytesBits (p.extendWitness key x).data)[i]! ≤ 1 := fun i => by
    rw [getElem!_bytesBits_eq]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have h := (owfConstraints_holds_iff_eval (w := ⟨bytesBits (p.extendWitness key x).data,
    Array.replicate p.ell 0⟩) hp hv (by simp) hb x (owf p key x)).1 (hc _ rfl)
  intro k
  simpa [extendedBits] using h k

/-- Every constraint has degree 2 or 7, so at most 7. -/
theorem constraintDegree_le (x y : ByteArray) (j : Fin (p.constraintCount x y)) :
    p.constraintDegree x y j ≤ 7 := by
  unfold constraintDegree; split <;> omega

/-- **Every constraint polynomial has total degree at most 7.** -/
theorem totalDegree_constraintPolys_le [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    (x y : ByteArray) (j : Fin (p.constraintCount x y)) :
    (p.constraintPolys x y j).totalDegree ≤ 7 :=
  -- The bound of the symbolic run, on wires of zeros.
  ((toPolynomial_owfConstraintList hp (w := ⟨Array.replicate p.ell 0, Array.replicate p.ell 0⟩)
    (by simp) (by simp) (fun i => by
      by_cases hi : i < p.ell
      · rw [getElem!_pos _ i (by simpa using hi)]; simp
      · rw [getElem!_neg _ i (by simpa using hi)]; exact Nat.zero_le 1) x y j).2.2).trans
    (constraintDegree_le x y j)

end ParamSet
end FAEST
