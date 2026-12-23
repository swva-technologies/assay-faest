/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.DomainSigner

/-!
# The per-signature swap: gate hashes and the pointwise swap

The pieces of the step that turns the real signer into the dummy-witness signer (witness `w0`,
the verifier's `ã₀`), one signature at a time.

* `ParamSet.gvTable`, `ParamSet.gateValues_gvTable`: a table of `H5` holding given gate hashes;
  `ParamSet.gvPhase_eq_a0Phase`: the honest signer's phase is the verifier's-`ã₀` phase there.
* `ParamSet.viewShift`, `ParamSet.treeViewHybrid_viewShift_evalDistEq`: moving the hidden leaves'
  expansions and the root's high bits keeps the hybrid view's law; the batch vector commitment
  ignores the move (`ParamSet.bavcRun_viewShift`).
* `ParamSet.shiftR`, `ParamSet.swapShifts`, `ParamSet.gateKey_shiftR`: the leaves' expansions with
  the hidden leaves moved, the masks' shifts the swap calls for, and the verifier's gate points,
  which the move keeps.
* `ParamSet.gvPhase_eq_swapped`: **the swap, pointwise**: with `u_λ` and the swapped `u_λ`
  nonzero, the dummy-witness signer on the moved view, with the other gate hashes moved by `S`,
  gives the real signer's signature pieces.
* `ParamSet.run_gateQueries_shiftR_evalDistEq`: in the domain game, the gate queries of the moved
  view with the derivation mask moved by `L`'s first `λ` bits are the real ones with each other
  hash moved by `S`, in distribution.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec
namespace FAEST
open Crt
variable (p : ParamSet) (t : Crt.Tables)

/-- Whether gate `e`'s verifier point is the prover's second point. -/
def ParamSet.gatePar (chall3 : ByteArray) (e : ℕ) : Bool :=
  parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind))

/-- Gate `e`'s hash at the verifier's point, read from the gate hashes `gv`. -/
def ParamSet.kSide (chall3 : ByteArray) (gv : Array (ℕ × ℕ)) (e : ℕ) : ℕ :=
  if p.gatePar t chall3 e then gv[e]!.2 else gv[e]!.1

/-- Gate `e`'s hash at the other point, read from the gate hashes `gv`. -/
def ParamSet.oSide (chall3 : ByteArray) (gv : Array (ℕ × ℕ)) (e : ℕ) : ℕ :=
  if p.gatePar t chall3 e then gv[e]!.1 else gv[e]!.2

/-- Two bytes holding `x`. -/
def h5OutOf (x : ℕ) : H5Out := ⟨bytesOf x 2, by simp [bytesOf, Assay.size_toLE]⟩

/-- **A table of `H5` holding the gate hashes `gv`**: at each gate's verifier point its `kSide`,
at the other point its `oSide`. -/
def ParamSet.gvTable (iv chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) :
    p.H5In → H5Out :=
  p.h5Override (p.h5Override (fun _ => h5OutOf 0) iv (p.gateKey t chall3 sv)
    fun e => h5OutOf (p.kSide t chall3 gv e)) iv (fun e => p.gateKey t chall3 sv e ^^^ p.uLam sv)
    fun e => h5OutOf (p.oSide t chall3 gv e)

/-- The bits of a 16-bit hash written as bytes. -/
theorem bitsOf_h5OutOf {x : ℕ} (hx : x < 2 ^ 16) : bitsOf (h5OutOf x).1 = x := by
  simp only [h5OutOf, bitsOf, bytesOf]
  exact Assay.ofLE_toLE (by simpa using hx)

/-- **Gate hashes read from their two sides**: a table answering each gate's verifier point by
`kSide` and the other point by `oSide` has gate hashes `gv`. -/
theorem ParamSet.gateValues_eq_of_sides (g : p.H5In → H5Out) (iv : ByteArray) (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ))
    (hsize : gv.size = p.nMult)
    (hk : ∀ e < p.nMult, p.gateHashWith (p.hash5Of g) iv e (p.gateKey t chall3 sv e) =
      p.kSide t chall3 gv e)
    (ho : ∀ e < p.nMult, p.gateHashWith (p.hash5Of g) iv e
      (p.gateKey t chall3 sv e ^^^ p.uLam sv) = p.oSide t chall3 gv e) :
    p.gateValues (p.hash5Of g) t iv sv = gv := by
  refine Array.ext (by simp [ParamSet.gateValues, hsize]) fun e h1 h2 => ?_
  have he : e < p.nMult := by simpa [ParamSet.gateValues] using h1
  have hge := p.gateValues_getElem! t (p.hash5Of g) iv sv he
  rw [getElem!_pos _ e h1] at hge
  rw [hge]
  have hk := hk e he
  have ho := ho e he
  unfold ParamSet.gateKey at hk ho
  simp only [ParamSet.kSide, ParamSet.oSide, ParamSet.gatePar] at hk ho
  rw [getElem!_pos gv e h2] at hk ho
  by_cases hpar : parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) = true
  · simp only [hpar, ↓reduceIte, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hk ho
    rw [ho, hk]
  · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hk ho
    rw [ho, hk]

/-- A gate's two points differ when `u' ≠ 0`. -/
theorem ParamSet.gateKey_ne_xor (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (u : ℕ) (hu : u ≠ 0)
    (e : ℕ) : p.gateKey t chall3 sv e ≠ p.gateKey t chall3 sv e ^^^ u := fun h => by
  apply hu
  have := congrArg (p.gateKey t chall3 sv e ^^^ ·) h
  simp only [Nat.xor_self, ← Nat.xor_assoc, Nat.zero_xor] at this
  exact this.symm

/-- The table at gate `e`'s verifier point: its `kSide`. -/
theorem ParamSet.bitsOf_gvTable_key {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ))
    (hgv : ∀ e < p.nMult, gv[e]!.1 < 2 ^ 16 ∧ gv[e]!.2 < 2 ^ 16) (hn : p.nMult ≤ 2 ^ 32)
    (hK : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)))
    (hU : p.uLam sv < 2 ^ (8 * (p.lambda / 8))) (hne : p.uLam sv ≠ 0) {e : ℕ} (he : e < p.nMult) :
    bitsOf (p.gvTable t iv chall3 sv gv ⟨p.h5Point iv e (p.gateKey t chall3 sv e),
      p.size_h5Point hiv e _⟩).1 = p.kSide t chall3 gv e := by
  have hO : ∀ e < p.nMult, p.gateKey t chall3 sv e ^^^ p.uLam sv < 2 ^ (8 * (p.lambda / 8)) :=
    fun e he => Nat.xor_lt_two_pow (hK e he) hU
  unfold ParamSet.gvTable
  rw [p.h5Override_h5Point _ hiv _ _ hn hO he (hK e he),
    p.h5Override_h5Point _ hiv _ _ hn hK he (hK e he)]
  simp only [p.gateKey_ne_xor t chall3 sv _ hne e, ↓reduceIte]
  refine bitsOf_h5OutOf ?_
  unfold ParamSet.kSide; split <;> [exact (hgv e he).2; exact (hgv e he).1]

/-- The table at gate `e`'s other point: its `oSide`. -/
theorem ParamSet.bitsOf_gvTable_other {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ))
    (hgv : ∀ e < p.nMult, gv[e]!.1 < 2 ^ 16 ∧ gv[e]!.2 < 2 ^ 16) (hn : p.nMult ≤ 2 ^ 32)
    (hK : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)))
    (hU : p.uLam sv < 2 ^ (8 * (p.lambda / 8))) {e : ℕ} (he : e < p.nMult) :
    bitsOf (p.gvTable t iv chall3 sv gv ⟨p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv),
      p.size_h5Point hiv e _⟩).1 = p.oSide t chall3 gv e := by
  have hO : ∀ e < p.nMult, p.gateKey t chall3 sv e ^^^ p.uLam sv < 2 ^ (8 * (p.lambda / 8)) :=
    fun e he => Nat.xor_lt_two_pow (hK e he) hU
  unfold ParamSet.gvTable
  rw [p.h5Override_h5Point _ hiv _ _ hn hO he (hO e he)]
  simp only [↓reduceIte]
  refine bitsOf_h5OutOf ?_
  unfold ParamSet.oSide; split <;> [exact (hgv e he).1; exact (hgv e he).2]

/-- **The table holds the gate hashes**: with distinct points (`u' ≠ 0`), the gate hashes of
`gvTable` are `gv`. -/
theorem ParamSet.gateValues_gvTable {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ))
    (hsize : gv.size = p.nMult) (hgv : ∀ e < p.nMult, gv[e]!.1 < 2 ^ 16 ∧ gv[e]!.2 < 2 ^ 16)
    (hn : p.nMult ≤ 2 ^ 32)
    (hK : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)))
    (hU : p.uLam sv < 2 ^ (8 * (p.lambda / 8))) (hne : p.uLam sv ≠ 0) :
    p.gateValues (p.hash5Of (p.gvTable t iv chall3 sv gv)) t iv sv = gv := by
  have hO : ∀ e < p.nMult, p.gateKey t chall3 sv e ^^^ p.uLam sv < 2 ^ (8 * (p.lambda / 8)) :=
    fun e he => Nat.xor_lt_two_pow (hK e he) hU
  refine p.gateValues_eq_of_sides t _ iv chall3 sv gv hsize (fun e he => ?_) fun e he => ?_
  · rw [p.gateHashWith_hash5Of _ hiv]
    exact p.bitsOf_gvTable_key t hiv chall3 sv gv hgv hn hK hU hne he
  · rw [p.gateHashWith_hash5Of _ hiv]
    exact p.bitsOf_gvTable_other t hiv chall3 sv gv hgv hn hK hU he

/-- Entry `e` of the moved gate hashes is the entry moved by `S e` on its other side. -/
theorem ParamSet.shiftGv_getElem! (chall3 : ByteArray) (S : ℕ → ℕ) (gv : Array (ℕ × ℕ))
    (hsize : gv.size = p.nMult) {e : ℕ} (he : e < p.nMult) :
    (p.shiftGv t chall3 S gv)[e]! = p.shiftPair t chall3 S e gv[e]! := by
  unfold ParamSet.shiftGv
  rw [getElem!_pos _ e (by simp [hsize, he]), getElem!_pos gv e (by omega)]
  simp

/-- Moving the gate hashes keeps their number. -/
theorem ParamSet.size_shiftGv (chall3 : ByteArray) (S : ℕ → ℕ) (gv : Array (ℕ × ℕ))
    (hsize : gv.size = p.nMult) : (p.shiftGv t chall3 S gv).size = p.nMult := by
  simp [ParamSet.shiftGv, hsize]

/-- Moving the other sides keeps the key sides. -/
theorem ParamSet.kSide_shiftGv (chall3 : ByteArray) (S : ℕ → ℕ) (gv : Array (ℕ × ℕ))
    (hsize : gv.size = p.nMult) {e : ℕ} (he : e < p.nMult) :
    p.kSide t chall3 (p.shiftGv t chall3 S gv) e = p.kSide t chall3 gv e := by
  simp only [ParamSet.kSide, p.shiftGv_getElem! t chall3 S gv hsize he, ParamSet.shiftPair,
    ParamSet.gatePar]
  split <;> simp_all

/-- Moving the other sides moves each by `S e`. -/
theorem ParamSet.oSide_shiftGv (chall3 : ByteArray) (S : ℕ → ℕ) (gv : Array (ℕ × ℕ))
    (hsize : gv.size = p.nMult) {e : ℕ} (he : e < p.nMult) :
    p.oSide t chall3 (p.shiftGv t chall3 S gv) e = p.oSide t chall3 gv e ^^^ S e := by
  simp only [ParamSet.oSide, p.shiftGv_getElem! t chall3 S gv hsize he, ParamSet.shiftPair,
    ParamSet.gatePar]
  split <;> simp_all

/-- **The swapped table's gate hashes**: overriding each gate's point `K_e ⊕ u'_2` of a table
holding `gv` (at `K_e ⊕ u'_1`) by its hash moved by `S e`, the gate hashes for a prover with the
same verifier points and `u'_2 ≠ 0` are `gv` with each other hash moved: `shiftGv`. -/
theorem ParamSet.gateValues_override_gvTable {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv sv' : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) (S : ℕ → ℕ)
    (hsize : gv.size = p.nMult) (hgv : ∀ e < p.nMult, gv[e]!.1 < 2 ^ 16 ∧ gv[e]!.2 < 2 ^ 16)
    (hS : ∀ e, S e < 2 ^ 16) (hn : p.nMult ≤ 2 ^ 32)
    (hgk : ∀ e < p.nMult, p.gateKey t chall3 sv' e = p.gateKey t chall3 sv e)
    (hK : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)))
    (hU : p.uLam sv < 2 ^ (8 * (p.lambda / 8))) (hU' : p.uLam sv' < 2 ^ (8 * (p.lambda / 8)))
    (hne : p.uLam sv ≠ 0) (hne' : p.uLam sv' ≠ 0) :
    let g := p.gvTable t iv chall3 sv gv
    let g' := p.h5Override g iv (fun e => p.gateKey t chall3 sv e ^^^ p.uLam sv') (fun e =>
      ⟨bytesOf (bitsOf (g ⟨p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv),
        p.size_h5Point hiv e _⟩).1 ^^^ S e) 2, by simp [bytesOf, Assay.size_toLE]⟩)
    p.gateValues (p.hash5Of g') t iv sv' = p.shiftGv t chall3 S gv := by
  intro g g'
  have hO' : ∀ e < p.nMult, p.gateKey t chall3 sv e ^^^ p.uLam sv' < 2 ^ (8 * (p.lambda / 8)) :=
    fun e he => Nat.xor_lt_two_pow (hK e he) hU'
  have hO : ∀ e < p.nMult, p.gateKey t chall3 sv e ^^^ p.uLam sv < 2 ^ (8 * (p.lambda / 8)) :=
    fun e he => Nat.xor_lt_two_pow (hK e he) hU
  have hg := p.gateValues_gvTable t hiv chall3 sv gv hsize hgv hn hK hU hne
  refine p.gateValues_eq_of_sides t _ iv chall3 sv' _ (p.size_shiftGv t chall3 S gv hsize)
    (fun e he => ?_) fun e he => ?_
  · rw [hgk e he, p.kSide_shiftGv t chall3 S gv hsize he, p.gateHashWith_hash5Of _ hiv]
    simp only [g']
    rw [p.h5Override_h5Point _ hiv _ _ hn hO' he (hK e he)]
    simp only [p.gateKey_ne_xor t chall3 sv _ hne' e, ↓reduceIte]
    exact p.bitsOf_gvTable_key t hiv chall3 sv gv hgv hn hK hU hne he
  · rw [hgk e he, p.oSide_shiftGv t chall3 S gv hsize he, p.gateHashWith_hash5Of _ hiv]
    simp only [g']
    rw [p.h5Override_h5Point _ hiv _ _ hn hO' he (hO' e he)]
    simp only [↓reduceIte, g]
    rw [p.bitsOf_gvTable_other t hiv chall3 sv gv hgv hn hK hU he]
    simp only [bitsOf, bytesOf]
    refine Assay.ofLE_toLE ?_
    have h1 : p.oSide t chall3 gv e < 2 ^ 16 := by
      unfold ParamSet.oSide; split <;> [exact (hgv e he).1; exact (hgv e he).2]
    simpa using Nat.xor_lt_two_pow h1 (hS e)

/-- **The honest signer's phase is the verifier's-`ã_0` phase**: for an accepted key, the pieces
with the prover's `a_0` are those with the verifier's `ã_0` at the verifier's gate hashes. -/
theorem ParamSet.gvPhase_eq_a0Phase (hp : p ∈ allParamSets) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) (hash5 : ByteArray → ByteArray)
    (sk mu ivPre hi iv : ByteArray) (bavc : Bavc) (sv : Array ℕ × Array ℕ)
    (hsv : sv.2.size = ∑ i ∈ range p.tau, p.depth i)
    (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (g : Option (ByteArray × ℕ)) :
    p.gvPhase t sk mu ivPre hi bavc sv (p.gateValues hash5 t iv sv) g =
      p.a0Phase t
        (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
          (sk.extract 0 p.owfInputBytes)) (sk.extract 0 p.owfInputBytes)
        (owf p (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
          (sk.extract 0 p.owfInputBytes)) mu ivPre hi bavc sv (p.gateValues hash5 t iv sv)
        (p.keyValues hash5 t iv (p.qRowsOf ((g.map Prod.fst).getD ByteArray.empty)
          (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv)) g := by
  -- Only the third piece differs, and `honest_a0` equates it.
  have : Fact (Irreducible p.field.modulus) := ⟨irreducible_field hp⟩
  unfold ParamSet.gvPhase ParamSet.a0Phase
  simp only
  refine congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk ?_ rfl))
  funext c1 c2
  congr 3
  set chall3 := (g.map Prod.fst).getD ByteArray.empty
  have hQ := rowsCorrelated_qRowsOf p chall3
    (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv hsv
  have := honest_a0 hp htab hcrt hbasis hshape hash5 hi bavc iv sv _ chall3 c2 hQ
    (key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
    (owfIn := sk.extract 0 p.owfInputBytes) (by simp [hsk]) (by simp [hsk]) hacc
  simp only at this
  rw [this]

/-- The gate hashes at the verifier's points, read from `gv`. -/
def ParamSet.kSides (chall3 : ByteArray) (gv : Array (ℕ × ℕ)) : Array ℕ :=
  (Array.range p.nMult).map (p.kSide t chall3 gv)

/-- **The verifier's gate hashes from the table holding `gv`** are its `kSides`, for rows `Q`
whose gate points are the prover's verifier points. -/
theorem ParamSet.keyValues_gvTable {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) (Q : Array ℕ)
    (hgv : ∀ e < p.nMult, gv[e]!.1 < 2 ^ 16 ∧ gv[e]!.2 < 2 ^ 16) (hn : p.nMult ≤ 2 ^ 32)
    (hK : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)))
    (hU : p.uLam sv < 2 ^ (8 * (p.lambda / 8))) (hne : p.uLam sv ≠ 0)
    (hQ : ∀ e < p.nMult, p.gateKey t chall3 sv e = p.gateLeft t Q e) :
    p.keyValues (p.hash5Of (p.gvTable t iv chall3 sv gv)) t iv Q = p.kSides t chall3 gv := by
  unfold ParamSet.keyValues ParamSet.kSides
  refine Array.ext (by simp) fun e h1 _ => ?_
  have he : e < p.nMult := by simpa using h1
  simp only [Array.getElem_map, Array.getElem_range]
  rw [← hQ e he, p.gateHashWith_hash5Of _ hiv]
  exact p.bitsOf_gvTable_key t hiv chall3 sv gv hgv hn hK hU hne he

/-- Two bytes read as a number below `2^16`. -/
theorem bitsOf_lt_of_size {b : ByteArray} (hb : b.size = 2) : bitsOf b < 2 ^ 16 := by
  have := Assay.ofLE_lt b
  rw [hb] at this
  simpa [bitsOf] using this

/-- **The gate queries' outputs** are `nMult` pairs of 16-bit hashes. -/
theorem ParamSet.gateQueries_support (sec : ℕ) (iv chall3 : ByteArray) (sv : Array ℕ × Array ℕ)
    {gv : Array (ℕ × ℕ)} (hgv : gv ∈ support (p.gateQueries t sec iv chall3 sv)) :
    gv.size = p.nMult ∧ ∀ e < p.nMult, gv[e]!.1 < 2 ^ 16 ∧ gv[e]!.2 < 2 ^ 16 := by
  unfold ParamSet.gateQueries at hgv
  split at hgv
  · simp only [support_map, Set.mem_image] at hgv
    obtain ⟨outs, hout, rfl⟩ := hgv
    obtain ⟨h1, h2⟩ := length_forall_of_mem_support_mapM _
      (fun x : ℕ × ℕ => x.1 < 2 ^ 16 ∧ x.2 < 2 ^ 16) (fun e y hy => by
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨hK, -, hO, -, rfl⟩ := hy
        have a := bitsOf_lt_of_size hK.2
        have b := bitsOf_lt_of_size hO.2
        split <;> exact ⟨by assumption, by assumption⟩) _ outs hout
    refine ⟨by simpa using h1, fun e he => ?_⟩
    rw [getElem!_pos _ e (by simpa [h1] using he)]
    exact h2 _ (by simp)
  · simp only [support_pure, Set.mem_singleton_iff] at hgv
    subst hgv
    refine ⟨by simp [ParamSet.gateValues], fun e he => ?_⟩
    rw [p.gateValues_getElem! t _ iv sv he]
    simp [ParamSet.gateHashWith, bitsOf, Assay.ofLE]

/-- **The view shift**: the hidden leaves' expansions masked by `x`, the root's high bits by
`A`. -/
def ParamSet.viewShift (hidden : Array ℕ) (x : ℕ → ℕ) (A : ℕ) (V : TreeView p.TreeKey ByteArray) :
    TreeView p.TreeKey ByteArray :=
  TreeView.mapAt 0 (xorOuts A) (p.maskExps (p.hiddenMasks hidden x) V)

/-- **The view shift keeps the hybrid view's distribution**, for masks in range and a depth
past the hidden leaves. -/
theorem ParamSet.treeViewHybrid_viewShift_evalDistEq (hp : p ∈ allParamSets) {D : ℕ}
    (z : ByteArray × Array ℕ × ByteArray) (hvalid : ∀ i < p.tau, z.2.1[i]! < p.width i)
    (hD : ∀ i < p.tau, Nat.log 2 (2 * p.posInTree i z.2.1[i]! + 2) < D)
    {x : ℕ → ℕ} (hx : ∀ i < p.tau, x i < 2 ^ (8 * p.voleBytes)) {A : ℕ}
    (hA : A < 2 ^ (8 * p.hiBytes)) :
    p.viewShift z.2.1 x A <$> p.treeViewHybrid D z =ᵈ p.treeViewHybrid D z := by
  have htau := (tau_pos_two_le_leaves p hp).1
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hD 0 htau)
  unfold ParamSet.treeViewHybrid
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  have h1 := p.hybridView_maskExps_evalDistEq hp z.1 z.2.1 z.2.2 (D := D) (p.hiddenMasks z.2.1 x)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      have hi := List.mem_range.1 hi
      exact ⟨p.posInTree_lt hi (hvalid i hi), p.posInTree_ge i _, hD i hi, hx i hi⟩) k
  have h2 := p.hybridView_mapAt_root_evalDistEq hp z.1 z.2.1 z.2.2 hD0 hA k
  have h3 := h1.map (TreeView.mapAt 0 (xorOuts A))
  rw [Functor.map_map] at h3
  exact h3.trans h2

/-- The view shift leaves the leaves' commitments. -/
theorem ParamSet.viewLeaves_viewShift (hp : p ∈ allParamSets) (iv : ByteArray) (hidden : Array ℕ)
    (x : ℕ → ℕ) (A : ℕ) (V : TreeView p.TreeKey ByteArray) (uhash : ByteArray) {i : ℕ}
    (hi : i < p.tau) :
    p.viewLeaves iv hidden (p.viewShift hidden x A V) uhash i = p.viewLeaves iv hidden V uhash i := by
  rw [ParamSet.viewShift, p.viewLeaves_mapAt_root hp, p.viewLeaves_maskExps iv hidden x V uhash hi]

/-- The view shift leaves the nodes off the hidden paths. -/
theorem ParamSet.viewNodes_viewShift (iv : ByteArray) (hidden : Array ℕ) (x : ℕ → ℕ) (A : ℕ)
    (V : TreeView p.TreeKey ByteArray) :
    p.viewNodes iv hidden (p.viewShift hidden x A V) = p.viewNodes iv hidden V := by
  rw [ParamSet.viewShift, p.viewNodes_mapAt_root, p.viewNodes_maskExps]

/-- The view shift moves the root's high bits by `A`. -/
theorem ParamSet.viewHi_viewShift (hp : p ∈ allParamSets) {V : TreeView p.TreeKey ByteArray} {b : ByteArray}
    (hidden : Array ℕ) (x : ℕ → ℕ) (hb : (V 0).2 = [b]) (hbs : b.size = p.hiBytes) (A : ℕ) :
    p.viewHi (p.viewShift hidden x A V) = bytesOf (bitsOf (p.viewHi V) ^^^ A) p.hiBytes := by
  have h0 : (p.maskExps (p.hiddenMasks hidden x) V 0) = V 0 := p.maskExps_hiddenMasks_zero hp V
  rw [ParamSet.viewShift, p.viewHi_mapAt_root (by rw [h0, hb]) hbs, p.viewHi_maskExps hp]

/-- The batch vector commitment reads only the commitments and the nodes off the hidden paths,
so the view shift leaves it. -/
theorem ParamSet.bavcViewBy_viewShift {m : Type → Type} [Monad m]
    (byteQ : (q : _) → m (p.byteSpec.Range q)) (hp : p ∈ allParamSets) (iv : ByteArray)
    (hidden : Array ℕ) (uhash : ByteArray) (x : ℕ → ℕ) (A : ℕ) (V : TreeView p.TreeKey ByteArray) :
    p.bavcViewBy byteQ iv hidden uhash (p.viewShift hidden x A V) =
      p.bavcViewBy byteQ iv hidden uhash V := by
  unfold ParamSet.bavcViewBy
  have ht : (List.range p.tau).map (p.viewLeaves iv hidden (p.viewShift hidden x A V) uhash) =
      (List.range p.tau).map (p.viewLeaves iv hidden V uhash) :=
    List.map_congr_left fun i hi => p.viewLeaves_viewShift hp iv hidden x A V uhash
      (List.mem_range.1 hi)
  rw [ht, p.viewNodes_viewShift]

/-- The view shift leaves the signer's batch vector commitment run. -/
theorem ParamSet.bavcRun_viewShift (hp : p ∈ allParamSets) (s : p.TreeSignerState) (x : ℕ → ℕ)
    (A : ℕ) (V : TreeView p.TreeKey ByteArray) :
    p.bavcRun s (p.viewShift (p.grindHidden s.1.1) x A V) = p.bavcRun s V := by
  unfold ParamSet.bavcRun
  rw [p.bavcViewBy_viewShift _ hp]

/-- The leaves' expansions with tree `i`'s hidden leaf (of `chall_3`) moved by `x i`. -/
def ParamSet.shiftR (chall3 : ByteArray) (r : ℕ → Array ℕ) (x : ℕ → ℕ) : ℕ → Array ℕ := fun i =>
  (r i).setIfInBounds (p.decodeChallenge chall3)[i]! ((r i)[(p.decodeChallenge chall3)[i]!]! ^^^ x i)

/-- Moving a hidden leaf keeps each tree's number of expansions. -/
theorem ParamSet.size_shiftR (chall3 : ByteArray) (r : ℕ → Array ℕ) (x : ℕ → ℕ) (i : ℕ) :
    (p.shiftR chall3 r x i).size = (r i).size := by
  simp [ParamSet.shiftR]

/-- Two moves of the hidden leaves are one, by the XOR of the masks. -/
theorem ParamSet.shiftR_shiftR (chall3 : ByteArray) (r : ℕ → Array ℕ) (x y : ℕ → ℕ) :
    p.shiftR chall3 (p.shiftR chall3 r x) y = p.shiftR chall3 r (fun i => x i ^^^ y i) := by
  funext i
  unfold ParamSet.shiftR
  by_cases h : (p.decodeChallenge chall3)[i]! < (r i).size
  · refine Array.ext (by simp) fun j h1 h2 => ?_
    by_cases hj : (p.decodeChallenge chall3)[i]! = j
    · subst hj
      simp [getElem!_pos, h, Nat.xor_assoc]
    · rw [Array.getElem_setIfInBounds, Array.getElem_setIfInBounds, Array.getElem_setIfInBounds]
      all_goals first | simp [hj] | simpa using h1
      simpa using h2
  · have h' : ¬ (p.decodeChallenge chall3)[i]! < ((r i).setIfInBounds (p.decodeChallenge chall3)[i]!
        ((r i)[(p.decodeChallenge chall3)[i]!]! ^^^ x i)).size := by simpa using h
    simp [Array.setIfInBounds, h]

/-- The witness coefficients `Z` of a prover: the OWF proof's coefficients on the lifted rows,
without masks. -/
def ParamSet.zOf (w owfIn owfOut : ByteArray) (sv : Array ℕ × Array ℕ) (c2 : p.ChallengeRest) :
    ℕ → ℕ := fun d =>
  (p.proveOwf w (p.liftColumns t (columnsOf sv.2 p.ellHat)) #[] #[] owfIn owfOut c2.1)[d]!

/-- **Moves of the hidden leaves with no low bits keep the coefficients**: the lifted rows read
only the low `ℓ` bits of each row. -/
theorem ParamSet.zOf_shiftR (w owfIn owfOut chall3 : ByteArray) (r : ℕ → Array ℕ)
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) (y : ℕ → ℕ)
    (hy : ∀ i, ∀ x < p.ell, (y i).testBit x = false) (c2 : p.ChallengeRest) :
    p.zOf t w owfIn owfOut (p.smallVolesOf (p.shiftR chall3 r y)) c2 =
      p.zOf t w owfIn owfOut (p.smallVolesOf r) c2 := by
  obtain ⟨hs', -, hv'⟩ := smallVolesOf_shift p chall3 r hr y
  change (p.smallVolesOf (p.shiftR chall3 r y)).2.size = _ at hs'
  change ∀ i < p.tau, ∀ d < p.depth i, (p.smallVolesOf (p.shiftR chall3 r y)).2[_]! = _ at hv'
  obtain ⟨hs, -, -⟩ := smallVolesOf_spec p r hr
  have hrows : p.liftColumns t (columnsOf (p.smallVolesOf (p.shiftR chall3 r y)).2 p.ellHat) =
      p.liftColumns t (columnsOf (p.smallVolesOf r).2 p.ellHat) := by
    refine liftColumns_congr_low p t _ _ (by rw [hs']; exact hs.symm) fun k hk x hx => ?_
    rw [hs] at hk
    obtain ⟨i, hi, d, hd, rfl⟩ := exists_block p.depth p.tau k hk
    rw [hv' i hi d hd]
    split_ifs <;> simp [Nat.testBit_xor, hy i x hx]
  unfold ParamSet.zOf
  rw [hrows]

/-- The masks' shift has no low `ℓ` bits. -/
theorem ParamSet.testBit_maskShift_low (ρ : ℕ → ℕ) (i : ℕ) {x : ℕ} (hx : x < p.ell) :
    (p.maskShift ρ i).testBit x = false := by
  unfold ParamSet.maskShift; simp [Nat.testBit_shiftLeft, hx]

/-- The masks' shift fits the VOLE output. -/
theorem ParamSet.maskShift_lt (ρ : ℕ → ℕ) (i : ℕ) : p.maskShift ρ i < 2 ^ (8 * p.voleBytes) := by
  have hF : ∀ m < nMaskCount, slice (ρ m) (bitBlockOff p.depth i) (p.depth i) < 2 ^ p.depth 0 :=
    fun m _ => lt_of_lt_of_le (by unfold slice; exact Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by omega) (depth_le_depth_zero p i))
  have hb := bitBlocks_lt (w := fun _ => p.depth 0) hF
  unfold ParamSet.maskShift
  rw [Nat.shiftLeft_eq]
  calc _ < 2 ^ bitBlockOff (fun _ => p.depth 0) nMaskCount * 2 ^ p.ell :=
        Nat.mul_lt_mul_of_pos_right hb (by positivity)
    _ = 2 ^ p.ellHat := by
        rw [← pow_add]; congr 1
        simp only [bitBlockOff, sum_const, card_range, smul_eq_mul, ParamSet.ellHat]; ring
    _ ≤ 2 ^ (8 * p.voleBytes) := Nat.pow_le_pow_right (by omega) (by unfold ParamSet.voleBytes; omega)

/-- The grinding blocks of the masks fit the root's high bytes. -/
theorem ParamSet.hiSum_lt {η : ℕ → ℕ} (hη : ∀ m < nMaskCount, η m < 2 ^ p.wGrind) :
    bitBlocks (fun _ => p.wGrind) η nMaskCount < 2 ^ (8 * p.hiBytes) := by
  refine lt_of_lt_of_le (bitBlocks_lt hη) (Nat.pow_le_pow_right (by omega) ?_)
  simp only [bitBlockOff, sum_const, card_range, smul_eq_mul, ParamSet.hiBytes]
  omega

/-- The bits of `w ⊕ w_0`. -/
def witnessDiff (w w0 : ByteArray) : ℕ := bitsOf w ^^^ bitsOf w0

/-- **The swap's mask shifts `δ`**, read from the expansions `rW` of the `L`-moved view: the
coefficients of the real prover (`rW` moved back by `L`) and of the swapped one (`rW`). -/
noncomputable def ParamSet.swapShifts (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut chall3 : ByteArray) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (rW : ℕ → Array ℕ) : ℕ → ℕ :=
  p.swapDelta hp c1.1
    (p.zOf t w owfIn owfOut (p.smallVolesOf (p.shiftR chall3 rW fun _ => witnessDiff w w0)) c2)
    (p.zOf t w0 owfIn owfOut (p.smallVolesOf rW) c2)
    (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) (witnessDiff w w0)

/-- **The swap's shifts are invariant** under moves of the hidden leaves with no low bits. -/
theorem ParamSet.swapShifts_shiftR (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut chall3 : ByteArray) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (rW : ℕ → Array ℕ) (hr : ∀ i < p.tau, (rW i).size = 2 ^ p.depth i) (y : ℕ → ℕ)
    (hy : ∀ i, ∀ x < p.ell, (y i).testBit x = false) :
    p.swapShifts t hp w w0 owfIn owfOut chall3 c1 c2 (p.shiftR chall3 rW y) =
      p.swapShifts t hp w w0 owfIn owfOut chall3 c1 c2 rW := by
  unfold ParamSet.swapShifts
  have hL : p.shiftR chall3 (p.shiftR chall3 rW y) (fun _ => witnessDiff w w0) =
      p.shiftR chall3 (p.shiftR chall3 rW fun _ => witnessDiff w w0) y := by
    rw [p.shiftR_shiftR, p.shiftR_shiftR]
    congr 1; funext i; exact Nat.xor_comm _ _
  have hrL : ∀ i < p.tau, (p.shiftR chall3 rW (fun _ => witnessDiff w w0) i).size =
      2 ^ p.depth i := fun i hi => by rw [p.size_shiftR]; exact hr i hi
  rw [hL, p.zOf_shiftR t w owfIn owfOut chall3 _ hrL y hy c2,
    p.zOf_shiftR t w0 owfIn owfOut chall3 rW hr y hy c2]

/-- **A view of the right shape**: each hidden leaf's expansion one string of `voleBytes`
bytes, the root's high bits one string of `hiBytes` bytes. -/
def ParamSet.ViewSized (hidden : Array ℕ) (V : TreeView p.TreeKey ByteArray) : Prop :=
  (∀ i < p.tau, ∃ c b, (V (p.expNode (p.posInTree i hidden[i]!))).2 = p.expList c b ∧
    b.size = p.voleBytes) ∧
    ∃ b, (V 0).2 = [b] ∧ b.size = p.hiBytes

/-- Views of the hybrid tree have the right shape. -/
theorem ParamSet.viewSized_of_mem (hp : p ∈ allParamSets) {D : ℕ} {iv uhash : ByteArray}
    {hidden : Array ℕ} (hvalid : ∀ i < p.tau, hidden[i]! < p.width i)
    {V : TreeView p.TreeKey ByteArray} (hV : V ∈ support (p.treeViewHybrid D (iv, hidden, uhash))) :
    p.ViewSized hidden V := by
  have hv : ∀ i < p.tau, p.posInTree i hidden[i]! < 2 * p.leaves - 1 :=
    fun i hi => p.posInTree_lt hi (hvalid i hi)
  have hpc := p.parentClosed_hiddenPaths hv (leaves_lt_climbFuel p hp)
  exact ⟨fun i hi => p.exists_hiddenExp_of_mem_treeViewHybrid hp hpc hV (hv i hi)
    (p.posInTree_ge i _) (p.hiddenPaths_leaf hv hi), p.exists_hi_of_mem_treeViewHybrid hp hpc hV hv⟩

/-- The hidden leaves sit at distinct nodes. -/
theorem ParamSet.nodup_hiddenMasks {hidden : Array ℕ} (hvalid : ∀ i < p.tau, hidden[i]! < p.width i)
    (x : ℕ → ℕ) : ((p.hiddenMasks hidden x).map Prod.fst).Nodup := by
  simp only [ParamSet.hiddenMasks, List.map_map]
  refine List.nodup_range.map_on fun a ha b hb h => ?_
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  exact (p.posInTree_inj ha (hvalid a ha) hb (hvalid b hb) h).1

/-- The view shift keeps the shape. -/
theorem ParamSet.viewSized_viewShift (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hvalid : ∀ i < p.tau, hidden[i]! < p.width i) {V : TreeView p.TreeKey ByteArray}
    (hV : p.ViewSized hidden V) (x : ℕ → ℕ) (A : ℕ) :
    p.ViewSized hidden (p.viewShift hidden x A V) := by
  obtain ⟨hexp, b0, hb0, hb0s⟩ := hV
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨c, b, hb, hbs⟩ := hexp i hi
    have hmem : (p.posInTree i hidden[i]!, x i) ∈ p.hiddenMasks hidden x :=
      List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    have h1 := p.maskExps_of_mem (p.nodup_hiddenMasks hvalid x) V hmem
    simp only at h1
    refine ⟨c, bytesOf (x i ^^^ bitsOf b) b.size, ?_, by simp [bytesOf, Assay.size_toLE, hbs]⟩
    simp only [ParamSet.viewShift, TreeView.mapAt,
      p.expNode_ne_zero hp (p.posInTree_ge i hidden[i]!), ↓reduceIte, h1, hb, p.expMask_expList]
  · have h0 : (p.maskExps (p.hiddenMasks hidden x) V 0) = V 0 := p.maskExps_hiddenMasks_zero hp V
    refine ⟨bytesOf (A ^^^ bitsOf b0) b0.size, ?_, by simp [bytesOf, Assay.size_toLE, hb0s]⟩
    simp [ParamSet.viewShift, TreeView.mapAt, h0, hb0, xorOuts]

/-- The view shift moves tree `i`'s hidden leaf's expansion by `x i`, for a view of the right
shape with valid hidden leaves and masks in range. -/
theorem ParamSet.viewExps_viewShift (hp : p ∈ allParamSets) {hidden : Array ℕ}
    (hvalid : ∀ i < p.tau, hidden[i]! < p.width i) {V : TreeView p.TreeKey ByteArray}
    (hV : p.ViewSized hidden V) (x : ℕ → ℕ) (hx : ∀ i < p.tau, x i < 2 ^ (8 * p.voleBytes)) (A : ℕ)
    (iv : ByteArray) {i : ℕ} (hi : i < p.tau) :
    p.viewExps iv hidden (p.viewShift hidden x A V) i =
      (p.viewExps iv hidden V i).setIfInBounds hidden[i]!
        ((p.viewExps iv hidden V i)[hidden[i]!]! ^^^ x i) := by
  rw [ParamSet.viewShift, p.viewExps_mapAt_root hp]
  exact p.viewExps_maskExps iv hvalid x hV.1 hx hi

/-- The view shift moves the root's high bits by `A`, for a view of the right shape. -/
theorem ParamSet.viewHi_viewShift' (hp : p ∈ allParamSets) {hidden : Array ℕ} {V : TreeView p.TreeKey ByteArray}
    (hV : p.ViewSized hidden V) (x : ℕ → ℕ) (A : ℕ) :
    p.viewHi (p.viewShift hidden x A V) = bytesOf (bitsOf (p.viewHi V) ^^^ A) p.hiBytes := by
  obtain ⟨-, b, hb, hbs⟩ := hV
  exact p.viewHi_viewShift hp hidden x hb hbs A

/-- The view's high bits have `hiBytes` bytes, for a view of the right shape. -/
theorem ParamSet.size_viewHi {hidden : Array ℕ} {V : TreeView p.TreeKey ByteArray}
    (hV : p.ViewSized hidden V) : (p.viewHi V).size = p.hiBytes := by
  obtain ⟨-, b, hb, hbs⟩ := hV
  simp [ParamSet.viewHi, hb, hbs]

/-- **Shifting the hidden leaves keeps the verifier's gate points**: the provers before and after a
move by `maskShift ρ ⊕ L` (with `L` on the first `ℓ` bits) have the same `gateKey`s. -/
theorem ParamSet.gateKey_shiftR (hp : p ∈ allParamSets) (chall3 : ByteArray) (r : ℕ → Array ℕ)
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) (ρ : ℕ → ℕ) {L : ℕ} (hL : L < 2 ^ p.ell)
    (e : ℕ) :
    p.gateKey t chall3 (p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L)) e =
      p.gateKey t chall3 (p.smallVolesOf r) e := by
  set sv := p.smallVolesOf r
  set sv' := p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L)
  have htau : 0 < p.tau := (tau_pos_two_le_leaves p hp).1
  obtain ⟨hs0, -, -⟩ := smallVolesOf_spec p r hr
  obtain ⟨-, hu', -⟩ := smallVolesOf_shift p chall3 r hr fun i => p.maskShift ρ i ^^^ L
  have hus : ∀ i < p.tau, sv'.1[i]! = sv.1[i]! ^^^ p.maskShift ρ i ^^^ L := fun i hi => by
    have := hu' i hi
    exact this.trans (Nat.xor_assoc _ _ _).symm
  let vc := p.voleCommitG t ByteArray.empty ⟨#[], #[], #[], ByteArray.empty⟩ sv #[]
  let Q := p.qRowsOf chall3 vc.c sv
  have hQ : p.RowsCorrelated chall3 vc.c Q sv := rowsCorrelated_qRowsOf p chall3 vc.c sv hs0
  have hQ' : p.RowsCorrelated chall3 vc.c Q sv' :=
    rowsCorrelated_smallVolesOf_shift r hr hQ (fun i => p.maskShift ρ i ^^^ L)
  have hcons := voleCommitG_consistent hp t ByteArray.empty ⟨#[], #[], #[], ByteArray.empty⟩ sv #[]
  have hc : (p.voleCommitG t ByteArray.empty ⟨#[], #[], #[], ByteArray.empty⟩ sv' #[]).c = vc.c :=
    voleCommitG_c_shift p t _ _ _ _ sv sv' _ _ ρ L hus hL htau
  have hcons' : ∀ i < p.tau, ∀ x < p.ell,
      (sv'.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (vc.c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv'.1[0]!.testBit x := by
    have := voleCommitG_consistent hp t ByteArray.empty ⟨#[], #[], #[], ByteArray.empty⟩ sv' #[]
    rwa [hc] at this
  have hkeyQ : ∀ (sv0 : Array ℕ × Array ℕ), p.RowsCorrelated chall3 vc.c Q sv0 →
      (∀ i < p.tau, ∀ x < p.ell, (sv0.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (vc.c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv0.1[0]!.testBit x) → p.gateKey t chall3 sv0 e = p.gateLeft t Q e :=
    fun sv0 h0 hc0 => by
      rw [gateLeft_verifierRows p hp t Q sv0 chall3 vc.c h0 hc0 e]
      unfold ParamSet.gateKey
      split <;> simp_all
  rw [hkeyQ sv' hQ' hcons', hkeyQ sv hQ hcons]

/-- Moving by nothing leaves the expansions, inside the trees. -/
theorem ParamSet.shiftR_zero (chall3 : ByteArray) {r : ℕ → Array ℕ}
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) {i : ℕ} (hi : i < p.tau) :
    p.shiftR chall3 r (fun _ => 0) i = r i := by
  unfold ParamSet.shiftR
  have hk : (p.decodeChallenge chall3)[i]! < (r i).size := by
    rw [hr i hi]; exact decodeChallenge_lt p chall3 i hi
  rw [Nat.xor_zero, getElem!_pos (r i) _ hk]
  exact Array.ext (by simp) fun j h1 h2 => by
    rw [Array.getElem_setIfInBounds]
    · split_ifs with hj
      · subst hj; rfl
      · rfl

/-- Each tree of a view has its full number of expansions. -/
theorem ParamSet.size_viewExps (iv : ByteArray) (hidden : Array ℕ) (V : TreeView p.TreeKey ByteArray)
    (i : ℕ) : (p.viewExps iv hidden V i).size = 2 ^ p.depth i := by
  simp [ParamSet.viewExps, ParamSet.width]

/-- The verifier's gate points are the prover's `gateKey`s. -/
theorem ParamSet.gateKey_eq_gateLeft_qRowsOf (hp : p ∈ allParamSets) (chall3 : ByteArray)
    (sv : Array ℕ × Array ℕ) (hsv : sv.2.size = ∑ i ∈ range p.tau, p.depth i) (hi : ByteArray)
    (bavc : Bavc) (gv : Array (ℕ × ℕ)) (e : ℕ) :
    p.gateKey t chall3 sv e =
      p.gateLeft t (p.qRowsOf chall3 (p.voleCommitG t hi bavc sv gv).c sv) e := by
  have hQ := rowsCorrelated_qRowsOf p chall3 (p.voleCommitG t hi bavc sv gv).c sv hsv
  have hcons := voleCommitG_consistent hp t hi bavc sv gv
  rw [gateLeft_verifierRows p hp t _ sv chall3 _ hQ hcons e]
  unfold ParamSet.gateKey
  split <;> simp_all

/-- The verifier's gate points are below `2^λ`. -/
theorem ParamSet.gateKey_lt (hp : p ∈ allParamSets) (chall3 : ByteArray) (sv : Array ℕ × Array ℕ)
    (e : ℕ) : p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)) := by
  rw [eight_mul_lambda_div hp]
  unfold ParamSet.gateKey
  split
  · exact Nat.xor_lt_two_pow (p.gateLeft_lt t _ e) (p.uLam_lt sv)
  · exact p.gateLeft_lt t _ e

/-- **The per-signature swap, pointwise**: at a view of the right shape and gate hashes `gv`
from the queries, the honest signer's pieces at view `V` are the pieces of the verifier's-`ã_0`
signer with witness `w_0` at the shifted view `V'` (hidden leaves moved by `L` then by the
masks' preimages `ρ`, the root by `η`) and the gate hashes with each other hash moved by `S`,
when neither prover's `u'` is zero. -/
theorem ParamSet.gvPhase_eq_swapped (hp : p ∈ allParamSets) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (sk w0 mu ivPre iv : ByteArray) (hiv : iv.size = ivBytes)
    (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (hw : (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
      (sk.extract 0 p.owfInputBytes)).size = p.ell / 8) (hw0 : w0.size = p.ell / 8)
    (gr : Option (ByteArray × ℕ)) (V : TreeView p.TreeKey ByteArray)
    (hV : p.ViewSized (p.grindHidden gr) V) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (gv : Array (ℕ × ℕ)) (hgvs : gv.size = p.nMult)
    (hgv : ∀ e < p.nMult, gv[e]!.1 < 2 ^ 16 ∧ gv[e]!.2 < 2 ^ 16) (bavc : Bavc) :
    let owfIn := sk.extract 0 p.owfInputBytes
    let key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)
    let owfOut := owf p key owfIn
    let w := p.extendWitness key owfIn
    let chall3 := (gr.map Prod.fst).getD ByteArray.empty
    let hidden := p.grindHidden gr
    let L := witnessDiff w w0
    let VL := p.viewShift hidden (fun _ => L) 0 V
    let δ := p.swapShifts t hp w w0 owfIn owfOut chall3 c1 c2 (p.viewExps iv hidden VL)
    let ρ := fun m => (p.maskPreimage t (δ m)).1
    let η := fun m => (p.maskPreimage t (δ m)).2
    let V' := p.viewShift hidden (p.maskShift ρ) (bitBlocks (fun _ => p.wGrind) η nMaskCount) VL
    let S := fun e => bitMask nMaskCount fun m => (matMulTbl t.f (δ m) p.nMult).testBit e
    let sv := p.smallVolesOf (p.viewExps iv hidden V)
    let sv' := p.smallVolesOf (p.viewExps iv hidden V')
    let X := p.gvPhase t sk mu ivPre (p.viewHi V) bavc sv gv gr
    let X' := p.a0Phase t w0 owfIn owfOut mu ivPre (p.viewHi V') bavc sv'
      (p.shiftGv t chall3 S gv) (p.kSides t chall3 gv) gr
    p.uLam sv ≠ 0 → p.uLam sv' ≠ 0 →
    X'.1 = X.1 ∧ X'.2.1 c1 = X.2.1 c1 ∧ X'.2.2.1 c1 c2 = X.2.2.1 c1 c2 ∧
      X'.2.2.2 c1 c2 = X.2.2.2 c1 c2 := by
  intro owfIn key owfOut w chall3 hidden L VL δ ρ η V' S sv sv' X X' hne hne'
  have hl := eight_mul_ell_div hp
  have hlam := eight_mul_lambda_div hp
  have hvalid : ∀ i < p.tau, hidden[i]! < p.width i := fun i hi => decodeChallenge_lt p chall3 i hi
  set r := p.viewExps iv hidden V with hr_def
  have hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i := fun i _ => p.size_viewExps iv hidden V i
  have hL : L < 2 ^ p.ell := by
    have h1 := Assay.ofLE_lt w; have h2 := Assay.ofLE_lt w0
    rw [hw, hl] at h1; rw [hw0, hl] at h2
    exact Nat.xor_lt_two_pow h1 h2
  have hLv : L < 2 ^ (8 * p.voleBytes) := lt_of_lt_of_le hL
    (Nat.pow_le_pow_right (by omega) (by unfold ParamSet.voleBytes ParamSet.ellHat; omega))
  -- The expansions after the two moves.
  have hVL : p.ViewSized hidden VL := p.viewSized_viewShift hp hvalid hV _ _
  have hrL : ∀ i < p.tau, p.viewExps iv hidden VL i = p.shiftR chall3 r (fun _ => L) i :=
    fun i hi => p.viewExps_viewShift hp hvalid hV _ (fun _ _ => hLv) 0 iv hi
  have hr' : ∀ i < p.tau, p.viewExps iv hidden V' i =
      p.shiftR chall3 r (fun i => p.maskShift ρ i ^^^ L) i := fun i hi => by
    rw [p.viewExps_viewShift hp hvalid hVL _ (fun i _ => p.maskShift_lt ρ i) _ iv hi]
    change p.shiftR chall3 (p.viewExps iv hidden VL) (p.maskShift ρ) i = _
    have : p.shiftR chall3 (p.viewExps iv hidden VL) (p.maskShift ρ) i =
        p.shiftR chall3 (p.shiftR chall3 r fun _ => L) (p.maskShift ρ) i := by
      unfold ParamSet.shiftR; rw [hrL i hi]; rfl
    rw [this, p.shiftR_shiftR]
    congr 1; funext j; exact Nat.xor_comm _ _
  have hsv' : sv' = p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L) :=
    p.smallVolesOf_congr hr'
  -- The masks' shifts `δ` and their preimages.
  have hδdef : δ = p.swapDelta hp c1.1 (p.zOf t w owfIn owfOut sv c2)
      (p.zOf t w0 owfIn owfOut (p.smallVolesOf (p.shiftR chall3 r fun _ => L)) c2)
      (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) L := by
    have h1 : p.smallVolesOf (p.viewExps iv hidden VL) =
        p.smallVolesOf (p.shiftR chall3 r fun _ => L) := p.smallVolesOf_congr hrL
    have h2 : p.smallVolesOf (p.shiftR chall3 (p.viewExps iv hidden VL) fun _ => L) = sv := by
      refine p.smallVolesOf_congr fun i hi => ?_
      have : p.shiftR chall3 (p.viewExps iv hidden VL) (fun _ => L) i =
          p.shiftR chall3 (p.shiftR chall3 r fun _ => L) (fun _ => L) i := by
        unfold ParamSet.shiftR; rw [hrL i hi]; rfl
      rw [this, p.shiftR_shiftR]
      simp only [Nat.xor_self]
      exact p.shiftR_zero chall3 hr hi
    show p.swapDelta hp c1.1
      (p.zOf t w owfIn owfOut (p.smallVolesOf (p.shiftR chall3 (p.viewExps iv hidden VL)
        fun _ => L)) c2)
      (p.zOf t w0 owfIn owfOut (p.smallVolesOf (p.viewExps iv hidden VL)) c2)
      (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) L = _
    rw [h1, h2]
  -- The table holding `gv`, and the honest signer's pieces at it.
  have hsvs : sv.2.size = ∑ i ∈ range p.tau, p.depth i := (smallVolesOf_spec p r hr).1
  set g := p.gvTable t iv chall3 sv gv with hg_def
  have hn := nMult_le_two_pow p hp
  have hK : ∀ e < p.nMult, p.gateKey t chall3 sv e < 2 ^ (8 * (p.lambda / 8)) :=
    fun e _ => p.gateKey_lt t hp chall3 sv e
  have hU : p.uLam sv < 2 ^ (8 * (p.lambda / 8)) := by rw [hlam]; exact p.uLam_lt sv
  have hgV : p.gateValues (p.hash5Of g) t iv sv = gv :=
    p.gateValues_gvTable t hiv chall3 sv gv hgvs hgv hn hK hU hne
  set vc := p.voleCommitG t (p.viewHi V) bavc sv (p.gateValues (p.hash5Of g) t iv sv) with hvc
  set Q := p.qRowsOf chall3 vc.c sv with hQ_def
  set kv := p.keyValues (p.hash5Of g) t iv Q with hkv_def
  have hX : X = p.a0Phase t w owfIn owfOut mu ivPre (p.viewHi V) bavc sv
      (p.gateValues (p.hash5Of g) t iv sv) kv gr := by
    show p.gvPhase t sk mu ivPre (p.viewHi V) bavc sv gv gr = _
    conv_lhs => rw [← hgV]
    exact p.gvPhase_eq_a0Phase t hp htab hcrt hbasis hshape _ sk mu ivPre (p.viewHi V) iv bavc sv
      hsvs hsk hacc gr
  have hkv : p.kSides t chall3 gv = kv :=
    (p.keyValues_gvTable t hiv chall3 sv gv Q hgv hn hK hU hne fun e _ =>
      p.gateKey_eq_gateLeft_qRowsOf t hp chall3 sv hsvs _ _ _ e).symm
  -- The swapped prover: same verifier points, gate hashes `shiftGv`, high bits `hiShift`.
  set svs := p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L) with hsvs_def
  have hne'' : p.uLam svs ≠ 0 := by rw [← hsv']; exact hne'
  have hgk : ∀ e < p.nMult, p.gateKey t chall3 svs e = p.gateKey t chall3 sv e :=
    fun e _ => p.gateKey_shiftR t hp chall3 r hr ρ hL e
  have hU' : p.uLam svs < 2 ^ (8 * (p.lambda / 8)) := by rw [hlam]; exact p.uLam_lt svs
  have hδlt0 : ∀ d, p.zOf t w owfIn owfOut sv c2 d < 2 ^ p.lambda := fun d =>
    proveOwf_lt hp _ _ _ _ _ _ _ (fun i => by simp) (fun i => by simp) d
  have hδlt1 : ∀ d, p.zOf t w0 owfIn owfOut (p.smallVolesOf (p.shiftR chall3 r fun _ => L)) c2 d <
      2 ^ p.lambda := fun d =>
    proveOwf_lt hp _ _ _ _ _ _ _ (fun i => by simp) (fun i => by simp) d
  have huBar : ∀ i : ℕ, vc.uBar[i]! < 2 ^ p.lambda := fun i => by
    by_cases hm : i < nMaskCount
    · rw [voleCommitG_uBar p t _ bavc sv _ hm]
      exact uBar_lt p hp htab hshape _ _ (by unfold slice; exact Nat.mod_lt _ (by positivity))
    · rw [getElem!_neg _ _ (by rw [size_voleCommitG_uBar]; exact hm)]; exact Nat.two_pow_pos _
  obtain ⟨hδlt, hδa, hδu⟩ := p.swapDelta_spec hp c1.1 hδlt0 hδlt1
    (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) L vc.u vc.uBar
    (size_voleCommitG_uBar _ _ _ _ _) huBar
  rw [← hδdef] at hδlt hδa hδu
  have hρη : ∀ m < nMaskCount, ρ m < 2 ^ (p.lambda - p.wGrind) ∧ η m < 2 ^ p.wGrind ∧
      matMulTbl t.wCrt (ρ m) p.lambda ^^^ Crt.pmul (η m) t.mTree = δ m := fun m _ =>
    p.maskPreimage_spec hp htab hcrt hshape (hδlt m)
  have hviewHi : p.viewHi V' = p.hiShift (p.viewHi V) η := by
    rw [p.viewHi_viewShift' hp hVL, p.viewHi_viewShift' hp hV, Nat.xor_zero]
    simp only [bitsOf, bytesOf, ParamSet.hiShift]
    rw [← p.size_viewHi hV, Assay.toLE_ofLE]
  have hsw := p.a0Phase_swapped t hp htab hcrt hbasis hshape g w w0 owfIn owfOut mu ivPre
    (p.viewHi V) iv hiv (p.size_viewHi hV) hw hw0 bavc r hr gr c1 c2 ρ η δ S
    (fun m hm => (hρη m hm).1) (fun m hm => (hρη m hm).2.1) (fun m hm => (hρη m hm).2.2)
    (fun e => rfl) hne'' hδa hδu
  have hgV' := p.gateValues_override_gvTable t hiv chall3 sv svs gv S hgvs hgv
    (fun e => lt_of_lt_of_le (bitMask_lt _ _) (by decide)) hn hgk hK hU hU' hne hne''
  simp only at hsw hgV'
  have hX' : X' = p.a0Phase t w0 owfIn owfOut mu ivPre (p.hiShift (p.viewHi V) η) bavc svs
      (p.gateValues (p.hash5Of (p.h5Override g iv
        (fun e => p.gateKey t chall3 sv e ^^^ p.uLam svs) (fun e =>
          ⟨bytesOf (bitsOf (g ⟨p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv),
            p.size_h5Point hiv e _⟩).1 ^^^ S e) 2, by simp [bytesOf, Assay.size_toLE]⟩))) t iv svs)
      kv gr := by
    show p.a0Phase t w0 owfIn owfOut mu ivPre (p.viewHi V') bavc sv'
      (p.shiftGv t chall3 S gv) (p.kSides t chall3 gv) gr = _
    rw [hviewHi, hsv', hgV', hkv]
  rw [hX', hX]
  exact hsw

/-- Moving a hash by `s < 2^16` twice gives it back. -/
theorem shiftOut_shiftOut {s : ℕ} (hs : s < 2 ^ 16) (u : H5Out) : shiftOut s (shiftOut s u) = u := by
  apply Subtype.ext
  have hu : bitsOf u.1 < 2 ^ 16 := bitsOf_lt_of_size u.2
  simp only [shiftOut, bitsOf, bytesOf]
  have hx : Assay.ofLE u.1 ^^^ s < 2 ^ (8 * 2) := by
    have := Nat.xor_lt_two_pow hu hs; simpa [bitsOf] using this
  rw [Assay.ofLE_toLE hx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have := Assay.toLE_ofLE u.1
  rwa [u.2] at this

/-- **Moving a uniform hash by `s < 2^16` keeps it uniform.** -/
theorem shiftOut_uniform_evalDistEq {s : ℕ} (hs : s < 2 ^ 16) :
    shiftOut s <$> ($ᵗ H5Out : ProbComp H5Out) =ᵈ ($ᵗ H5Out : ProbComp H5Out) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Function.Involutive.bijective fun u => shiftOut_shiftOut hs u)

/-- **The swapped prover's `u'`**: moving the hidden leaves by `maskShift ρ ⊕ L` moves `u'` by
`L`'s first `λ` bits. -/
theorem ParamSet.uLam_shiftR (hp : p ∈ allParamSets) (chall3 : ByteArray) (r : ℕ → Array ℕ)
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) (ρ : ℕ → ℕ) (L : ℕ) :
    p.uLam (p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L)) =
      p.uLam (p.smallVolesOf r) ^^^ L % 2 ^ p.lambda := by
  have htau : 0 < p.tau := (tau_pos_two_le_leaves p hp).1
  have hle := lambda_le_ell p hp
  obtain ⟨-, hu', -⟩ := smallVolesOf_shift p chall3 r hr fun i => p.maskShift ρ i ^^^ L
  have h0 := hu' 0 htau
  change (p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L)).1[0]! = _ at h0
  unfold ParamSet.uLam
  rw [h0]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [slice, Nat.shiftRight_zero, Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases hb : b < p.lambda
  · have hb' : b < p.ell := lt_of_lt_of_le hb hle
    simp [hb, hb', p.testBit_maskShift_low ρ 0 hb']
  · simp [hb]

/-- `maskTail` at a gate point masks the point's `L`. -/
theorem ParamSet.maskTail_h5Point (sec : ℕ) {iv : ByteArray} (hiv : iv.size = ivBytes) (e l : ℕ)
    (hl : l < 2 ^ (8 * (p.lambda / 8))) :
    p.maskTail sec (p.h5Point iv e l) = p.h5Point iv e (l ^^^ sec % 2 ^ (8 * (p.lambda / 8))) := by
  unfold ParamSet.maskTail ParamSet.h5Point
  have h1 : (iv ++ u32le e).size = ivBytes + 4 := by simp [ByteArray.size_append, hiv, size_u32le]
  have h2 : (bytesOf l (p.lambda / 8)).size = p.lambda / 8 := by simp [bytesOf, Assay.size_toLE]
  rw [Assay.Kat.Bytes.extract_prefix_of_size _ _ h1, ← h1,
    Assay.Kat.Bytes.extract_append_size_size]
  simp only [bitsOf, bytesOf]
  rw [Assay.ofLE_toLE hl]

/-- **The swapped prover's derivation inputs**: with its mask moved by `L`'s first `λ` bits,
the prover moved by `maskShift ρ ⊕ L` derives at the same inputs. -/
theorem ParamSet.otherInput_shiftR (hp : p ∈ allParamSets) (sec : ℕ) {iv : ByteArray}
    (hiv : iv.size = ivBytes) (chall3 : ByteArray) (r : ℕ → Array ℕ)
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) (ρ : ℕ → ℕ) {L : ℕ} (hL : L < 2 ^ p.ell)
    (e : ℕ) :
    p.otherInput t (sec ^^^ L % 2 ^ p.lambda) hiv chall3
        (p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L)) e =
      p.otherInput t sec hiv chall3 (p.smallVolesOf r) e := by
  have hlam := eight_mul_lambda_div hp
  apply Subtype.ext
  simp only [ParamSet.otherInput]
  rw [p.gateKey_shiftR t hp chall3 r hr ρ hL e, p.uLam_shiftR hp chall3 r hr ρ L]
  have hK := p.gateKey_lt t hp chall3 (p.smallVolesOf r) e
  have hu := p.uLam_lt (p.smallVolesOf r)
  rw [hlam] at hK
  have hm : L % 2 ^ p.lambda < 2 ^ p.lambda := Nat.mod_lt _ (by positivity)
  have h1 : p.gateKey t chall3 (p.smallVolesOf r) e ^^^ (p.uLam (p.smallVolesOf r) ^^^
      L % 2 ^ p.lambda) < 2 ^ (8 * (p.lambda / 8)) := by
    rw [hlam]; exact Nat.xor_lt_two_pow hK (Nat.xor_lt_two_pow hu hm)
  have h2 : p.gateKey t chall3 (p.smallVolesOf r) e ^^^ p.uLam (p.smallVolesOf r) <
      2 ^ (8 * (p.lambda / 8)) := by
    rw [hlam]; exact Nat.xor_lt_two_pow hK hu
  rw [p.maskTail_h5Point _ hiv _ _ h1, p.maskTail_h5Point _ hiv _ _ h2, hlam]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hb : b < p.lambda <;> simp [hb]
  cases (p.gateKey t chall3 (p.smallVolesOf r) e).testBit b <;>
    cases (p.uLam (p.smallVolesOf r)).testBit b <;> cases L.testBit b <;> cases sec.testBit b <;> rfl

/-- Gate `e`'s derivation input at a gate point: the point with its `L` masked. -/
theorem ParamSet.otherInput_val (hp : p ∈ allParamSets) (sec : ℕ) {iv : ByteArray}
    (hiv : iv.size = ivBytes) (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (e : ℕ) :
    (p.otherInput t sec hiv chall3 sv e).1 = p.h5Point iv e ((p.gateKey t chall3 sv e ^^^
      p.uLam sv) ^^^ sec % 2 ^ (8 * (p.lambda / 8))) := by
  have hlam := eight_mul_lambda_div hp
  have hK := p.gateKey_lt t hp chall3 sv e
  have hu := p.uLam_lt sv
  rw [hlam] at hK
  exact p.maskTail_h5Point _ hiv _ _ (by rw [hlam]; exact Nat.xor_lt_two_pow hK hu)

/-- Distinct gates derive at distinct inputs. -/
theorem ParamSet.otherInput_inj (hp : p ∈ allParamSets) (sec : ℕ) {iv : ByteArray}
    (hiv : iv.size = ivBytes) (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) {e e' : ℕ}
    (he : e < p.nMult) (he' : e' < p.nMult)
    (h : p.otherInput t sec hiv chall3 sv e = p.otherInput t sec hiv chall3 sv e') : e = e' := by
  have hlam := eight_mul_lambda_div hp
  have hn := nMult_le_two_pow p hp
  have hb : ∀ e, (p.gateKey t chall3 sv e ^^^ p.uLam sv) ^^^ sec % 2 ^ (8 * (p.lambda / 8)) <
      2 ^ (8 * (p.lambda / 8)) := fun e => by
    have hK := p.gateKey_lt t hp chall3 sv e
    have hu := p.uLam_lt sv
    rw [hlam] at hK ⊢
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hK hu) (Nat.mod_lt _ (by positivity))
  have h1 := congrArg Subtype.val h
  rw [p.otherInput_val t hp, p.otherInput_val t hp] at h1
  exact (p.h5Point_inj (by omega) (by omega) (hb e) (hb e') h1).1

/-- **The derived answers' move**: at gate `e`'s derivation input, the hash moves by `S e`;
elsewhere it stays. -/
noncomputable def ParamSet.otherShift (sec : ℕ) {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (S : ℕ → ℕ) : p.H5In → H5Out → H5Out :=
  open Classical in fun x =>
  match (List.range p.nMult).find? (fun e => decide (x = p.otherInput t sec hiv chall3 sv e)) with
  | some e => shiftOut (S e)
  | none => id

/-- At gate `e`'s derivation input, the move is `S e`. -/
theorem ParamSet.otherShift_otherInput (hp : p ∈ allParamSets) (sec : ℕ) {iv : ByteArray}
    (hiv : iv.size = ivBytes) (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (S : ℕ → ℕ) {e : ℕ}
    (he : e < p.nMult) :
    p.otherShift t sec hiv chall3 sv S (p.otherInput t sec hiv chall3 sv e) = shiftOut (S e) := by
  classical
  unfold ParamSet.otherShift
  have hfind : (List.range p.nMult).find? (fun e' => decide (p.otherInput t sec hiv chall3 sv e =
      p.otherInput t sec hiv chall3 sv e')) = some e := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, e, by simpa using he, by simp, fun j hj => ?_⟩
    simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
    intro h
    have := p.otherInput_inj t hp sec hiv chall3 sv he (by omega) h
    omega
  simp only [hfind]

/-- Each move keeps a uniform hash uniform. -/
theorem ParamSet.otherShift_uniform (sec : ℕ) {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) {S : ℕ → ℕ} (hS : ∀ e, S e < 2 ^ 16)
    (x : p.H5In) :
    p.otherShift t sec hiv chall3 sv S x <$> ($ᵗ H5Out : ProbComp H5Out) =ᵈ
      ($ᵗ H5Out : ProbComp H5Out) := by
  classical
  unfold ParamSet.otherShift
  split
  · exact shiftOut_uniform_evalDistEq (hS _)
  · rw [id_map]

/-- **The swapped prover's gate queries in the domain game**: with its mask moved by `L`'s
first `λ` bits, they are the real prover's with each other hash moved by `S`, in distribution. -/
theorem ParamSet.run_gateQueries_shiftR_evalDistEq (hp : p ∈ allParamSets) (sec : ℕ)
    {iv : ByteArray} (hiv : iv.size = ivBytes) (chall3 : ByteArray) (r : ℕ → Array ℕ)
    (hr : ∀ i < p.tau, (r i).size = 2 ^ p.depth i) (ρ : ℕ → ℕ) {L : ℕ} (hL : L < 2 ^ p.ell)
    {S : ℕ → ℕ} (hS : ∀ e, S e < 2 ^ 16) (st : DomainState p.h5Spec p.H5In) :
    (simulateQ (domainImpl p.h5Spec p.H5In H5Out) (p.gateQueries t (sec ^^^ L % 2 ^ p.lambda) iv
        chall3 (p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L)))).run st =ᵈ
      (fun z => (p.shiftGv t chall3 S z.1, z.2)) <$>
        (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
          (p.gateQueries t sec iv chall3 (p.smallVolesOf r))).run st := by
  have h := p.run_gateQueries_domainMapImpl t sec (sec ^^^ L % 2 ^ p.lambda) hiv chall3
    (p.smallVolesOf r) (p.smallVolesOf (p.shiftR chall3 r fun i => p.maskShift ρ i ^^^ L)) S hS
    (fun e _ => p.gateKey_shiftR t hp chall3 r hr ρ hL e)
    (fun e _ => p.otherInput_shiftR t hp sec hiv chall3 r hr ρ hL e)
    (p.otherShift t sec hiv chall3 (p.smallVolesOf r) S)
    (fun e he => p.otherShift_otherInput t hp sec hiv chall3 _ S he) st
  rw [← h]
  exact (run_simulateQ_domainMapImpl_evalDistEq (pub := p.h5Spec) (X := p.H5In) (R := H5Out) _
    (p.otherShift_uniform t sec hiv chall3 _ hS) _ st).symm

end FAEST
