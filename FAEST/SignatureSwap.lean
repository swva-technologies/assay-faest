/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.GateSwap

/-!
# The per-signature swap in distribution

One signing call of the real tree-sampling signer against the dummy-witness signer (witness `w0`,
the verifier's `ã₀`, derivation mask moved by `L = w ⊕ w0`), in the domain game.

* `ParamSet.swapView`: the swap's move of the view (all hidden leaves by `L`, then by the masks'
  preimages); `ParamSet.swapView_evalDistEq`: it keeps the hybrid view's law.
* `ParamSet.swapBody_evalDistEq`: off `u_λ ∈ {0, L}`, the dummy-witness signer on the moved view
  signs as the real signer, in distribution.
* `ParamSet.prEvent_uLam_eq_le`: `u_λ` hits any value with probability at most `2^-λ`.
* `ParamSet.measureETVDist_worldSigner_dummy_le`: **one signing call**: the real signer and the
  dummy-witness signer are within `2 · 2^-λ` in total variation.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec
open scoped ENNReal
namespace FAEST
open Crt
variable (p : ParamSet) (t : Crt.Tables)

/-- The view shift reads the masks of the first `τ` trees only. -/
theorem ParamSet.viewShift_congr (hidden : Array ℕ) {x x' : ℕ → ℕ} (h : ∀ i < p.tau, x i = x' i)
    (A : ℕ) (V : TreeView p.TreeKey ByteArray) :
    p.viewShift hidden x A V = p.viewShift hidden x' A V := by
  have : p.hiddenMasks hidden x = p.hiddenMasks hidden x' :=
    List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]
  simp only [ParamSet.viewShift, this]

/-- The swap's shifts read the first `τ` trees' expansions only. -/
theorem ParamSet.swapShifts_congr (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut chall3 : ByteArray) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    {r r' : ℕ → Array ℕ} (h : ∀ i < p.tau, r i = r' i) :
    p.swapShifts t hp w w0 owfIn owfOut chall3 c1 c2 r =
      p.swapShifts t hp w w0 owfIn owfOut chall3 c1 c2 r' := by
  unfold ParamSet.swapShifts
  rw [p.smallVolesOf_congr h, p.smallVolesOf_congr (r := p.shiftR chall3 r _)
    (r' := p.shiftR chall3 r' _) fun i hi => by unfold ParamSet.shiftR; rw [h i hi]]

/-- `maskPreimage`'s outputs are in range, always. -/
theorem ParamSet.maskPreimage_lt (x : ℕ) :
    (p.maskPreimage t x).1 < 2 ^ (p.lambda - p.wGrind) ∧ (p.maskPreimage t x).2 < 2 ^ p.wGrind := by
  unfold ParamSet.maskPreimage
  split
  · next h => exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  · exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩

/-- A number with its low `ℓ` bits cleared, below `2^(8 · voleBytes)`. -/
def ParamSet.clampHigh (v : ℕ) : ℕ := ((v >>> p.ell) <<< p.ell) % 2 ^ (8 * p.voleBytes)

/-- `clampHigh` clears the low `ℓ` bits. -/
theorem ParamSet.testBit_clampHigh_low (v : ℕ) {x : ℕ} (hx : x < p.ell) :
    (p.clampHigh v).testBit x = false := by
  simp [ParamSet.clampHigh, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hx]

/-- `clampHigh` fits the VOLE output. -/
theorem ParamSet.clampHigh_lt (v : ℕ) : p.clampHigh v < 2 ^ (8 * p.voleBytes) :=
  Nat.mod_lt _ (by positivity)

/-- `clampHigh` leaves the masks' shift. -/
theorem ParamSet.clampHigh_maskShift (ρ : ℕ → ℕ) (i : ℕ) :
    p.clampHigh (p.maskShift ρ i) = p.maskShift ρ i := by
  have hv : (p.maskShift ρ i >>> p.ell) <<< p.ell = p.maskShift ρ i := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_shiftLeft]
    by_cases hb : b < p.ell
    · simp [hb, p.testBit_maskShift_low ρ i hb]
    · have hb' : p.ell ≤ b := by omega
      simp only [ge_iff_le, hb', decide_true, Bool.true_and, Nat.testBit_shiftRight]
      rw [Nat.add_sub_cancel' hb']
  unfold ParamSet.clampHigh
  rw [hv, Nat.mod_eq_of_lt (p.maskShift_lt ρ i)]

/-- The masks' shifts the swap calls for at view `V`: `swapShifts` at its leaves' expansions
after every hidden leaf moves by `L = w ⊕ w0`. -/
noncomputable def ParamSet.viewDelta (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut iv : ByteArray) (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge)
    (c2 : p.ChallengeRest) (V : TreeView p.TreeKey ByteArray) : ℕ → ℕ :=
  p.swapShifts t hp w w0 owfIn owfOut ((gr.map Prod.fst).getD ByteArray.empty) c1 c2
    (p.viewExps iv (p.grindHidden gr) (p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0)
      0 V))

/-- **The swap's move of the view**: every hidden leaf by `L = w ⊕ w0`, then by the masks'
preimages of `viewDelta`. -/
noncomputable def ParamSet.swapView (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut iv : ByteArray) (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge)
    (c2 : p.ChallengeRest) (V : TreeView p.TreeKey ByteArray) : TreeView p.TreeKey ByteArray :=
  p.viewShift (p.grindHidden gr)
    (p.maskShift fun m => (p.maskPreimage t (p.viewDelta t hp w w0 owfIn owfOut iv gr c1 c2 V m)).1)
    (bitBlocks (fun _ => p.wGrind)
      (fun m => (p.maskPreimage t (p.viewDelta t hp w w0 owfIn owfOut iv gr c1 c2 V m)).2)
      nMaskCount)
    (p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0) 0 V)

/-- The swap's moves of the other gate hashes at view `V`. -/
noncomputable def ParamSet.swapGateShift (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (w w0 owfIn owfOut iv : ByteArray)
    (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (V : TreeView p.TreeKey ByteArray) : ℕ → ℕ := fun e =>
  bitMask nMaskCount fun m =>
    (matMulTbl t.f (p.viewDelta t hp w w0 owfIn owfOut iv gr c1 c2 V m) p.nMult).testBit e

/-- **The swapped view's small VOLEs**: the view's, with each hidden leaf moved by the masks'
shift and `L`. -/
theorem ParamSet.smallVolesOf_swapView (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut iv : ByteArray) (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge)
    (c2 : p.ChallengeRest) {V : TreeView p.TreeKey ByteArray} (hV : p.ViewSized (p.grindHidden gr) V)
    (hL : witnessDiff w w0 < 2 ^ p.ell) :
    p.smallVolesOf (p.viewExps iv (p.grindHidden gr) (p.swapView t hp w w0 owfIn owfOut iv gr c1 c2 V))
      = p.smallVolesOf (p.shiftR ((gr.map Prod.fst).getD ByteArray.empty)
          (p.viewExps iv (p.grindHidden gr) V) fun i => p.maskShift (fun m =>
            (p.maskPreimage t (p.viewDelta t hp w w0 owfIn owfOut iv gr c1 c2 V m)).1) i ^^^
              witnessDiff w w0) := by
  have hvalid : ∀ i < p.tau, (p.grindHidden gr)[i]! < p.width i := fun i hi =>
    decodeChallenge_lt p _ i hi
  have hLv : witnessDiff w w0 < 2 ^ (8 * p.voleBytes) := lt_of_lt_of_le hL
    (Nat.pow_le_pow_right (by omega) (by unfold ParamSet.voleBytes ParamSet.ellHat; omega))
  have hVL := p.viewSized_viewShift hp hvalid hV (fun _ => witnessDiff w w0) 0
  refine p.smallVolesOf_congr fun i hi => ?_
  unfold ParamSet.swapView
  rw [p.viewExps_viewShift hp hvalid hVL _ (fun i _ => p.maskShift_lt _ i) _ iv hi]
  have : p.shiftR ((gr.map Prod.fst).getD ByteArray.empty)
      (p.viewExps iv (p.grindHidden gr) (p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0)
        0 V))
      (p.maskShift fun m =>
        (p.maskPreimage t (p.viewDelta t hp w w0 owfIn owfOut iv gr c1 c2 V m)).1) i =
      p.shiftR ((gr.map Prod.fst).getD ByteArray.empty)
        (p.shiftR ((gr.map Prod.fst).getD ByteArray.empty) (p.viewExps iv (p.grindHidden gr) V)
          fun _ => witnessDiff w w0) (p.maskShift fun m =>
        (p.maskPreimage t (p.viewDelta t hp w w0 owfIn owfOut iv gr c1 c2 V m)).1) i := by
    unfold ParamSet.shiftR
    rw [p.viewExps_viewShift hp hvalid hV _ (fun _ _ => hLv) 0 iv hi]; rfl
  change p.shiftR ((gr.map Prod.fst).getD ByteArray.empty)
      (p.viewExps iv (p.grindHidden gr) (p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0)
        0 V))
      (p.maskShift fun m =>
        (p.maskPreimage t (p.viewDelta t hp w w0 owfIn owfOut iv gr c1 c2 V m)).1) i = _
  rw [this, p.shiftR_shiftR]
  congr 1; funext j; exact Nat.xor_comm _ _

/-- The signature and cache read only the four pieces at the challenges drawn. -/
theorem ParamSet.signOut_congr (s : p.TreeSignerState)
    {X X' : ByteArray × (p.Challenge → ByteArray) × (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray)}
    (cc : p.byteSpec.QueryCache) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (h1 : X'.1 = X.1) (h2 : X'.2.1 c1 = X.2.1 c1) (h3 : X'.2.2.1 c1 c2 = X.2.2.1 c1 c2)
    (h4 : X'.2.2.2 c1 c2 = X.2.2.2 c1 c2) :
    p.signOut s X' cc c1 c2 = p.signOut s X cc c1 c2 := by
  unfold ParamSet.signOut; rw [h1, h2, h3, h4]

/-- **One signature, swapped**: for a view with `u_λ ∉ {0, L}`, the signer with witness `w0`,
the verifier's `ã₀`, derivation mask `sec ⊕ L` and the swapped view signs as the real signer on
the view, in distribution. -/
theorem ParamSet.swapBody_evalDistEq (hp : p ∈ allParamSets) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (sk w0 : ByteArray) (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (hw : (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
      (sk.extract 0 p.owfInputBytes)).size = p.ell / 8) (hw0 : w0.size = p.ell / 8)
    (s : p.TreeSignerState) (hiv : s.2.2.2.1.size = ivBytes) {V : TreeView p.TreeKey ByteArray}
    (hV : p.ViewSized (p.grindHidden s.1.1) V) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (sec : ℕ) (st : DomainState p.h5Spec p.H5In) :
    let owfIn := sk.extract 0 p.owfInputBytes
    let key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)
    let owfOut := owf p key owfIn
    let w := p.extendWitness key owfIn
    let chall3 := (s.1.1.map Prod.fst).getD ByteArray.empty
    let iv := s.2.2.2.1
    let L := witnessDiff w w0
    let V' := p.swapView t hp w w0 owfIn owfOut iv s.1.1 c1 c2 V
    let sv := p.smallVolesOf (p.viewExps iv (p.grindHidden s.1.1) V)
    let sv' := p.smallVolesOf (p.viewExps iv (p.grindHidden s.1.1) V')
    p.uLam sv ≠ 0 → p.uLam sv ≠ L % 2 ^ p.lambda →
    (do
      let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
        (p.gateQueries t (sec ^^^ L % 2 ^ p.lambda) iv chall3 sv')).run st
      let b ← p.bavcRun s V'
      pure (p.signOut s (p.a0Phase t w0 owfIn owfOut s.2.1 s.2.2.1 (p.viewHi V') b.1 sv' z.1
        (p.kSides t chall3 z.1) s.1.1) b.2 c1 c2, z.2) : ProbComp _) =ᵈ
    (do
      let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
        (p.gateQueries t sec iv chall3 sv)).run st
      let b ← p.bavcRun s V
      pure (p.signOut s (p.gvPhase t sk s.2.1 s.2.2.1 (p.viewHi V) b.1 sv z.1 s.1.1) b.2 c1 c2,
        z.2)) := by
  -- Strategy: the swapped view's small VOLEs are the view's with the hidden leaves moved, so the
  -- gate queries move each other hash by `S`; the commitment ignores the move; and the pieces
  -- agree pointwise (`gvPhase_eq_swapped`).
  intro owfIn key owfOut w chall3 iv L V' sv sv' hne hneL
  have hl := eight_mul_ell_div hp
  have hL : L < 2 ^ p.ell := by
    have h1 := Assay.ofLE_lt w; have h2 := Assay.ofLE_lt w0
    rw [hw, hl] at h1; rw [hw0, hl] at h2
    exact Nat.xor_lt_two_pow h1 h2
  have hr : ∀ i < p.tau, (p.viewExps iv (p.grindHidden s.1.1) V i).size = 2 ^ p.depth i :=
    fun i _ => p.size_viewExps iv _ V i
  have hsv' := p.smallVolesOf_swapView t hp w w0 owfIn owfOut iv s.1.1 c1 c2 hV hL
  have hne' : p.uLam sv' ≠ 0 := by
    change p.uLam (p.smallVolesOf (p.viewExps iv _ (p.swapView t hp w w0 owfIn owfOut iv s.1.1 c1
      c2 V))) ≠ 0
    rw [hsv', p.uLam_shiftR hp _ _ hr]
    intro h; apply hneL
    have := congrArg (· ^^^ witnessDiff w w0 % 2 ^ p.lambda) h
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
    exact this
  have hS : ∀ e, p.swapGateShift t hp w w0 owfIn owfOut iv s.1.1 c1 c2 V e < 2 ^ 16 := fun e =>
    lt_of_lt_of_le (bitMask_lt _ _) (by unfold nMaskCount; norm_num)
  have hq := p.run_gateQueries_shiftR_evalDistEq t hp sec hiv chall3 _ hr
    (fun m => (p.maskPreimage t (p.viewDelta t hp w w0 owfIn owfOut iv s.1.1 c1 c2 V m)).1) hL hS st
  have hb : p.bavcRun s V' = p.bavcRun s V := by
    simp only [V', ParamSet.swapView, p.bavcRun_viewShift hp]
  change (do
      let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
        (p.gateQueries t (sec ^^^ L % 2 ^ p.lambda) iv chall3 (p.smallVolesOf (p.viewExps iv _
          (p.swapView t hp w w0 owfIn owfOut iv s.1.1 c1 c2 V))))).run st
      let b ← p.bavcRun s V'
      pure (p.signOut s (p.a0Phase t w0 owfIn owfOut s.2.1 s.2.2.1 (p.viewHi V') b.1 sv' z.1
        (p.kSides t chall3 z.1) s.1.1) b.2 c1 c2, z.2) : ProbComp _) =ᵈ _
  rw [hsv', hb]
  refine (hq.bind_left _).trans ?_
  simp only [bind_map_left]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hz1 : z.1 ∈ support (p.gateQueries t sec iv chall3 sv) :=
    OracleComp.support_simulateQ_run'_subset (domainImpl p.h5Spec p.H5In H5Out) _ st
      (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
  obtain ⟨hzs, hzb⟩ := p.gateQueries_support t sec iv chall3 sv hz1
  refine EvalDistEq.bind_right _ fun b => ?_
  have hks : p.kSides t chall3 (p.shiftGv t chall3
      (p.swapGateShift t hp w w0 owfIn owfOut iv s.1.1 c1 c2 V) z.1) = p.kSides t chall3 z.1 := by
    unfold ParamSet.kSides
    refine Array.ext (by simp) fun e h1 _ => ?_
    simp only [Array.getElem_map, Array.getElem_range]
    exact p.kSide_shiftGv t chall3 _ z.1 hzs (by simpa using h1)
  have hsw := p.gvPhase_eq_swapped t hp htab hcrt hbasis hshape sk w0 s.2.1 s.2.2.1 iv hiv hsk
    hacc hw hw0 s.1.1 V hV c1 c2 z.1 hzs hzb b.1
  dsimp only at hsw
  obtain ⟨h1, h2, h3, h4⟩ := hsw hne hne'
  rw [hks]
  have hso := p.signOut_congr s b.2 c1 c2 h1 h2 h3 h4
  convert (EvalDistEq.rfl : (pure (p.signOut s (p.gvPhase t sk s.2.1 s.2.2.1 (p.viewHi V) b.1 sv
    z.1 s.1.1) b.2 c1 c2, z.2) : ProbComp _) =ᵈ _) using 3
  exact hso

/-- The view shift by data: masks for the first trees (low `ℓ` bits cleared) and high bits. -/
def ParamSet.dataShift (hidden : Array ℕ) (d : List ℕ × ℕ) (W : TreeView p.TreeKey ByteArray) :
    TreeView p.TreeKey ByteArray :=
  p.viewShift hidden (fun i => p.clampHigh (d.1.getD i 0)) (d.2 % 2 ^ (8 * p.hiBytes)) W

/-- The data the swap's second move reads off a view. -/
noncomputable def ParamSet.swapData (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut iv : ByteArray) (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge)
    (c2 : p.ChallengeRest) (W : TreeView p.TreeKey ByteArray) : List ℕ × ℕ :=
  ((List.range p.tau).map (p.maskShift fun m => (p.maskPreimage t
      (p.swapShifts t hp w w0 owfIn owfOut ((gr.map Prod.fst).getD ByteArray.empty) c1 c2
        (p.viewExps iv (p.grindHidden gr) W) m)).1),
    bitBlocks (fun _ => p.wGrind) (fun m => (p.maskPreimage t
      (p.swapShifts t hp w w0 owfIn owfOut ((gr.map Prod.fst).getD ByteArray.empty) c1 c2
        (p.viewExps iv (p.grindHidden gr) W) m)).2) nMaskCount)

/-- The swap's move is the first move, then the shift by the data read off its result. -/
theorem ParamSet.swapView_eq_dataShift (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut iv : ByteArray) (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge)
    (c2 : p.ChallengeRest) (V : TreeView p.TreeKey ByteArray) :
    p.swapView t hp w w0 owfIn owfOut iv gr c1 c2 V =
      p.dataShift (p.grindHidden gr)
        (p.swapData t hp w w0 owfIn owfOut iv gr c1 c2
          (p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0) 0 V))
        (p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0) 0 V) := by
  unfold ParamSet.swapView ParamSet.dataShift ParamSet.swapData ParamSet.viewDelta
  rw [Nat.mod_eq_of_lt (p.hiSum_lt fun m _ => (p.maskPreimage_lt t _).2)]
  refine p.viewShift_congr _ (fun i hi => ?_) _ _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, p.clampHigh_maskShift]

/-- The data read off a view of the right shape ignores the shift by data. -/
theorem ParamSet.swapData_dataShift (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut iv : ByteArray) (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge)
    (c2 : p.ChallengeRest) (d : List ℕ × ℕ) {W : TreeView p.TreeKey ByteArray}
    (hW : p.ViewSized (p.grindHidden gr) W) :
    p.swapData t hp w w0 owfIn owfOut iv gr c1 c2 (p.dataShift (p.grindHidden gr) d W) =
      p.swapData t hp w w0 owfIn owfOut iv gr c1 c2 W := by
  have hvalid : ∀ i < p.tau, (p.grindHidden gr)[i]! < p.width i := fun i hi =>
    decodeChallenge_lt p _ i hi
  have hr : ∀ i < p.tau, (p.viewExps iv (p.grindHidden gr) W i).size = 2 ^ p.depth i :=
    fun i _ => p.size_viewExps iv _ W i
  have hs : p.swapShifts t hp w w0 owfIn owfOut ((gr.map Prod.fst).getD ByteArray.empty) c1 c2
      (p.viewExps iv (p.grindHidden gr) (p.dataShift (p.grindHidden gr) d W)) =
      p.swapShifts t hp w w0 owfIn owfOut ((gr.map Prod.fst).getD ByteArray.empty) c1 c2
        (p.viewExps iv (p.grindHidden gr) W) := by
    rw [p.swapShifts_congr t hp _ _ _ _ _ _ _ (r' := p.shiftR ((gr.map Prod.fst).getD
      ByteArray.empty) (p.viewExps iv (p.grindHidden gr) W) fun i => p.clampHigh (d.1.getD i 0))
      fun i hi => by
        unfold ParamSet.dataShift
        rw [p.viewExps_viewShift hp hvalid hW _ (fun i _ => p.clampHigh_lt _) _ iv hi]; rfl]
    exact p.swapShifts_shiftR t hp _ _ _ _ _ _ _ _ hr _ fun i x hx => p.testBit_clampHigh_low _ hx
  unfold ParamSet.swapData
  rw [hs]

/-- **The swap's move keeps the hybrid view's law.** -/
theorem ParamSet.swapView_evalDistEq (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (w w0 owfIn owfOut iv : ByteArray) (gr : Option (ByteArray × ℕ)) (c1 : p.Challenge)
    (c2 : p.ChallengeRest) {D : ℕ} (z : ByteArray × Array ℕ × ByteArray)
    (hz : z.2.1 = p.grindHidden gr)
    (hD : ∀ i < p.tau, Nat.log 2 (2 * p.posInTree i z.2.1[i]! + 2) < D)
    (hL : witnessDiff w w0 < 2 ^ p.ell) :
    p.swapView t hp w w0 owfIn owfOut iv gr c1 c2 <$> p.treeViewHybrid D z =ᵈ
      p.treeViewHybrid D z := by
  -- Strategy: the first move is a constant view shift; the second is a shift by data that the
  -- shifted views do not change.
  obtain ⟨zi, zh, zu⟩ := z
  simp only at hz; subst hz
  have hvalid : ∀ i < p.tau, (p.grindHidden gr)[i]! < p.width i := fun i hi =>
    decodeChallenge_lt p _ i hi
  have hLv : witnessDiff w w0 < 2 ^ (8 * p.voleBytes) := lt_of_lt_of_le hL
    (Nat.pow_le_pow_right (by omega) (by unfold ParamSet.voleBytes ParamSet.ellHat; omega))
  have h1 := p.treeViewHybrid_viewShift_evalDistEq hp (zi, p.grindHidden gr, zu) hvalid hD
    (x := fun _ => witnessDiff w w0) (fun _ _ => hLv) (A := 0) (by positivity)
  have h2 := map_shift_invariant_evalDistEq_of_support (p.treeViewHybrid D (zi, p.grindHidden gr, zu))
    (p.dataShift (p.grindHidden gr)) (p.swapData t hp w w0 owfIn owfOut iv gr c1 c2)
    (fun d => p.treeViewHybrid_viewShift_evalDistEq hp _ hvalid hD (fun i _ => p.clampHigh_lt _)
      (Nat.mod_lt _ (by positivity)))
    (fun d W hW => p.swapData_dataShift t hp w w0 owfIn owfOut iv gr c1 c2 d
      (p.viewSized_of_mem hp hvalid hW))
  have hfun : p.swapView t hp w w0 owfIn owfOut iv gr c1 c2 =
      (fun W => p.dataShift (p.grindHidden gr) (p.swapData t hp w w0 owfIn owfOut iv gr c1 c2 W) W)
        ∘ p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0) 0 :=
    funext fun V => p.swapView_eq_dataShift t hp w w0 owfIn owfOut iv gr c1 c2 V
  have hm : p.swapView t hp w w0 owfIn owfOut iv gr c1 c2 <$> p.treeViewHybrid D
      (zi, p.grindHidden gr, zu) = (fun W => p.dataShift (p.grindHidden gr)
        (p.swapData t hp w w0 owfIn owfOut iv gr c1 c2 W) W) <$>
      (p.viewShift (p.grindHidden gr) (fun _ => witnessDiff w w0) 0 <$>
        p.treeViewHybrid D (zi, p.grindHidden gr, zu)) := by
    rw [Functor.map_map, hfun]; rfl
  rw [hm]
  exact (h1.map _).trans h2

/-- The real signer's run after the view, at fixed challenges, in the domain game. -/
noncomputable def ParamSet.realBody (sk : ByteArray) (s : p.TreeSignerState) (sec : ℕ)
    (c1 : p.Challenge) (c2 : p.ChallengeRest) (st : DomainState p.h5Spec p.H5In)
    (V : TreeView p.TreeKey ByteArray) :
    ProbComp ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := do
  let sv := p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)
  let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
    (p.gateQueries t sec s.2.2.2.1 ((s.1.1.map Prod.fst).getD ByteArray.empty) sv)).run st
  let b ← p.bavcRun s V
  pure (p.signOut s (p.gvPhase t sk s.2.1 s.2.2.1 (p.viewHi V) b.1 sv z.1 s.1.1) b.2 c1 c2, z.2)

/-- The dummy-witness signer's run after the view, at fixed challenges, in the domain game: the
witness `w0`, the verifier's `ã₀` and derivation mask `sec`. -/
noncomputable def ParamSet.dummyBody (w0 owfIn owfOut : ByteArray) (s : p.TreeSignerState)
    (sec : ℕ) (c1 : p.Challenge) (c2 : p.ChallengeRest) (st : DomainState p.h5Spec p.H5In)
    (V : TreeView p.TreeKey ByteArray) :
    ProbComp ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := do
  let sv := p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)
  let chall3 := (s.1.1.map Prod.fst).getD ByteArray.empty
  let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
    (p.gateQueries t sec s.2.2.2.1 chall3 sv)).run st
  let b ← p.bavcRun s V
  pure (p.signOut s (p.a0Phase t w0 owfIn owfOut s.2.1 s.2.2.1 (p.viewHi V) b.1 sv z.1
    (p.kSides t chall3 z.1) s.1.1) b.2 c1 c2, z.2)

/-- **One signature, real against dummy witness**: after the hybrid view, at fixed challenges,
the real signer and the dummy-witness signer with mask `sec ⊕ L` are within the probability that
the view is misshapen or `u_λ ∈ {0, L}` in total variation. -/
theorem ParamSet.measureETVDist_realBody_dummyBody (hp : p ∈ allParamSets)
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (sk w0 : ByteArray) (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (hw : (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
      (sk.extract 0 p.owfInputBytes)).size = p.ell / 8) (hw0 : w0.size = p.ell / 8)
    (s : p.TreeSignerState) (hiv : s.2.2.2.1.size = ivBytes) {D : ℕ}
    (z : ByteArray × Array ℕ × ByteArray) (hz : z.2.1 = p.grindHidden s.1.1)
    (hD : ∀ i < p.tau, Nat.log 2 (2 * p.posInTree i z.2.1[i]! + 2) < D)
    (c1 : p.Challenge) (c2 : p.ChallengeRest) (sec : ℕ) (st : DomainState p.h5Spec p.H5In) :
    let owfIn := sk.extract 0 p.owfInputBytes
    let key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)
    let L := witnessDiff (p.extendWitness key owfIn) w0
    letI : MeasurableSpace ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := ⊤
    measureETVDist (p.treeViewHybrid D z >>= p.realBody t sk s sec c1 c2 st)
        (p.treeViewHybrid D z >>= p.dummyBody t w0 owfIn (owf p key owfIn) s
          (sec ^^^ L % 2 ^ p.lambda) c1 c2 st) ≤
      Pr{let V ← p.treeViewHybrid D z}[¬ p.ViewSized (p.grindHidden s.1.1) V ∨
        p.uLam (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) = 0 ∨
        p.uLam (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) = L % 2 ^ p.lambda]
    := by
  -- Strategy: draw the dummy signer's view through the swap's move, which keeps its law; off the
  -- bad event, the two runs agree in distribution (`swapBody_evalDistEq`).
  intro owfIn key L
  let _ : MeasurableSpace ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := ⊤
  have hl := eight_mul_ell_div hp
  have hL : L < 2 ^ p.ell := by
    have h1 := Assay.ofLE_lt (p.extendWitness key owfIn); have h2 := Assay.ofLE_lt w0
    rw [hw, hl] at h1; rw [hw0, hl] at h2
    exact Nat.xor_lt_two_pow h1 h2
  have hmove := p.swapView_evalDistEq t hp (p.extendWitness key owfIn) w0 owfIn (owf p key owfIn)
    s.2.2.2.1 s.1.1 c1 c2 z hz hD hL
  rw [measureETVDist_congr_right_of_evalDistEq _ (hmove.symm.bind_left _), bind_map_left]
  refine measureETVDist_bind_left_le_prEvent_of_evalDistEq _ _ _ _ fun V hV => ?_
  simp only [not_or, not_not] at hV
  obtain ⟨hVs, hne, hneL⟩ := hV
  exact (p.swapBody_evalDistEq t hp htab hcrt hbasis hshape sk w0 hsk hacc hw hw0 s hiv hVs c1 c2
    sec st hne hneL).symm

/-- Moving every hidden leaf by `x` moves `u_λ` by `x`'s first `λ` bits. -/
theorem ParamSet.uLam_viewShift (hp : p ∈ allParamSets) (gr : Option (ByteArray × ℕ))
    (iv : ByteArray) {V : TreeView p.TreeKey ByteArray} (hV : p.ViewSized (p.grindHidden gr) V)
    {x : ℕ} (hx : x < 2 ^ (8 * p.voleBytes)) :
    p.uLam (p.smallVolesOf (p.viewExps iv (p.grindHidden gr)
        (p.viewShift (p.grindHidden gr) (fun _ => x) 0 V))) =
      p.uLam (p.smallVolesOf (p.viewExps iv (p.grindHidden gr) V)) ^^^ x % 2 ^ p.lambda := by
  have htau : 0 < p.tau := (tau_pos_two_le_leaves p hp).1
  have hle := lambda_le_ell p hp
  have hvalid : ∀ i < p.tau, (p.grindHidden gr)[i]! < p.width i := fun i hi =>
    decodeChallenge_lt p _ i hi
  have hr : ∀ i < p.tau, (p.viewExps iv (p.grindHidden gr) V i).size = 2 ^ p.depth i :=
    fun i _ => p.size_viewExps iv _ V i
  obtain ⟨-, hu', -⟩ := smallVolesOf_shift p ((gr.map Prod.fst).getD ByteArray.empty)
    (p.viewExps iv (p.grindHidden gr) V) hr (fun _ => x)
  have hcongr : p.smallVolesOf (p.viewExps iv (p.grindHidden gr)
      (p.viewShift (p.grindHidden gr) (fun _ => x) 0 V)) =
      p.smallVolesOf (fun i => (p.viewExps iv (p.grindHidden gr) V i).setIfInBounds
        (p.decodeChallenge ((gr.map Prod.fst).getD ByteArray.empty))[i]!
        ((p.viewExps iv (p.grindHidden gr) V i)[(p.decodeChallenge
          ((gr.map Prod.fst).getD ByteArray.empty))[i]!]! ^^^ x)) :=
    p.smallVolesOf_congr fun i hi => p.viewExps_viewShift hp hvalid hV _ (fun _ _ => hx) 0 iv hi
  unfold ParamSet.uLam
  rw [hcongr, hu' 0 htau]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [slice, Nat.shiftRight_zero, Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases hb : b < p.lambda
  · have hb' : b < p.ell := lt_of_lt_of_le hb hle
    simp [hb, hb']
  · simp [hb]

/-- **`u_λ` hits any value with probability at most `2^-λ`** under the hybrid view. -/
theorem ParamSet.prEvent_uLam_eq_le (hp : p ∈ allParamSets) (gr : Option (ByteArray × ℕ))
    (iv : ByteArray) {D : ℕ} (z : ByteArray × Array ℕ × ByteArray)
    (hz : z.2.1 = p.grindHidden gr)
    (hD : ∀ i < p.tau, Nat.log 2 (2 * p.posInTree i z.2.1[i]! + 2) < D) (c : ℕ) :
    Pr{let V ← p.treeViewHybrid D z}[p.uLam (p.smallVolesOf (p.viewExps iv (p.grindHidden gr) V))
      = c] ≤ (2 ^ p.lambda : ℝ≥0∞)⁻¹ := by
  -- Strategy: moving the hidden leaves by any `x < 2^λ` keeps the view's law and moves `u_λ` by
  -- `x`, so the `2^λ` disjoint events `u_λ = c ⊕ x` have equal probability.
  obtain ⟨zi, zh, zu⟩ := z
  simp only at hz; subst hz
  have hvalid : ∀ i < p.tau, (p.grindHidden gr)[i]! < p.width i := fun i hi =>
    decodeChallenge_lt p _ i hi
  have hle := lambda_le_ell p hp
  set f := fun V => p.uLam (p.smallVolesOf (p.viewExps iv (p.grindHidden gr) V)) with hf
  by_cases hc : c < 2 ^ p.lambda
  swap
  · rw [prEvent_eq_zero_of_forall_mem_support _ (fun V => f V = c) fun V _ h => hc (by
      rw [← h]; exact p.uLam_lt _)]
    exact zero_le
  have hshift : ∀ x ∈ Finset.range (2 ^ p.lambda),
      Pr{let V ← p.treeViewHybrid D (zi, p.grindHidden gr, zu)}[f V = c ^^^ x] =
        Pr{let V ← p.treeViewHybrid D (zi, p.grindHidden gr, zu)}[f V = c] := fun x hx => by
    have hxl : x < 2 ^ p.lambda := Finset.mem_range.1 hx
    have hx' : x < 2 ^ (8 * p.voleBytes) := lt_of_lt_of_le hxl
      (Nat.pow_le_pow_right (by omega) (by unfold ParamSet.voleBytes ParamSet.ellHat; omega))
    have hlaw := p.treeViewHybrid_viewShift_evalDistEq hp (zi, p.grindHidden gr, zu) hvalid hD
      (x := fun _ => x) (fun _ _ => hx') (A := 0) (by positivity)
    rw [← hlaw.prEvent_eq, prEvent_map]
    refine prEvent_congr_of_support _ _ _ fun V hV => ?_
    rw [hf]; dsimp only
    rw [p.uLam_viewShift hp gr iv (p.viewSized_of_mem hp hvalid hV) hx', Nat.mod_eq_of_lt hxl]
    constructor
    · intro h
      have := congrArg (· ^^^ x) h
      simpa [Nat.xor_assoc] using this
    · intro h; rw [h]
  have hsum := prEvent_eq_sum_of_support (Finset.range (2 ^ p.lambda))
    (p.treeViewHybrid D (zi, p.grindHidden gr, zu)) (fun V => f V < 2 ^ p.lambda)
    (fun x V => f V = c ^^^ x) (fun V _ => ⟨fun h => ⟨c ^^^ f V, Finset.mem_range.2
      (Nat.xor_lt_two_pow hc h), by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩,
        fun _ => p.uLam_lt _⟩)
    (fun V _ x _ y _ hx hy => by
      have := hx.symm.trans hy
      have := congrArg (c ^^^ ·) this
      simpa [← Nat.xor_assoc] using this)
  rw [Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h1 : (2 ^ p.lambda : ℝ≥0∞) * Pr{let V ← p.treeViewHybrid D (zi, p.grindHidden gr, zu)}[
      f V = c] ≤ 1 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow, ← hsum]; exact prEvent_le_one _
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact h1

/-- **One signature, real against dummy witness, within `2 · 2^-λ`.** -/
theorem ParamSet.measureETVDist_realBody_dummyBody_le (hp : p ∈ allParamSets)
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (sk w0 : ByteArray) (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (hw : (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
      (sk.extract 0 p.owfInputBytes)).size = p.ell / 8) (hw0 : w0.size = p.ell / 8)
    (s : p.TreeSignerState) (hiv : s.2.2.2.1.size = ivBytes) {D : ℕ}
    (z : ByteArray × Array ℕ × ByteArray) (hz : z.2.1 = p.grindHidden s.1.1)
    (hD : ∀ i < p.tau, Nat.log 2 (2 * p.posInTree i z.2.1[i]! + 2) < D)
    (c1 : p.Challenge) (c2 : p.ChallengeRest) (sec : ℕ) (st : DomainState p.h5Spec p.H5In) :
    let owfIn := sk.extract 0 p.owfInputBytes
    let key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)
    let L := witnessDiff (p.extendWitness key owfIn) w0
    letI : MeasurableSpace ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := ⊤
    measureETVDist (p.treeViewHybrid D z >>= p.realBody t sk s sec c1 c2 st)
        (p.treeViewHybrid D z >>= p.dummyBody t w0 owfIn (owf p key owfIn) s
          (sec ^^^ L % 2 ^ p.lambda) c1 c2 st) ≤ 2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹ := by
  intro owfIn key L
  let _ : MeasurableSpace ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := ⊤
  have hvalid : ∀ i < p.tau, z.2.1[i]! < p.width i := fun i hi => by
    rw [hz]; exact decodeChallenge_lt p _ i hi
  refine (p.measureETVDist_realBody_dummyBody t hp htab hcrt hbasis hshape sk w0 hsk hacc hw hw0
    s hiv z hz hD c1 c2 sec st).trans ?_
  refine (prEvent_or_le _ _ _).trans ?_
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun V hV h => h (by
    obtain ⟨zi, zh, zu⟩ := z
    simp only at hz hvalid; subst hz
    exact p.viewSized_of_mem hp hvalid hV), zero_add, two_mul]
  exact (prEvent_or_le _ _ _).trans (add_le_add
    (p.prEvent_uLam_eq_le hp s.1.1 s.2.2.2.1 z hz hD 0)
    (p.prEvent_uLam_eq_le hp s.1.1 s.2.2.2.1 z hz hD _))

/-- **The dummy-witness finish**: the batch vector commitment, `chall_1`, `chall_2`, and the
pieces of the signer with witness `w0` and the verifier's `ã₀`. -/
noncomputable def ParamSet.dummyFinish (w0 owfIn owfOut : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (gv : Array (ℕ × ℕ)) :
    ProbComp (ByteArray × p.cmaSpec.QueryCache) := do
  let b ← p.bavcRun s V
  let c1 ← $ᵗ p.Challenge
  let c2 ← $ᵗ p.ChallengeRest
  pure (p.signOut s (p.a0Phase t w0 owfIn owfOut s.2.1 s.2.2.1 (p.viewHi V) b.1
    (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) gv
    (p.kSides t ((s.1.1.map Prod.fst).getD ByteArray.empty) gv) s.1.1) b.2 c1 c2)

/-- **One signing call, real against dummy witness**: in the domain game, the tree-sampling
signer with derivation mask `sec` and the dummy-witness signer with mask `sec ⊕ L` are within
`2 · 2^-λ` in total variation, for a start whose outputs carry the IV size, the hidden leaves of
their grinding outcome and a depth past them. -/
theorem ParamSet.measureETVDist_worldSigner_dummy_le (hp : p ∈ allParamSets)
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (sk w0 : ByteArray) (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (hw : (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
      (sk.extract 0 p.owfInputBytes)).size = p.ell / 8) (hw0 : w0.size = p.ell / 8) (D : ℕ)
    (start : ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState))
    (hstart : ∀ a ∈ support start, a.2.2.2.2.1.size = ivBytes ∧
      a.1.2.1 = p.grindHidden a.2.1.1 ∧
      ∀ i < p.tau, Nat.log 2 (2 * p.posInTree i a.1.2.1[i]! + 2) < D)
    (sec : ℕ) (st : DomainState p.h5Spec p.H5In) :
    let owfIn := sk.extract 0 p.owfInputBytes
    let key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)
    let L := witnessDiff (p.extendWitness key owfIn) w0
    letI : MeasurableSpace ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := ⊤
    measureETVDist
        ((simulateQ (domainImpl p.h5Spec p.H5In H5Out)
          (p.worldSignerWith t D start sec (p.treeSignerFinishGv t sk))).run st)
        ((simulateQ (domainImpl p.h5Spec p.H5In H5Out)
          (p.worldSignerWith t D start (sec ^^^ L % 2 ^ p.lambda)
            (p.dummyFinish t w0 owfIn (owf p key owfIn)))).run st) ≤
      2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹ := by
  -- Strategy: both signers draw the challenges right after the view; draw them before it, and
  -- bound each call after the start and the challenges (`measureETVDist_realBody_dummyBody_le`).
  intro owfIn key L
  let _ : MeasurableSpace ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In) := ⊤
  rw [measureETVDist_congr_left_of_evalDistEq _ (p.run_worldSignerWith_evalDistEq t D start sec
      (p.treeSignerFinishGv t sk) (fun s V gv b => p.gvPhase t sk s.2.1 s.2.2.1 (p.viewHi V) b
        (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) gv s.1.1)
      (fun s V gv => p.treeSignerFinishGv_eq t sk s V gv) st),
    measureETVDist_congr_right_of_evalDistEq _ (p.run_worldSignerWith_evalDistEq t D start _
      (p.dummyFinish t w0 owfIn (owf p key owfIn)) (fun s V gv b => p.a0Phase t w0 owfIn
        (owf p key owfIn) s.2.1 s.2.2.1 (p.viewHi V) b
        (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) gv
        (p.kSides t ((s.1.1.map Prod.fst).getD ByteArray.empty) gv) s.1.1)
      (fun s V gv => rfl) st)]
  refine measureETVDist_bind_le_of_mem_support _ _ _ fun a ha => ?_
  obtain ⟨hiv, hz, hD⟩ := hstart a ha
  have hswap : ∀ R : TreeView p.TreeKey ByteArray → p.Challenge → p.ChallengeRest →
      ProbComp ((ByteArray × p.cmaSpec.QueryCache) × DomainState p.h5Spec p.H5In),
      (do let V ← p.treeViewHybrid D a.1; let c1 ← $ᵗ p.Challenge; let c2 ← $ᵗ p.ChallengeRest
          R V c1 c2) =ᵈ
        (do let c1 ← $ᵗ p.Challenge; let c2 ← $ᵗ p.ChallengeRest
            let V ← p.treeViewHybrid D a.1; R V c1 c2) := fun R =>
    (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
      (EvalDistEq.bind_right _ fun c1 => OracleComp.EvalDistEq.bind_bind_swap _ _ _)
  rw [measureETVDist_congr_left_of_evalDistEq _ (hswap _),
    measureETVDist_congr_right_of_evalDistEq _ (hswap _)]
  refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun c1 =>
    measureETVDist_bind_left_le_of_forall_le _ _ _ fun c2 => ?_
  exact p.measureETVDist_realBody_dummyBody_le t hp htab hcrt hbasis hshape sk w0 hsk hacc hw hw0
    a.2 hiv a.1 hz hD c1 c2 sec st

end FAEST
