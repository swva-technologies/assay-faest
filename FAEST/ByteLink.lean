/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import FAEST.RouterInvariant

/-!
# An accepted forgery is an accepted chained proof

The deterministic half of the reduction of the byte-level signatures' EUF-NMA to the chained
experiment of `FAEST.ParamSet.byteGames`: at the end of a run through the router, if the forged
signature verifies and no binding break happened, the chained verifier on the forged proof finds
every query in the chain's cache and accepts.

## Main results

* `FAEST.chall1Fields_append`, `FAEST.chall2Message_append`, `FAEST.chall3Message_append` — the
  router reads the verifier's messages back from the challenge hashes' inputs.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp RoundByRound Assay Assay.MultiRound Assay.RandomOracle

/-! ## Sizes -/

/-- Every parameter set has a whole number of bytes in `λ`. -/
theorem lambda_mod_eight : ∀ p ∈ allParamSets, p.lambda % 8 = 0 := by
  decide

/-- A tagged hash read from a cache has its output length. -/
theorem ParamSet.size_cacheTagged (p : ParamSet) (c : p.byteSpec.QueryCache) (tag : HashTag)
    (x : ByteArray) : (p.cacheTagged c tag x).size = p.outLength tag := by
  unfold ParamSet.cacheTagged
  split
  · next y _ => cases tag <;> exact y.2
  · show (Array.replicate _ (0 : UInt8)).size = _
    simp

/-- Four field elements as bytes take `4 (λ/8)` bytes. -/
theorem ParamSet.size_elemsBytes_four (p : ParamSet) (f : ℕ → ℕ) :
    (p.elemsBytes ((Array.range 4).map f)).size = 4 * (p.lambda / 8) := by
  have key : ∀ (l : List ℕ) (acc : ByteArray), (l.foldl (fun acc x =>
      acc ++ bytesOf x (p.lambda / 8)) acc).size = acc.size + l.length * (p.lambda / 8) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro acc
      rw [List.foldl_cons, ih, ByteArray.size_append, bytesOf, size_toLE, List.length_cons]
      ring
  rw [ParamSet.elemsBytes, ← Array.foldl_toList, key]
  simp

/-- **The verifier's `ã_0` is a field element**: below `2^λ`. -/
theorem verifierA0_lt {p : ParamSet} (hp : p ∈ allParamSets) (pk chall2 : ByteArray)
    (vr : VoleReconstruction) (s : SigFields) : p.verifierA0 pk chall2 vr s < 2 ^ p.lambda := by
  -- `ã_0` is an exclusive or of products in the field, folded from a product.
  have hmul : ∀ a b, p.field.mul a b < 2 ^ p.lambda := fun a b => by
    rw [← field_bits p]; exact p.field.mul_lt (field_wellFormed hp) a b
  have hfold : ∀ (g : ℕ → ℕ), (∀ j, g j < 2 ^ p.lambda) → ∀ (l : List ℕ) (init : ℕ),
      init < 2 ^ p.lambda → l.foldl (fun acc j => acc ^^^ g j) init < 2 ^ p.lambda := by
    intro g hg l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun init h => ih _ (Nat.xor_lt_two_pow h (hg a))
  rw [ParamSet.verifierA0, p.verifyOwf_eq]
  refine hfold _ (fun j => hmul _ _) _ _ ?_
  simp only [ZkHash.finalize, (ZkHash.updateAll_keys _ _).1]
  rw [getElem!_pos _ 0 (by simp)]
  simp only [Array.getElem_map, Array.getElem_range]
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hmul _ _) (hmul _ _)) ?_
  rw [getElem!_pos _ 0 (by simp)]
  simp only [Array.getElem_append_left (by simp : 0 < #[_].size), List.getElem_toArray,
    List.getElem_cons_zero]
  exact hfold _ (fun j => hmul _ _) _ _ (Nat.two_pow_pos _)

/-- The recomputed `ṽ` has four field elements' bytes. -/
theorem ParamSet.size_verifierDHash (p : ParamSet) (chall1 : ByteArray) (vr : VoleReconstruction)
    (uTilde : ByteArray) : (p.verifierDHash chall1 vr uTilde).size = 4 * (p.lambda / 8) :=
  p.size_elemsBytes_four _

/-- The fields of a full-size signature have their lengths. -/
theorem size_sigFields {p : ParamSet} (hp : p ∈ allParamSets) {sig : ByteArray}
    (hs : sig.size = p.sigBytes) :
    (p.sigFields sig).c.size = p.offCMult ∧
      (p.sigFields sig).cMult.size = p.offUTilde - p.offCMult ∧
      (p.sigFields sig).uTilde.size = 4 * (p.lambda / 8) ∧
      (p.sigFields sig).a1toi.size = 6 * (p.lambda / 8) ∧
      p.tau * p.comBytes ≤ (p.sigFields sig).decom.size ∧
      (p.sigFields sig).ivPre.size = p.offCtr - p.offIvPre := by
  have h := (ell_mod_eight_and_offCtr p hp).2
  simp only [ParamSet.sigFields, ByteArray.size_extract, hs]
  simp only [ParamSet.offCtr, ParamSet.offIvPre, ParamSet.offChall3, ParamSet.offDecom,
    ParamSet.offA1toi, ParamSet.offD, ParamSet.offUTilde] at h ⊢
  omega

/-- The commitment of a reconstruction from a cache has `h1Bytes` bytes. -/
theorem size_h_of_voleReconstructWith {p : ParamSet}
    {c : p.bavcSpec.QueryCache} {hash5 : ByteArray → ByteArray} {t : Crt.Tables} {iv chall3 decom
        cc cMult : ByteArray}
    {r : VoleReconstruction}
    (hr : p.voleReconstructWith (p.cacheHash0 c) (p.cacheHash1 c) hash5 t iv chall3 decom cc cMult =
      some r) : r.h.size = p.h1Bytes := by
  rw [voleReconstructWith_eq_voleFromBavc] at hr
  obtain ⟨keys, -, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact p.size_cacheHash1 _ _

/-! ## Reading the messages back -/

/-- **The router reads the verifier's `H9` input back**: `μ ‖ h ‖ c ‖ c_mult ‖ iv_pre`. -/
theorem ParamSet.chall1Fields_append (p : ParamSet) {mu h c cMult ivPre : ByteArray}
    (hmu : mu.size = 2 * (p.lambda / 8)) (hh : h.size = p.h1Bytes) (hc : c.size = p.offCMult)
    (hm : cMult.size = p.offUTilde - p.offCMult) (hi : ivPre.size = p.offCtr - p.offIvPre) :
    p.chall1Fields (mu ++ h ++ c ++ cMult ++ ivPre) = (mu, h, c, cMult, ivPre) := by
  -- Drop the suffixes after each field, then read the field off its prefix.
  simp only [ParamSet.chall1Fields]
  generalize p.offUTilde - p.offCMult = D at hm ⊢
  generalize p.offCtr - p.offIvPre = E at hi ⊢
  generalize 2 * (p.lambda / 8) = A at hmu ⊢
  generalize p.h1Bytes = B at hh ⊢
  generalize p.offCMult = C at hc ⊢
  subst hmu hh hc hm hi
  have drop : ∀ (a b : ByteArray) {i j : ℕ}, j ≤ a.size → (a ++ b).extract i j = a.extract i j :=
    fun a b _ _ h => Kat.Bytes.extract_append_of_le a b h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> dsimp only
  · rw [drop, drop, drop, ByteArray.extract_append_eq_left rfl] <;>
      simp only [ByteArray.size_append] <;> omega
  · rw [drop, drop, drop, ByteArray.extract_append_eq_right rfl rfl] <;>
      simp only [ByteArray.size_append] <;> omega
  · rw [drop, drop, ByteArray.extract_append_eq_right (by simp) (by simp)] <;>
      simp only [ByteArray.size_append] <;> omega
  · rw [drop, ByteArray.extract_append_eq_right (by simp) (by simp)]
    simp only [ByteArray.size_append]
    omega
  · rw [ByteArray.extract_append_eq_right (by simp) (by simp)]

/-- **The router reads the verifier's `H10` input back**: `chall_1 ‖ ũ ‖ ṽ ‖ d` starts with
`chall_1` and carries `ũ`, `ṽ` and `d`. -/
theorem ParamSet.chall2Message_append (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    {ch1 uTilde vTilde d : ByteArray} (h1 : ch1.size = p.chall1Length)
    (hu : uTilde.size = 4 * (p.lambda / 8)) (hv : vTilde.size = 4 * (p.lambda / 8))
    (hd : d.size = p.ell / 8) :
    (ch1 ++ uTilde ++ vTilde ++ d).extract 0 p.chall1Length = ch1 ∧
      p.chall2Message (ch1 ++ uTilde ++ vTilde ++ d) =
        (p.hashValues uTilde, p.hashValues vTilde, p.correction d) := by
  simp only [ParamSet.chall2Message]
  rw [← h1, ← hu, ← hd]
  have drop : ∀ (a b : ByteArray) {i j : ℕ}, j ≤ a.size → (a ++ b).extract i j = a.extract i j :=
    fun a b _ _ h => Kat.Bytes.extract_append_of_le a b h
  simp only [Prod.mk.injEq]
  refine ⟨?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩
  · rw [drop, drop, ByteArray.extract_append_eq_left rfl] <;>
      simp only [ByteArray.size_append] <;> omega
  · rw [drop, drop, ByteArray.extract_append_eq_right rfl rfl] <;>
      simp only [ByteArray.size_append] <;> omega
  · rw [drop, ByteArray.extract_append_eq_right (by simp only [ByteArray.size_append])
      (by simp only [ByteArray.size_append]; omega)]
    simp only [ByteArray.size_append]
    omega
  · rw [ByteArray.extract_append_eq_right (by simp only [ByteArray.size_append]; omega)
      (by simp only [ByteArray.size_append]; omega)]

/-- **The router reads the verifier's `H11` input back**: `chall_2 ‖ ã_0 ‖ ã_1 … ã_6 ‖ ctr`
starts with `chall_2` and carries `ã_0` (below `2^λ`) and `ã_1, …, ã_6`. -/
theorem ParamSet.chall3Message_append (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hl : p.lambda % 8 = 0) {ch2 a1toi ctr : ByteArray} {a0 : ℕ} (h2 : ch2.size = p.chall2Length)
    (ha0 : a0 < 2 ^ p.lambda) (ha : a1toi.size = 6 * (p.lambda / 8)) :
    (ch2 ++ bytesOf a0 (p.lambda / 8) ++ a1toi ++ ctr).extract 0 p.chall2Length = ch2 ∧
      p.chall3Message (ch2 ++ bytesOf a0 (p.lambda / 8) ++ a1toi ++ ctr) =
        p.checkCoefficients a0 a1toi := by
  have drop : ∀ (a b : ByteArray) {i j : ℕ}, j ≤ a.size → (a ++ b).extract i j = a.extract i j :=
    fun a b _ _ h => Kat.Bytes.extract_append_of_le a b h
  have hb : (bytesOf a0 (p.lambda / 8)).size = p.lambda / 8 := size_toLE _ _
  simp only [ParamSet.chall3Message]
  rw [← h2, ← ha]
  refine ⟨?_, ?_⟩
  · rw [drop, drop, ByteArray.extract_append_eq_left rfl] <;>
      simp only [ByteArray.size_append] <;> omega
  · rw [drop, drop, ByteArray.extract_append_eq_right rfl (by rw [hb]), drop,
      ByteArray.extract_append_eq_right (by simp only [ByteArray.size_append, hb])
        (by simp only [ByteArray.size_append, hb])]
    · rw [bytesOf, ofLE_toLE (by rwa [show 8 * (p.lambda / 8) = p.lambda by omega])]
    all_goals simp only [ByteArray.size_append, hb]; omega

/-! ## The extracted response at a snapshot is the verifier's -/

/-- The `H0` and `H1` entries of a trace are its `.inl` entries. -/
theorem ParamSet.mem_bavcTrace (p : ParamSet)
    {l : List ((q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q)}
    {t : ByteArray ⊕ ByteArray} {y : p.bavcSpec.Range t} :
    (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ p.bavcTrace l ↔
      (⟨.inl t, y⟩ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q) ∈
        l := by
  simp only [ParamSet.bavcTrace, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, y'⟩, hq, he⟩
    rcases q with q | q
    · simp only [Option.some.injEq, Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [eq_of_heq he] at hq
      exact hq
    · simp at he
  · exact fun h => ⟨_, h, rfl⟩

/-- **The extracted response at a snapshot is the verifier's.** Let the snapshot `m` of the
mirror be taken after the extra queries of the `H9` input `μ ‖ h ‖ c ‖ c_mult ‖ iv_pre`, and the
mirror `M` later. If the verifier reconstructs the VOLE from `M`'s hashes, with commitment `h` and
every query of the reconstruction cached, and `M` has no binding break (no graph flag of the
commitments) and no leaf commitment among its `H1` inputs is ambiguous at `iv`, then the
extracted response at `m` is the verifier's, in every parameter set. -/
theorem ParamSet.snapshotResponse_eq_of_not_leafAmbiguous (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)
        {m M : p.ByteMirror}
    (htrm : ∀ q (y : p.byteSpec.Range q),
      (⟨q, y⟩ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q) ∈
        m.2 ↔ m.1 q = some y)
    (htrM : ∀ q (y : p.byteSpec.Range q),
      (⟨q, y⟩ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q) ∈
        M.2 ↔ M.1 q = some y)
    (hl : ∃ l, M.2 = l ++ m.2) (hle : ∀ q (y : p.byteSpec.Range q), m.1 q = some y → M.1 q = some y)
    {mu h c cMult ivPre : ByteArray} (hext : p.ExtrasCached m (mu ++ h ++ c ++ cMult ++ ivPre))
    (hmu : mu.size = 2 * (p.lambda / 8)) (hh : h.size = p.h1Bytes) (hc : c.size = p.offCMult)
    (hm : cMult.size = p.offUTilde - p.offCMult) (hi : ivPre.size = p.offCtr - p.offIvPre)
    {chall3 decom : ByteArray} (hs : chall3.size = p.lambda / 8) {vr : VoleReconstruction}
    (hvr : p.voleReconstructWith (p.cacheHash0 (p.bavcCache M.1)) (p.cacheHash1 (p.bavcCache M.1))
      hash5 t (p.cacheTagged M.1 .iv (ivPre ++ mu)) chall3 decom c cMult = some vr) (hvh : vr.h = h)
    (hdecom : p.tau * p.comBytes ≤ decom.size)
    (hcov : ∀ qs, p.bavcQueries (p.cacheHash0 (p.bavcCache M.1)) (p.cacheHash1 (p.bavcCache M.1))
      decom (p.decodeChallenge chall3) (p.cacheTagged M.1 .iv (ivPre ++ mu)) = some qs →
        ∀ x ∈ qs, (M.1 (.inl (.inr x))).isSome)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace M.2))
    (hamb : ∀ u, (p.bavcCache M.1) (.inl (p.cacheTagged M.1 .iv (ivPre ++ mu))) = some u →
      ¬ p.LeafAmbiguous (p.knownInputs (p.bavcTrace M.2)) (p.cacheTagged M.1 .iv (ivPre ++ mu))
        u.1) :
    p.snapshotResponse hash5 t m (mu ++ h ++ c ++ cMult ++ ivPre) ⟨chall3, hs⟩ =
      some (p.keyVector vr.qRows vr.qBar) := by
  -- `not_bindingBreak_of_states_of_not_leafAmbiguous` at the snapshot and the end, on their `H0` and `H1` parts.
  classical
  have hf := p.chall1Fields_append hmu hh hc hm hi
  unfold ParamSet.ExtrasCached at hext
  rw [hf] at hext
  obtain ⟨hivm, hum, hhm⟩ := hext
  obtain ⟨ivy, hivy⟩ := Option.isSome_iff_exists.1 hivm
  have hiv : p.cacheTagged m.1 .iv (ivPre ++ mu) = p.cacheTagged M.1 .iv (ivPre ++ mu) := by
    rw [p.cacheTagged_of_eq hivy, p.cacheTagged_of_eq (hle _ _ hivy)]
  rw [hiv] at hum
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hum
  obtain ⟨yh, hyh⟩ := Option.isSome_iff_exists.1 hhm
  obtain ⟨l, hl⟩ := hl
  have hnot := not_bindingBreak_of_states_of_not_leafAmbiguous hp hash5 t (h := h)
    (iv := p.cacheTagged M.1 .iv (ivPre ++ mu)) (chall3, decom, c, cMult)
    (s₁ := (p.bavcCache m.1, p.bavcTrace m.2)) (s₂ := (p.bavcCache M.1, p.bavcTrace M.2))
    (fun t y => p.mem_bavcTrace.trans (htrm _ _)) hu hyh
    (l := p.bavcTrace l) (by simp [ParamSet.bavcTrace, hl, List.filterMap_append])
    (fun t y h => hle _ _ h) (fun t y => p.mem_bavcTrace.trans (htrM _ _)) hcov hflag
    fun hla => hamb u (hle _ _ hu) (p.leafAmbiguous_mono (known := p.knownInputs (p.bavcTrace m.2))
      (fun x hx => by
        obtain ⟨y, hy⟩ := hx
        refine ⟨y, ?_⟩
        rw [hl]
        simp only [ParamSet.bavcTrace, List.filterMap_append] at hy ⊢
        exact List.mem_append_right _ hy) hla)
  simp only [ParamSet.BindingBreak, not_exists, not_and, not_not] at hnot
  have hext := hnot vr hvr hvh hdecom
  unfold ParamSet.snapshotResponse
  rw [hf]
  dsimp only
  rw [hiv, hext]
  rfl

/-- **The extracted response at a snapshot is the verifier's.** Let the snapshot `m` of the
mirror be taken after the extra queries of the `H9` input `μ ‖ h ‖ c ‖ c_mult ‖ iv_pre`, and the
mirror `M` later. If the verifier reconstructs the VOLE from `M`'s hashes, with commitment `h` and
every query of the reconstruction cached, and `M` has no binding break (no graph flag of the
commitments, no bad `H0` answer), then the extracted response at `m` is the verifier's. -/
theorem ParamSet.snapshotResponse_eq (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)
        {m M : p.ByteMirror}
    (htrm : ∀ q (y : p.byteSpec.Range q),
      (⟨q, y⟩ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q) ∈
        m.2 ↔ m.1 q = some y)
    (htrM : ∀ q (y : p.byteSpec.Range q),
      (⟨q, y⟩ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q) ∈
        M.2 ↔ M.1 q = some y)
    (hl : ∃ l, M.2 = l ++ m.2) (hle : ∀ q (y : p.byteSpec.Range q), m.1 q = some y → M.1 q = some y)
    {mu h c cMult ivPre : ByteArray} (hext : p.ExtrasCached m (mu ++ h ++ c ++ cMult ++ ivPre))
    (hmu : mu.size = 2 * (p.lambda / 8)) (hh : h.size = p.h1Bytes) (hc : c.size = p.offCMult)
    (hm : cMult.size = p.offUTilde - p.offCMult) (hi : ivPre.size = p.offCtr - p.offIvPre)
    {chall3 decom : ByteArray} (hs : chall3.size = p.lambda / 8) {vr : VoleReconstruction}
    (hvr : p.voleReconstructWith (p.cacheHash0 (p.bavcCache M.1)) (p.cacheHash1 (p.bavcCache M.1))
      hash5 t (p.cacheTagged M.1 .iv (ivPre ++ mu)) chall3 decom c cMult = some vr) (hvh : vr.h = h)
    (hdecom : p.tau * p.comBytes ≤ decom.size)
    (hcov : ∀ qs, p.bavcQueries (p.cacheHash0 (p.bavcCache M.1)) (p.cacheHash1 (p.bavcCache M.1))
      decom (p.decodeChallenge chall3) (p.cacheTagged M.1 .iv (ivPre ++ mu)) = some qs →
        ∀ x ∈ qs, (M.1 (.inl (.inr x))).isSome)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace M.2))
    (hbad : ¬ (p.bavcCache M.1).HasBadAnswer p.uhashBad) :
    p.snapshotResponse hash5 t m (mu ++ h ++ c ++ cMult ++ ivPre) ⟨chall3, hs⟩ =
      some (p.keyVector vr.qRows vr.qBar) :=
  -- An ambiguous commitment makes the cached `H0(iv)` bad.
  p.snapshotResponse_eq_of_not_leafAmbiguous hp hash5 t htrm htrM hl hle hext hmu hh hc hm hi hs
    hvr hvh hdecom hcov hflag fun u hu ⟨i, hi', _, _, _, _, r, r', hr, hr', hc', hc'', hne⟩ =>
      hbad ⟨_, u, hu, i, hi', ⟨r, hr⟩, ⟨r', hr'⟩, hne, hc'.trans hc''.symm⟩

/-! ## The chained verifier on the forged proof -/

/-- The chained verifier's rejection is decidable, classically. -/
noncomputable instance ParamSet.decRejects (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) (t : Crt.Tables) :
    ∀ context message, Decidable ((p.byteGames hp t).rejects context message) :=
  fun _ _ => Classical.dec _

/-- The batched constraints do not depend on how they are counted. -/
theorem ParamSet.batch_byteConstraints (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (pk : ByteArray) (r : p.ChallengeRest) :
    Vole.batch (p.byteConstraints pk) (p.zkBatch p.byteCount r) =
      Vole.batch (p.transcriptConstraints (p.pkIn pk) (p.pkOut pk))
        (p.zkBatch (p.ell + p.constraintCount (p.pkIn pk) (p.pkOut pk)) r) := by
  have key : ∀ (n n' : ℕ) (e : n = n')
      (f : Fin n' → MvPolynomial (Fin (p.ell + 6 + 4)) (AdjoinRoot p.field.modulus)),
      Vole.batch (fun j => f (Fin.cast e j)) (p.zkBatch n r) = Vole.batch f (p.zkBatch n' r) := by
    intro n n' e f
    subst e
    simp only [Fin.cast_eq_self]
  unfold ParamSet.byteConstraints
  exact key _ _ _ _

/-- A chained query of round 1 cached at the router's point is cached at the query keyed by the
challenge its `H10` input starts with. -/
theorem ParamSet.cache_point2 (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) (t : Crt.Tables) {C : (p.byteGames hp t).chainSpec.QueryCache}
    {x : ByteArray} {y : p.ChallengeRest} (hC : ∀ h, C.toFn (p.point2 hp t x h) = some y)
    {y0 : p.Challenge} (hy0 : x.extract 0 p.chall1Length = y0.1) :
    C.toFn (⟨1, .inr ⟨0, y0⟩, (p.chall2Message x, x)⟩ : (p.byteGames hp t).ChainQuery) =
      some y := by
  obtain ⟨v, hv⟩ := y0
  subst hy0
  refine hC ?_
  simp only [ByteArray.size_extract, ParamSet.chall1Length] at hv ⊢
  omega

/-- A chained query of round 2 cached at the router's point is cached at the query keyed by the
challenge its `H11` input starts with. -/
theorem ParamSet.cache_point3 (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) (t : Crt.Tables) {C : (p.byteGames hp t).chainSpec.QueryCache}
    {x : ByteArray} {y : p.RawChallenge} (hC : ∀ h, C.toFn (p.point3 hp t x h) = some y)
    {y0 : p.ChallengeRest} (hy0 : x.extract 0 p.chall2Length = y0.1) :
    C.toFn (⟨2, .inr ⟨1, y0⟩, (p.chall3Message x, x)⟩ : (p.byteGames hp t).ChainQuery) =
      some y := by
  obtain ⟨v, hv⟩ := y0
  subst hy0
  refine hC ?_
  simp only [ByteArray.size_extract, ParamSet.chall2Length] at hv ⊢
  omega

attribute [local instance] KnowledgeExtractionFamily.chainSpec.sampleable

/-- **An ambiguous leaf commitment for a forgery** `(msg, sig)` under `pk`, on a mirror: `H0` is
cached at the IV that the verifier reads, `H4(iv_pre ‖ H8(pk ‖ msg))`, and some leaf commitment
among the mirror's `H1` inputs is ambiguous at that IV. -/
def ParamSet.LeafBad (p : ParamSet) (M : p.ByteMirror) (pk msg sig : ByteArray) : Prop :=
  ∃ u, (p.bavcCache M.1) (.inl (p.cacheTagged M.1 .iv ((p.sigFields sig).ivPre ++
      p.cacheTagged M.1 .mu (p.pkIn pk ++ p.pkOut pk ++ msg)))) = some u ∧
    p.LeafAmbiguous (p.knownInputs (p.bavcTrace M.2)) (p.cacheTagged M.1 .iv
      ((p.sigFields sig).ivPre ++ p.cacheTagged M.1 .mu (p.pkIn pk ++ p.pkOut pk ++ msg))) u.1

/-- **An accepted forgery is an accepted chained proof.** At a state of the router with its
invariant, if the verifier accepts `sig` on `msg` with the hashes of the mirror, every query of
the verifier is cached in the mirror, the mirror's `H1` queries do not win the graph game and no
leaf commitment among them is ambiguous at the forgery's IV, then the chained verifier on the
forged proof finds its three queries in the chain's cache and accepts, in every parameter set. -/
theorem chainVerify_forgedProof_of_not_leafBad {p : ParamSet} [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) {hash5 : ByteArray → ByteArray} {t : Crt.Tables}
        (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) {pk msg sig : ByteArray}
    {M : p.ByteMirror} {τ : p.Snapshots} {C : (p.byteGames hp t).chainSpec.QueryCache}
    (hinv : p.RouterInvExtra hp hash5 t pk ((M, τ), C))
    (hacc : p.verifyWith t (p.cacheHashes hash5 M.1) pk msg sig = true)
    (hcached : p.VerifierCached hash5 t M.1 pk msg sig)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace M.2))
    (hamb : ¬ p.LeafBad M pk msg sig) :
    ∃ ws, (simulateQ (p.byteGames hp t).chainSpec.romImpl
      ((p.byteGames hp t).fsChainVerifyTrace pk (p.forgedProof hp hash5 t (M, τ) pk msg sig))).run
          C =
        pure ((true, ws), C) := by
  -- The verifier's three challenges are cached in the mirror; the router's invariant puts them
  -- in the chain's cache at the forged proof's queries; the transcript is the verifier's, with
  -- the extracted response at the `H9` snapshot equal to the verifier's by binding.
  classical
  obtain ⟨⟨-, htr, h1, h2, h3, hsnap⟩, hextra⟩ := hinv
  simp only at htr h1 h2 h3 hsnap hextra
  obtain ⟨-, hsig, -, -, -, -⟩ := (verifyWith_eq_true_iff p t _ pk msg sig).1 hacc
  obtain ⟨hs, vr, -, hvr, hchain, hresp⟩ :=
    verifyWith_accepts hp htab hcrt (p.size_cacheHashes_ten hash5 M.1) hacc
  obtain ⟨-, -, -, hcov, hch⟩ := hcached
  obtain ⟨c1, c2, c3⟩ := hch vr hvr
  obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.1 c1
  obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.1 c2
  obtain ⟨y3, hy3⟩ := Option.isSome_iff_exists.1 c3
  have hci : p.challengeInputs hash5 t M.1 pk msg sig =
      (p.verifierMu (p.cacheHashes hash5 M.1) pk msg ++ vr.h ++ (p.sigFields sig).c ++
          (p.sigFields sig).cMult ++ (p.sigFields sig).ivPre,
        p.verifierChall1 (p.cacheHashes hash5 M.1) (p.verifierMu (p.cacheHashes hash5 M.1) pk msg)
            vr.h
            (p.sigFields sig) ++ (p.sigFields sig).uTilde ++
          p.verifierDHash (p.verifierChall1 (p.cacheHashes hash5 M.1)
            (p.verifierMu (p.cacheHashes hash5 M.1) pk msg) vr.h (p.sigFields sig)) vr
            (p.sigFields sig).uTilde ++ (p.sigFields sig).d,
        p.verifierChall2 (p.cacheHashes hash5 M.1) (p.verifierChall1 (p.cacheHashes hash5 M.1)
            (p.verifierMu (p.cacheHashes hash5 M.1) pk msg) vr.h (p.sigFields sig)) vr
            (p.sigFields sig) ++
          bytesOf (p.verifierA0 pk (p.verifierChall2 (p.cacheHashes hash5 M.1)
            (p.verifierChall1 (p.cacheHashes hash5 M.1) (p.verifierMu (p.cacheHashes hash5 M.1) pk
                msg) vr.h
              (p.sigFields sig)) vr (p.sigFields sig)) vr (p.sigFields sig)) (p.lambda / 8) ++
          (p.sigFields sig).a1toi ++ (p.sigFields sig).ctr) := by
    simp only [ParamSet.challengeInputs]
    rw [hvr]
    rfl
  obtain ⟨m', hτ, hC1⟩ := h1 _ _ hy1
  obtain ⟨hcs, hms, hus, has, hdecs, hivs⟩ := size_sigFields hp hsig
  have hds := size_sigFields_d hp hsig
  have ech1 : p.verifierChall1 (p.cacheHashes hash5 M.1) (p.verifierMu (p.cacheHashes hash5 M.1) pk
      msg) vr.h
      (p.sigFields sig) = y1.1 := by
    show p.cacheTagged M.1 .chall1 _ = _
    exact p.cacheTagged_of_eq hy1
  have ech2 : p.verifierChall2 (p.cacheHashes hash5 M.1) (p.verifierChall1 (p.cacheHashes hash5 M.1)
      (p.verifierMu (p.cacheHashes hash5 M.1) pk msg) vr.h (p.sigFields sig)) vr (p.sigFields sig) =
        y2.1 := by
    show p.cacheTagged M.1 .chall2 _ = _
    exact p.cacheTagged_of_eq hy2
  have ech3 : y3.1 = (p.sigFields sig).chall3 := by
    rw [← hchain]
    show _ = p.cacheTagged M.1 .chall3 _
    exact (p.cacheTagged_of_eq hy3).symm
  have hs1 : (p.verifierChall1 (p.cacheHashes hash5 M.1) (p.verifierMu (p.cacheHashes hash5 M.1) pk
      msg) vr.h
      (p.sigFields sig)).size = p.chall1Length := by rw [ech1]; exact y1.2
  have hs2 : (p.verifierChall2 (p.cacheHashes hash5 M.1) (p.verifierChall1 (p.cacheHashes hash5 M.1)
      (p.verifierMu (p.cacheHashes hash5 M.1) pk msg) vr.h (p.sigFields sig)) vr
        (p.sigFields sig)).size = p.chall2Length := by rw [ech2]; exact y2.2
  have parse2 := p.chall2Message_append hs1 hus
    (p.size_verifierDHash (p.verifierChall1 (p.cacheHashes hash5 M.1)
      (p.verifierMu (p.cacheHashes hash5 M.1) pk msg) vr.h (p.sigFields sig)) vr
      (p.sigFields sig).uTilde) hds
  have parse3 := p.chall3Message_append (lambda_mod_eight p hp) hs2
    (verifierA0_lt hp pk (p.verifierChall2 (p.cacheHashes hash5 M.1) (p.verifierChall1
        (p.cacheHashes hash5 M.1)
      (p.verifierMu (p.cacheHashes hash5 M.1) pk msg) vr.h (p.sigFields sig)) vr (p.sigFields sig))
          vr
      (p.sigFields sig)) has (ctr := (p.sigFields sig).ctr)
  simp only [ParamSet.forgedProof, hci, hτ, Option.getD_some]
  simp only [KnowledgeExtractionFamily.fsChainVerifyTrace, KnowledgeExtractionFamily.fsChainTrace,
    bind_assoc, pure_bind]
  refine ⟨?ws, ?_⟩
  rotate_left
  erw [simulateQ_romImpl_run_query_bind_of_some hC1]
  have hq1 := p.cache_point2 hp t (h2 _ y2 hy2) (parse2.1.trans ech1)
  erw [simulateQ_romImpl_run_query_bind_of_some hq1]
  have hq2 := p.cache_point3 hp t (h3 _ y3 hy3) (parse3.1.trans ech2)
  erw [simulateQ_romImpl_run_query_bind_of_some hq2]
  simp only [simulateQ_pure, StateT.run_pure]
  rw [decide_eq_false ?hn]
  · rfl
  intro hrej
  refine hrej ?_
  have e3 : (⟨(p.sigFields sig).chall3, hs⟩ : p.RawChallenge) = y3 := Subtype.ext ech3.symm
  have hR := p.snapshotResponse_eq_of_not_leafAmbiguous hp hash5 t (hsnap _ _ hτ).2.2 htr
    (hsnap _ _ hτ).1 (hsnap _ _ hτ).2.1 (hextra _ _ hτ) (p.size_cacheTagged _ _ _)
    (size_h_of_voleReconstructWith hvr) hcs hms hivs hs hvr rfl hdecs hcov hflag
    fun u hu hla => hamb ⟨u, hu, hla⟩
  rw [e3] at hR hresp
  obtain ⟨q, hq, hhash, hcheck⟩ := hresp
  obtain rfl : p.keyVector vr.qRows vr.qBar = q := Option.some.inj hq
  rw [← p.batch_byteConstraints pk] at hcheck
  simp only [parse2.2, parse3.2]
  rcases y1 with ⟨y1, hy1s⟩
  rcases y2 with ⟨y2, hy2s⟩
  simp only at ech1 ech2
  subst ech1 ech2
  exact ⟨p.keyVector vr.qRows vr.qBar, hR, hhash, hcheck⟩

/-- **An accepted forgery is an accepted chained proof.** At a state of the router with its
invariant, if the verifier accepts `sig` on `msg` with the hashes of the mirror, every query of
the verifier is cached in the mirror, and the mirror has no binding break, then the chained
verifier on the forged proof finds its three queries in the chain's cache and accepts. -/
theorem chainVerify_forgedProof {p : ParamSet} [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) {hash5 : ByteArray → ByteArray} {t : Crt.Tables}
        (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) {pk msg sig : ByteArray}
    {M : p.ByteMirror} {τ : p.Snapshots} {C : (p.byteGames hp t).chainSpec.QueryCache}
    (hinv : p.RouterInvExtra hp hash5 t pk ((M, τ), C))
    (hacc : p.verifyWith t (p.cacheHashes hash5 M.1) pk msg sig = true)
    (hcached : p.VerifierCached hash5 t M.1 pk msg sig)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace M.2))
    (hbad : ¬ (p.bavcCache M.1).HasBadAnswer p.uhashBad) :
    ∃ ws, (simulateQ (p.byteGames hp t).chainSpec.romImpl
      ((p.byteGames hp t).fsChainVerifyTrace pk (p.forgedProof hp hash5 t (M, τ) pk msg sig))).run
          C =
        pure ((true, ws), C) :=
  -- An ambiguous commitment at the forgery's IV makes the cached `H0` answer there bad.
  chainVerify_forgedProof_of_not_leafBad hp htab hcrt hinv hacc hcached hflag
    fun ⟨u, hu, i, hi, _, _, _, _, r, r', hr, hr', hc, hc', hne⟩ =>
      hbad ⟨_, u, hu, i, hi, ⟨r, hr⟩, ⟨r', hr'⟩, hne, hc.trans hc'.symm⟩

end FAEST
