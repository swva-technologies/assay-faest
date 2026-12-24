/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module


public import FAEST.ByteProgram

/-!
# Programming the challenges in the chosen-message game

After the fresh-salt hop (`FAEST.ParamSet.unforgeableAdvantage_le_freshSaltSigner`) each signature
asks `H3` once, of a private random oracle, so its answer is uniform. This file sees that signer as
`FAEST.ParamSet.realSignImpl` on the shared oracles' cache, and swaps it for the programming
signer `FAEST.ParamSet.progSignImpl` with Assay's signer hop
(`Assay.RandomOracle.cmaExperiment_le_of_signer_close`).

## Main statements

* `FAEST.ParamSet.freshSaltSigner_eq_signerOn` — the fresh-salt signer is the real signer on the
  shared oracles' part of the cache.
* `FAEST.ParamSet.cmaExperiment_freshSaltSigner_le_progSigner` — the chosen-message experiment
  with the fresh-salt signer succeeds at most as often as with the programming signer, plus
  `(qS · qH + C(qS, 2) · (2 + 2^24)) · (2^-128 + |chall_1|^-1 + |chall_2|^-1)`.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Assay.RandomOracle

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- A cache of the signer's oracles with its shared part replaced by `b`. -/
def ParamSet.withByte (c : p.cmaSpec.QueryCache) (b : p.byteSpec.QueryCache) :
    p.cmaSpec.QueryCache :=
  QueryCache.addEquiv _ _ (b, c.snd)

@[simp] theorem ParamSet.fst_withByte (c : p.cmaSpec.QueryCache) (b : p.byteSpec.QueryCache) :
    (p.withByte c b).fst = b := rfl

/-- A cache is its non-verifier part with its own verifier part. -/
theorem ParamSet.withByte_fst_eq (c c' : p.cmaSpec.QueryCache) (h : ∀ x, c' (.inr x) = c (.inr x)) :
    p.withByte c c'.fst = c' := by
  refine QueryCache.toFn_injective (funext fun q => ?_)
  rcases q with q | x
  · rfl
  · exact (h x).symm

/-- Caching a verifier query caches it in the verifier part. -/
theorem ParamSet.fst_cacheQuery_inl (c : p.cmaSpec.QueryCache) (q) (u : p.byteSpec.Range q) :
    (c.cacheQuery (.inl q) u).fst = c.fst.cacheQuery q u := by
  have hc : c = QueryCache.addEquiv _ _ (c.fst, c.snd) := ((QueryCache.addEquiv _ _).right_inv c).symm
  rw [hc, ← QueryCache.addEquiv_cacheQuery_inl]
  rfl

/-- Caching an `H3` query leaves the verifier part unchanged. -/
theorem ParamSet.fst_cacheQuery_inr (c : p.cmaSpec.QueryCache) (x) (u : p.cmaSpec.Range (.inr x)) :
    (c.cacheQuery (.inr x) u).fst = c.fst := by
  ext q
  simp only [QueryCache.fst_apply]
  rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]

/-- The shared oracle on the signer's cache is the shared oracle on its shared part. -/
theorem ParamSet.map_run_randomOracle_inl (c : p.cmaSpec.QueryCache) (q) :
    Prod.map id QueryCache.fst <$> (p.cmaSpec.randomOracle (.inl q)).run c =
      (p.byteSpec.randomOracle q).run c.fst := by
  rw [randomOracle.run_eq, randomOracle.run_eq, QueryCache.fst_apply]
  rcases c (.inl q) with _ | u
  · simp [p.fst_cacheQuery_inl]
  · simp

/-! ## One `H3` query per signature -/

/-- A query to `H3` among the signer's oracles. -/
def h3Query : (unifSpec + (ParamSet.cmaSpec p)).Domain → Bool
  | .inr (.inr _) => true
  | _ => false

/-- A verifier query, among the signer's oracles. -/
theorem ParamSet.simulateQ_byteToCma_byteQuery (q) :
    simulateQ p.byteToCma (p.byteQuery q) = p.cmaQuery q := by
  simp [ParamSet.byteQuery, ParamSet.byteToCma]

/-- The verifier's queries, among the signer's oracles, ask no `H3`. -/
theorem ParamSet.isQueryBoundP_simulateQ_byteToCma {α : Type} (oa : OracleComp
    (unifSpec + p.byteSpec) α) :
    IsQueryBoundP (simulateQ p.byteToCma oa) (fun q => h3Query p q = true) 0 := by
  refine isQueryBoundP_simulateQ_zero _ fun q => ?_
  rcases q with n | q <;>
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h Bool.false_ne_true

/-- The response phase with the verifier's queries, among the signer's oracles. -/
theorem ParamSet.simulateQ_respondBy_byteToCma (sk : ByteArray)
    (cm : ByteArray × ByteArray × ByteArray × Bavc) :
    simulateQ p.byteToCma (p.respondBy hash5 t p.byteQuery sk cm) = p.respondBy hash5 t p.cmaQuery
        sk cm := by
  unfold ParamSet.respondBy
  simp [simulateQ_grindBy, p.simulateQ_byteToCma_byteQuery]

/-- The commitment with the verifier's queries, among the signer's oracles. -/
theorem ParamSet.simulateQ_bavcCommitBy_byteToCma (rootKey iv : ByteArray) :
    simulateQ p.byteToCma (p.bavcCommitBy p.byteQuery rootKey iv) =
      p.bavcCommitBy p.cmaQuery rootKey iv := by
  rw [simulateQ_bavcCommitBy]
  simp only [p.simulateQ_byteToCma_byteQuery]

/-- **Signing asks `H3` once.** -/
theorem ParamSet.isQueryBoundP_saltedSign (pk sk msg : ByteArray) :
    IsQueryBoundP (p.saltedSign hash5 t pk sk msg) (fun q => h3Query p q = true) 1 := by
  rw [ParamSet.saltedSign, p.signBy_eq_commitBy_bind]
  simp only [ParamSet.commitBy, bind_assoc, pure_bind]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp [h3Query]), fun mu => ?_⟩
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (by simp [h3Query]), fun h3v => ?_⟩
  simp only [h3Query, ↓reduceIte, Nat.sub_self]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun iv => ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine isQueryBoundP_bind_zero _ _ ?_ fun bavc => ?_
  · rw [← p.simulateQ_bavcCommitBy_byteToCma]
    exact p.isQueryBoundP_simulateQ_byteToCma _
  · rw [← p.simulateQ_respondBy_byteToCma]
    exact p.isQueryBoundP_simulateQ_byteToCma _

/-! ## The fresh-salt signer on the shared cache -/

/-- **A signer on the shared oracles' cache**: signing with `impl` on the cache's shared part,
the rest of the cache kept. -/
noncomputable def ParamSet.signerOn
    (impl : QueryImpl (unifSpec + p.cmaSpec) (StateT p.byteSpec.QueryCache ProbComp))
    (pk sk msg : ByteArray) (c : p.cmaSpec.QueryCache) : ProbComp (ByteArray × p.cmaSpec.QueryCache) :=
  (fun z => (z.1, p.withByte c z.2)) <$> (simulateQ impl (p.saltedSign hash5 t pk sk msg)).run c.fst

/-- **The fresh-salt signer is the real signer on the shared cache**: its one `H3` query, of a
private random oracle that starts empty, is a uniform value. -/
theorem ParamSet.freshSaltSigner_eq_signerOn (pk sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    freshSaltSigner (p.saltedSign hash5 t) pk sk msg c = p.signerOn hash5 t p.realSignImpl pk sk
        msg c := by
  have hproj := IsQueryBound.map_run_simulateQ_eq_of_query_map_eq
    (impl₁ := freshSaltImpl (hs := p.byteSpec) (R := p.RandValue)) (impl₂ := p.realSignImpl)
    (p.isQueryBoundP_saltedSign hash5 t pk sk msg)
    (fun st b => b ≤ 1 ∧ (b = 1 → st.2 = ∅)) (fun st => st.1.fst) ?_ ?_ (c, ∅) ⟨le_rfl, fun _ => rfl⟩
  · have hpres := simulateQ_run_preserves_inv_of_query
      (freshSaltImpl (hs := p.byteSpec) (R := p.RandValue))
      (fun st => ∀ x, st.1 (.inr x) = c (.inr x)) ?_ (p.saltedSign hash5 t pk sk msg) (c, ∅) fun _
          => rfl
    · unfold freshSaltSigner ParamSet.signerOn
      rw [← hproj, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      refine bind_congr_of_forall_mem_support _ fun z hz => ?_
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
      rw [p.withByte_fst_eq c z.2.1 (hpres z hz)]
    · rintro (n | q | x) ⟨c₁, c₂⟩ hs y hy
      · simp [freshSaltImpl] at hy
        obtain ⟨u, rfl⟩ := hy
        exact hs
      · simp only [freshSaltImpl, StateT.run_mk, support_map, Set.mem_image] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        rw [randomOracle.run_eq] at hw
        intro x
        rcases hc : c₁ (.inl q) with _ | u
        · simp only [hc, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
          obtain ⟨u, -, rfl⟩ := hw
          simp only
          rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
          exact hs x
        · simp only [hc, support_pure, Set.mem_singleton_iff] at hw
          subst hw
          exact hs x
      · simp only [freshSaltImpl, StateT.run_mk, support_map, Set.mem_image] at hy
        obtain ⟨w, -, rfl⟩ := hy
        exact hs
  · rintro (n | q | x) b hb ⟨c₁, c₂⟩ ⟨hb1, hb2⟩ z hz
    · simp [freshSaltImpl] at hz
      obtain ⟨u, rfl⟩ := hz
      simpa [h3Query] using And.intro hb1 hb2
    · simp only [freshSaltImpl, StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, -, rfl⟩ := hz
      simpa [h3Query] using And.intro hb1 hb2
    · simp only [h3Query, not_true_eq_false, false_or] at hb
      simp [h3Query]
      omega
  · rintro (n | q | x) b hb ⟨c₁, c₂⟩ ⟨hb1, hb2⟩
    · simp [freshSaltImpl, ParamSet.realSignImpl, Functor.map_map]
    · simp only [freshSaltImpl, ParamSet.realSignImpl, StateT.run_mk, Functor.map_map]
      rw [← p.map_run_randomOracle_inl]
      rfl
    · simp only [h3Query, not_true_eq_false, false_or] at hb
      have hc₂ : c₂ = ∅ := hb2 (by omega)
      subst hc₂
      simp only [freshSaltImpl, ParamSet.realSignImpl, StateT.run_mk, Functor.map_map,
        randomOracle.run_eq, QueryCache.empty_apply]
      simp

/-! ## The programming hop -/

/-- The cost of programming the challenges, per challenge entry already in the cache: an
`iv_pre` hit, a `chall_1` hit and a `chall_2` hit. -/
noncomputable def ParamSet.programCost : ENNReal :=
  (2 ^ (8 * ivBytes) : ENNReal)⁻¹ +
    (Fintype.card (p.byteSpec.Range (.inr (.chall1, ByteArray.empty))) : ENNReal)⁻¹ +
    (Fintype.card (p.byteSpec.Range (.inr (.chall2, ByteArray.empty))) : ENNReal)⁻¹

open MeasureTheory in
/-- **Programming the challenges in the chosen-message game.** For an adversary making at most
`qS` signing and `qH` hash queries, the experiment with the fresh-salt signer and the one with the
programming signer differ by at most `(qS · qH + C(qS, 2) · (2 + 2^24)) · programCost`, either
way. -/
theorem ParamSet.cmaExperiment_freshSaltSigner_le_progSigner
    (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH) :
    𝒟[cmaExperiment gen (p.verifyCma hash5 t) (freshSaltSigner (p.saltedSign hash5 t)) main] {true}
        ≤
        𝒟[cmaExperiment gen (p.verifyCma hash5 t) (p.signerOn hash5 t p.progSignImpl) main] {true} +
          (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost ∧
      𝒟[cmaExperiment gen (p.verifyCma hash5 t) (p.signerOn hash5 t p.progSignImpl) main] {true} ≤
        𝒟[cmaExperiment gen (p.verifyCma hash5 t) (freshSaltSigner (p.saltedSign hash5 t)) main]
            {true} +
          (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost := by
  have hfresh : freshSaltSigner (p.saltedSign hash5 t) = p.signerOn hash5 t p.realSignImpl := by
    funext pk sk msg c
    exact p.freshSaltSigner_eq_signerOn hash5 t pk sk msg c
  rw [hfresh]
  have h := cmaExperiment_le_of_signer_close gen (p.verifyCma hash5 t)
    (p.signerOn hash5 t p.progSignImpl) (p.signerOn hash5 t p.realSignImpl) (ζ := 0) (β :=
        p.programCost)
    (g := ((2 + grindFuel : ℕ) : ENNReal)) (fun c => challCount p c.fst) ?_ ?_ ?_ ?_ main hS hH
  · simpa using h
  · simp [challCount]
  · rintro c (q | x) u
    · rw [p.fst_cacheQuery_inl]
      exact challCount_cacheQuery_le p _ q u
    · rw [p.fst_cacheQuery_inr]
      exact le_self_add
  · intro pk sk _ msg c
    let : MeasurableSpace (ByteArray × p.cmaSpec.QueryCache) := ⊤
    let : MeasurableSpace (ByteArray × p.byteSpec.QueryCache) := ⊤
    rw [zero_add]
    refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
    rw [measureETVDist_comm]
    exact p.measureETVDist_signBy_le hash5 t sk msg c.fst
  · intro pk sk _ msg c z hz
    simp only [ParamSet.signerOn, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact p.challCount_le_of_mem_support_signBy hash5 t sk msg c.fst w hw

end FAEST
