/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteOverlay
public import FAEST.ByteSalt
public import FAEST.ByteProgramGame
public import FAEST.ByteNma

/-!
# EUF-CMA of FAEST's byte-level signatures, under a named simulator assumption

The chosen-message advantage against the byte-level scheme is bounded in four hops: fresh
randomness hides `H3` (`unforgeableAdvantage_le_freshSaltSigner`), the signer's challenges are
programmed (`cmaExperiment_freshSaltSigner_le_progSigner`), the programming signer is replaced by
the simulator `simSign`, which never sees the secret key, and the simulator's game is reduced to
byte-level EUF-NMA (`signerGame_simSign_le`).

The third hop is **assumed**, as `SimulatesSigner`: for the given forger, the game with the
programming signer is won at most `ε` more often than the game with the simulator. In the
specification's proof (Theorem 10.42) this step is the hiding of the VOLE commitment and the
uniformity of the masked responses; it is not proved here.

## Main definitions

* `FAEST.ParamSet.SimulatesSigner` — the simulator assumption, for one forger.

## Main statements

* `FAEST.ParamSet.unforgeableAdvantage_le_byteNma` — the advantage is at most the byte-level
  EUF-NMA success of the overlay forger, plus the collision, simulation, programming and salt
  terms.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp RoundByRound Assay Assay.MultiRound Assay.RandomOracle
open scoped ENNReal

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- The verifier's queries, among the signer's oracles, are Assay's left lift. -/
theorem ParamSet.byteToCma_eq_liftLeft : p.byteToCma = liftLeft p.randSpec := by
  ext q
  rcases q with n | q <;> rfl

/-- The forgery judge on `verifyCma` is the forgery judge on `verifyQ`, lifted. -/
theorem ParamSet.forgeryJudge_verifyCma (pk : ByteArray) (a : ByteArray × ByteArray)
    (log : QueryLog (ByteArray →ₒ ByteArray)) :
    forgeryJudge (p.verifyCma hash5 t) pk a log = simulateQ (liftLeft p.randSpec)
      (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk a log) := by
  simp [forgeryJudge, ParamSet.verifyCma, p.byteToCma_eq_liftLeft]

/-- **The signing simulator assumption**, for the forger `main`: the chosen-message experiment
with the programming signer is won at most `ε` more often than the game with the simulator
`simSign`. This is an assumption, not a proved property. -/
def ParamSet.SimulatesSigner (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (ε : ℝ≥0∞) : Prop :=
  𝒟[cmaExperiment gen (p.verifyCma hash5 t) (p.signerOn hash5 t p.progSignImpl) main] {true} ≤
    Pr{let b ← signerGame gen (fun pk _ => progSigner (p.simSign hash5 t pk)) main
        (forgeryJudge (p.verifyCma hash5 t))}[b = true] + ε

/-- **EUF-CMA of FAEST's byte-level signatures, under the signing simulator assumption.** For a
forger making at most `N` signing queries, `qH` hash queries and `qH3` queries to `H3`, whose
game with the programming signer the simulator `simSign` matches up to `ε`
(`SimulatesSigner`), the chosen-message advantage is at most

* the byte-level EUF-NMA success of the overlay forger (the forger with the simulator run
  against its own overlay of programmed points),
* `(qH + 3N + 3)² · collisionCost`: a collision among the `μ`, `chall_1` and `chall_2` answers,
* `ε`: the simulator assumption,
* `(N qH + C(N, 2)(2 + 2^24)) · programCost`: programming the challenges,
* `qH3 · 2N / 256^(λ/8) + C(N, 2) / 256^(λ/8)`: fresh randomness in place of `H3`. -/
theorem ParamSet.unforgeableAdvantage_le_byteNma (gen : ProbComp (ByteArray × ByteArray))
    (adv : SignatureAlg.UnforgeableAdversary (p.byteSigAlg hash5 t gen)) {N qH qH3 : ℕ} {ε : ℝ≥0∞}
    (hN : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSignQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) N)
    (hH3 : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSaltedCmaQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) qH3)
    (hH : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH)
    (hsim : p.SimulatesSigner hash5 t gen adv.main ε) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaSpec) adv ≤
      Pr{let b ← byteNmaExperiment p hash5 t gen
          (fun pk => (·.1) <$> overlayForger (p.simSign hash5 t pk) (adv.main pk))}[b = true] +
        ((qH + N * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost + ε +
        (N * qH + N.choose 2 * (2 + grindFuel : ℕ)) * p.programCost +
        (qH3 * (2 * N / 256 ^ (p.lambda / 8)) + N.choose 2 / 256 ^ (p.lambda / 8)) := by
  -- Chain the four hops: salt, programming, the simulator assumption, the overlay reduction.
  have hS : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) N := fun pk =>
    (hN pk).of_imp fun q h => by
      rcases q with q | q
      · simp [cmaSignQuery] at h
      · rfl
  have hjudge : forgeryJudge (p.verifyCma hash5 t) = fun pk a log => simulateQ (liftLeft p.randSpec)
      (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk a log) := by
    funext pk a log
    exact p.forgeryJudge_verifyCma hash5 t pk a log
  have hred := signerGame_simSign_le p hash5 t gen adv.main hH hS
  rw [← hjudge] at hred
  have hprog := (p.cmaExperiment_freshSaltSigner_le_progSigner hash5 t gen adv.main hS hH).1
  have hsalt := p.unforgeableAdvantage_le_freshSaltSigner hash5 t gen adv hN hH3
  have h1 := hsalt.trans (add_le_add (add_le_add hprog le_rfl) le_rfl)
  have h2 := h1.trans (add_le_add (add_le_add (add_le_add hsim le_rfl) le_rfl) le_rfl)
  have h3 := h2.trans
    (add_le_add (add_le_add (add_le_add (add_le_add hred le_rfl) le_rfl) le_rfl) le_rfl)
  refine h3.trans (le_of_eq ?_)
  ring

/-- The byte-level EUF-NMA experiment depends on the generator's public keys only. -/
theorem byteNmaExperiment_eq_of_map_fst {W W' : Type} {gen : ProbComp (ByteArray × W)}
    {gen' : ProbComp (ByteArray × W')} (hpk : Prod.fst <$> gen' = Prod.fst <$> gen)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) :
    byteNmaExperiment p hash5 t gen' forger = byteNmaExperiment p hash5 t gen forger := by
  have h : ∀ {V : Type} (g : ProbComp (ByteArray × V)), byteNmaExperiment p hash5 t g forger =
      (Prod.fst <$> g) >>= fun pk => (simulateQ p.byteSpec.romImpl (do
        let out ← forger pk
        p.verifyQ hash5 t pk out.1 out.2)).run' ∅ := fun g => by
    rw [bind_map_left]
    rfl
  rw [h, h, hpk]

/-- For a simulator asking at most `n` queries of the verifier's oracles per signature, the
overlay forger asks at most `qH + N n` of them. -/
theorem isQueryBoundP_overlayForger_sim_isRight (sim : ByteArray → OracleComp p.simSpec ByteArray)
    {n : ℕ}
    (hsim : ∀ msg, IsQueryBoundP (sim msg) (fun t => simGraphQuery (fun _ => true) t = true) n)
    (main : OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray)) (ByteArray × ByteArray))
    {N qH : ℕ}
    (hH : IsQueryBoundP main (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH)
    (hS : IsQueryBoundP main (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) N) :
    IsQueryBoundP ((·.1) <$> overlayForger sim main) (fun t => t.isRight = true) (qH + N * n) := by
  have h := isQueryBoundP_overlayForger (fun _ => true) sim main hH hS hsim
  rw [map_eq_bind_pure_comp]
  refine (isQueryBoundP_bind (h.of_imp fun q hq => ?_) fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (by simp)
  rcases q with q | q
  · simp at hq
  · rfl

/-- The overlay forger asks at most `qH + N (2τ + 8)` queries of the verifier's oracles. -/
theorem isQueryBoundP_overlayForger_isRight
    (main : OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray)) (ByteArray × ByteArray))
    (pk : ByteArray) {N qH : ℕ}
    (hH : IsQueryBoundP main (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH)
    (hS : IsQueryBoundP main (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) N) :
    IsQueryBoundP ((·.1) <$> overlayForger (p.simSign hash5 t pk) main) (fun t => t.isRight = true)
      (qH + N * (2 * p.tau + 8)) :=
  isQueryBoundP_overlayForger_sim_isRight p _ (isQueryBoundP_all_simSign p hash5 t pk) main hH hS

variable [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)

/-- **EUF-CMA of FAEST's byte-level signatures, reduced to recovering a key of the one-way
function, under the signing simulator assumption** (non-EM parameter sets).
`unforgeableAdvantage_le_byteNma` followed by `prEvent_byteNmaExperiment_le_owf` on the overlay
forger, which asks at most `q = qH + N (2τ + 8)` hash queries, for a relation generator `hr`
drawing the scheme's public keys. -/
theorem ParamSet.unforgeableAdvantage_le_owf (hem : p.em = false) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) (gen : ProbComp (ByteArray × ByteArray))
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.owfRelation)
    (hpk : Prod.fst <$> hr.gen = Prod.fst <$> gen)
    (adv : SignatureAlg.UnforgeableAdversary (p.byteSigAlg hash5 t gen)) {N qH qH3 : ℕ} {ε : ℝ≥0∞}
    (hN : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSignQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) N)
    (hH3 : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSaltedCmaQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) qH3)
    (hH : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH)
    (hsim : p.SimulatesSigner hash5 t gen adv.main ε) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaSpec) adv ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) p.owfRelation (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t
              (fun pk => (·.1) <$> overlayForger (p.simSign hash5 t pk) (adv.main pk)) pk))}[
              b = true] +
        ((4 * (qH + N * (2 * p.tau + 8) + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
          (⨆ round, responseError p.RawChallenge p.Challenge p.ChallengeRest
            (p.voleHashExceptions (p.ell + 6)) (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (qH + N * (2 * p.tau + 8) + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (qH + N * (2 * p.tau + 8) + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            ((4 * (qH + N * (2 * p.tau + 8) + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
              (2 * (2 ^ p.lambda)⁻¹)) +
        ((p.tau + 1) * ((4 * (qH + N * (2 * p.tau + 8) + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 *
            (2 ^ (2 * p.lambda))⁻¹ +
          ((4 * (qH + N * (2 * p.tau + 8) + (p.tau + 7)) : ℕ) : ℝ≥0∞) *
            (p.tau * (2 ^ p.lambda)⁻¹)) +
        ((qH + N * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost + ε +
        (N * qH + N.choose 2 * (2 + grindFuel : ℕ)) * p.programCost +
        (qH3 * (2 * N / 256 ^ (p.lambda / 8)) + N.choose 2 / 256 ^ (p.lambda / 8)) := by
  -- The chosen-message bound, then the no-message bound on the overlay forger.
  have hS : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) N := fun pk =>
    (hN pk).of_imp fun q h => by
      rcases q with q | q
      · simp [cmaSignQuery] at h
      · rfl
  have hcma := p.unforgeableAdvantage_le_byteNma hash5 t gen adv hN hH3 hH hsim
  have hnma := prEvent_byteNmaExperiment_le_owf hp hash5 t hem htab hcrt hr
    (fun pk => (·.1) <$> overlayForger (p.simSign hash5 t pk) (adv.main pk))
    (fun pk => isQueryBoundP_overlayForger_isRight p hash5 t (adv.main pk) pk (hH pk) (hS pk))
  rw [byteNmaExperiment_eq_of_map_fst p hash5 t hpk] at hnma
  refine hcma.trans ?_
  gcongr

end FAEST
