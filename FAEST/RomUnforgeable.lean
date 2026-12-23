/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.KeyFreeSim
public import FAEST.ByteUnforgeable
public import FAEST.KeyRecovery
public import FAEST.IvCollision
public import FAEST.DummyWorld

/-!
# EUF-CMA of FAEST with `H5` as a random oracle

The chosen-message experiment of the byte-level scheme over a uniform table for `H5`
(`ParamSet.h5CmaExperiment`; for each table it is VCVio's EUF-CMA advantage,
`ParamSet.unforgeableAdvantage_table`) is bounded by the success of two named key-recovery
solvers of the one-way function, the PRG's challenge advantages of a named reduction against the
GGM trees, and statistical terms. No assumption on a signing simulator is made: the chain runs
through the key-free signer.

1. Per table, the salt hop and programming the challenges reach the signer with grinding drawn
   first (`ParamSet.prEvent_cmaExperiment_le_grindFirstSigner`).
2. Over the table, its GGM trees give way to the hybrid view, depth by depth, at the PRG's
   advantages against `ParamSet.h5SignerReduction` (`ParamSet.prEvent_grindFirstSigner_table_le`).
3. `ParamSet.prEvent_treeSigner_table_le_keyFree`: the key-free signer in the domain world, plus
   a repeated derivation and the gate swap.
4. The domain world's judge is the table game with the key-free signer, which per table reduces
   to recovering a key (`ParamSet.cmaExperiment_keyFreeSigner_le_owf`, solver
   `ParamSet.kfSolver`, averaged as `ParamSet.h5KfSolver`); an overlap of a derivation with the
   cache is the overlap solver's.

## Main definitions

* `FAEST.ParamSet.byteNmaError` — the error terms of byte-level EUF-NMA for `q` hash queries.
* `FAEST.ParamSet.kfSolver`, `FAEST.ParamSet.h5KfSolver` — key recovery from the key-free
  signer's game, for a fixed `H5` and over a uniform table.
* `FAEST.ParamSet.h5SignerReduction` — the reduction against the GGM trees' challenge oracle.
* `FAEST.ParamSet.h5CmaExperiment` — the chosen-message experiment with `H5` as a random oracle.

## Main statements

* `FAEST.ParamSet.cmaExperiment_keyFreeSigner_le_owf` — the key-free signer's experiment,
  reduced to key recovery.
* `FAEST.ParamSet.prEvent_h5CmaExperiment_le` — **EUF-CMA with `H5` as a random oracle**.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle Assay.MultiRound RoundByRound OracleComp OracleSpec
  SecretEncoding
open scoped ENNReal

namespace FAEST
open Crt VCVio.Algorithms.Rijndael Assay.BinaryField


section fixed
variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- The error terms of byte-level EUF-NMA (`prEvent_byteNmaExperiment_le_owf`) for a forger
asking at most `q` hash queries: the round errors, the commitment's and the chain's collisions,
and extractable binding. -/
noncomputable def ParamSet.byteNmaError (q : ℕ) : ℝ≥0∞ :=
  ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
      p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
        (p.zkBatchExceptions p.byteCount) 7 round) +
    (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
      ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
        (2 * (2 ^ p.lambda)⁻¹)) +
    ((p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
      ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹))



/-- **From the scheme's signer to the tree's signer with grinding first**, for a fixed `H5`: the
chosen-message experiment with FAEST's signer is won at most as often as the signer-swap game with
the programming signer (grinding drawn first), plus a salt collision and the cost of programming
the challenges, against a forger making at most `qS` signing and `qH` hash queries. -/
theorem ParamSet.prEvent_cmaExperiment_le_grindFirstSigner (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH) :
    Pr{let b ← (cmaExperiment gen (p.verifyCma hash5 t)
        (realSigner (p.byteSigAlg hash5 t gen).sign) main)}[b = true] ≤
      Pr{let b ← (signerGame gen (p.grindFirstSigner hash5 t) main
        (forgeryJudge (p.verifyCma hash5 t)))}[b = true] +
        ((qH * (2 * qS / 256 ^ (p.lambda / 8)) + qS.choose 2 / 256 ^ (p.lambda / 8)) +
          (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost) := by
  -- The salt hop, programming the challenges, then grinding drawn first in distribution.
  have hN : ∀ pk, IsQueryBoundP (main pk)
      (fun q => isSignQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) qS := fun pk =>
    (hS pk).of_imp fun q h => by rcases q with q | q <;> simp_all [isSignQuery, cmaSignQuery]
  have hH3 : ∀ pk, IsQueryBoundP (main pk)
      (fun q => isSaltedCmaQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) qH :=
    fun pk => (hH pk).of_imp fun q h => by
      rcases q with (q | q | q) | q <;> simp_all [isSaltedCmaQuery, cmaHashQuery]
  have hsalt := p.unforgeableAdvantage_le_freshSaltSigner hash5 t gen ⟨main⟩ hN hH3
  rw [unforgeableAdvantage_eq_cmaExperiment (p.byteSigAlg hash5 t gen) gen rfl ⟨main⟩] at hsalt
  have hprog := (p.cmaExperiment_freshSaltSigner_le_progSigner hash5 t gen main hS hH).1
  have hgrind : 𝒟[cmaExperiment gen (p.verifyCma hash5 t) (p.signerOn hash5 t p.progSignImpl)
      main] {true} = Pr{let b ← (signerGame gen (p.grindFirstSigner hash5 t) main
        (forgeryJudge (p.verifyCma hash5 t)))}[b = true] := by
    rw [cmaExperiment_eq_signerGame, ← prEvent_eq_evalDist_singleton]
    exact (signerGame_evalDistEq gen
      (fun pk sk msg c => p.signerOn_progSignImpl_evalDistEq hash5 t pk sk msg c) _ _).prEvent_eq
        (· = true)
  rw [prEvent_eq_evalDist_singleton]
  rw [← hgrind]
  refine hsalt.trans ?_
  calc _ ≤ 𝒟[cmaExperiment gen (p.verifyCma hash5 t) (p.signerOn hash5 t p.progSignImpl) main]
          {true} + (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost +
          ((qH : ℝ≥0∞) * (2 * qS / 256 ^ (p.lambda / 8))) + qS.choose 2 / 256 ^ (p.lambda / 8) :=
        add_le_add (add_le_add hprog le_rfl) le_rfl
    _ = _ := by ring


section solver
variable [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)

/-- The key-recovery solver from a chosen-message forger `main` against the key-free signer:
the no-message key recovery of `nmaKeyRecovery` on the chained forger of the overlay forger of
the key-free simulator `kfSim`. -/
noncomputable def ParamSet.kfSolver (D : ℕ) (key0 : ByteArray)
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) : ByteArray → ProbComp (p.byteGames hp t).Witness :=
  nmaKeyRecovery (p.byteGames hp t) p.owfRelation (fun pk (_ : ByteArray) => pk)
    fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t
      (fun pk => (·.1) <$> overlayForger (p.kfSim hash5 t D key0 pk) (main pk)) pk)

/-- **The key-free signer's chosen-message experiment, reduced to recovering a key of the
one-way function** (non-EM parameter sets): `cmaExperiment_keyFreeSigner_le_byteNma`, then
`prEvent_byteNmaExperiment_le_owf` on the overlay forger of `kfSim`, which asks at most
`qH + qS (τ + 6)` hash queries, for a relation generator `hr` drawing `gen`'s public keys. -/
theorem ParamSet.cmaExperiment_keyFreeSigner_le_owf (hem : p.em = false)
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true) (D : ℕ) (key0 : ByteArray)
    (gen : ProbComp (ByteArray × ByteArray)) (hgen : ∀ keys ∈ support gen, keys.1.size = p.pkBytes)
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.owfRelation)
    (hpk : Prod.fst <$> hr.gen = Prod.fst <$> gen)
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH) :
    𝒟[cmaExperiment gen (p.verifyCma hash5 t)
        (fun pk _ m c => p.keyFreeSigner hash5 t D key0 pk m c) main] {true} ≤
      Pr{let b ← hardRelationExperiment hr (p.kfSolver hash5 t hp D key0 main)}[b = true] +
        p.byteNmaError (qH + qS * (p.tau + 6)) +
        ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost +
        (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost := by
  -- The chosen-message bound, then the no-message bound on the overlay forger.
  have hcma := p.cmaExperiment_keyFreeSigner_le_byteNma hash5 t D key0 gen hgen main hS hH
  have hnma := prEvent_byteNmaExperiment_le_owf hp hash5 t hem htab hcrt hr
    (fun pk => (·.1) <$> overlayForger (p.kfSim hash5 t D key0 pk) (main pk))
    (fun pk => isQueryBoundP_overlayForger_sim_isRight p _
      (isQueryBoundP_all_kfSim p hash5 t D key0 pk) (main pk) (hH pk) (hS pk))
  rw [byteNmaExperiment_eq_of_map_fst p hash5 t hpk] at hnma
  refine hcma.trans ?_
  unfold ParamSet.byteNmaError ParamSet.kfSolver
  gcongr
  simpa only [add_assoc] using hnma

end solver

end fixed

section table
variable (p : ParamSet) (t : Crt.Tables)

/-- The signer-swap game's reduction against the GGM trees' challenge oracle, over a uniform
table `g` for `H5`: draw `g`, then `signerReduction` with the tree-sampling signer against `g`,
the forger's `H5` queries answered by `g` and the judge the verifier with `hash5Of g`. -/
noncomputable def ParamSet.h5SignerReduction (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) :
    OracleComp (ChalSpec (ByteArray × Array ℕ × ByteArray) (TreeView p.TreeKey ByteArray))
      Bool := do
  let g ← (liftM ($ᵗ (p.H5In → H5Out)) : OracleComp (ChalSpec _ _) (p.H5In → H5Out))
  signerReduction gen (fun _ sk msg c => p.treeSignerStart sk msg c)
    (fun _ sk _ s V => p.treeSignerFinish (p.hash5Of g) t sk s V)
    (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
    (forgeryJudge (p.verifyCma (p.hash5Of g) t))

/-- **The GGM trees are pseudorandom, for the signer, over a uniform `H5`**: the signer-swap game
with the programming signer (grinding drawn first) over a uniform table for `H5` is won at most
the sum, over the depths `d < D`, of the PRG's multi-key challenge advantages of the relayed
`h5SignerReduction` more often than the game with the tree-sampling signer on the hybrid view at
depth `D`. -/
theorem ParamSet.prEvent_grindFirstSigner_table_le (hp : p ∈ allParamSets) (hem : p.em = false)
    (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (D : ℕ) :
    Pr{let b ← (do
        let g ← $ᵗ (p.H5In → H5Out)
        signerGame gen (p.grindFirstSigner (p.hash5Of g) t)
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] ≤
      Pr{let b ← (do
        let g ← $ᵗ (p.H5In → H5Out)
        signerGame gen
          (samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
            (fun _ sk _ s V => p.treeSignerFinish (p.hash5Of g) t sk s V) (p.treeViewHybrid D))
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] +
        ∑ d ∈ Finset.range D, chalAdvantage (keyedReal p.prgAt) (keyedIdeal idealBytes)
          (simulateQ (chalRelay (KeyedTree.treeRelay
            (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) idealBytes d))
            (p.h5SignerReduction t gen main)) := by
  -- Strategy: per table, the programming signer samples the real view and its game is the
  -- challenge game of `signerReduction`; drawing the table inside the reduction gives one
  -- challenge game, whose real views give way to the hybrid at depth `D`, depth by depth.
  have hchal : ∀ (V : ByteArray × Array ℕ × ByteArray → ProbComp (TreeView p.TreeKey ByteArray)),
      chalGame V (p.h5SignerReduction t gen main) = ($ᵗ (p.H5In → H5Out) >>= fun g =>
        signerGame gen
          (samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
            (fun _ sk _ s W => p.treeSignerFinish (p.hash5Of g) t sk s W) V)
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t))) := by
    intro V
    unfold ParamSet.h5SignerReduction
    simp only [chalGame, simulateQ_bind, chalImpl, QueryImpl.simulateQ_add_liftM_left,
      simulateQ_id']
    refine bind_congr fun g => ?_
    exact chalGame_signerReduction _ _ _ V _ _
  have h1 : Pr{let b ← (do
        let g ← $ᵗ (p.H5In → H5Out)
        signerGame gen (p.grindFirstSigner (p.hash5Of g) t)
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] =
      Pr{let b ← chalGame p.treeView (p.h5SignerReduction t gen main)}[b = true] := by
    rw [hchal]
    refine (EvalDistEq.bind_congr_of_support _ fun g _ => ?_).prEvent_eq (· = true)
    exact signerGame_evalDistEq gen
      (fun pk sk msg c => p.grindFirstSigner_evalDistEq (p.hash5Of g) t hp hem pk sk msg c) _ _
  rw [h1, ← hchal]
  exact KeyedTree.prEvent_chalGame_hybridView_le
    (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) p.prgAt
    (fun _ => rfl) idealBytes (fun z α _ hα => p.ggmTree_split hp hem z.1 z.2.1 α hα) _ D


/-- **The chosen-message experiment of FAEST with `H5` as a random oracle**: draw a uniform table
`g` for `H5`, then the chosen-message experiment of the byte-level scheme with the hash
`hash5Of g`, the forger's `H5` queries answered by `g`. -/
noncomputable def ParamSet.h5CmaExperiment (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) : ProbComp Bool := do
  let g ← $ᵗ (p.H5In → H5Out)
  cmaExperiment gen (p.verifyCma (p.hash5Of g) t)
    (realSigner (p.byteSigAlg (p.hash5Of g) t gen).sign)
    (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))

/-- For each table `g`, the experiment after drawing `g` is VCVio's EUF-CMA advantage of the
forger, its `H5` queries answered by `g`, against the byte-level scheme with `hash5Of g`. -/
theorem ParamSet.unforgeableAdvantage_table (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (g : p.H5In → H5Out) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaSpec)
        (⟨fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk)⟩ :
          SignatureAlg.UnforgeableAdversary (p.byteSigAlg (p.hash5Of g) t gen)) =
      Pr{let b ← (cmaExperiment gen (p.verifyCma (p.hash5Of g) t)
        (realSigner (p.byteSigAlg (p.hash5Of g) t gen).sign)
        (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk)))}[
          b = true] := by
  rw [unforgeableAdvantage_eq_cmaExperiment _ gen rfl, prEvent_eq_evalDist_singleton]
  rfl

section solver
variable [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)

/-- The key-recovery solver of the key-free signer over a uniform `H5`: draw a table `g`, then
`kfSolver` with `hash5Of g` on the forger whose `H5` queries `g` answers. -/
noncomputable def ParamSet.h5KfSolver (D : ℕ) (key0 : ByteArray)
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (pk : ByteArray) : ProbComp (p.byteGames hp t).Witness := do
  let g ← $ᵗ (p.H5In → H5Out)
  p.kfSolver (p.hash5Of g) t hp D key0
    (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk)) pk

end solver

/-- **EUF-CMA of FAEST with `H5` as a random oracle, reduced to recovering a key of the one-way
function** (non-EM parameter sets). For keys from `gen` (of the scheme's shape, `key0` a dummy
key) and a forger making at most `qS` signing and `qH` hash queries, the experiment is won at most
as often as two named solvers recover a key (`h5KfSolver`, from the key-free signer's game, and
`overlapSolver`, from a derivation hitting the cache), plus the PRG's advantages against the GGM
trees at depths below `D`, the no-message error terms, collisions, programming the challenges
(twice), a salt collision, a repeated derivation and the gate swap. -/
theorem ParamSet.prEvent_h5CmaExperiment_le (hp : p ∈ allParamSets) (hem : p.em = false)
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (gen : ProbComp (ByteArray × ByteArray)) (key0 : ByteArray)
    (hkey0 : key0.size = p.lambda / 8)
    (hgen : ∀ keys ∈ support gen, keys.2.size = p.owfInputBytes + p.lambda / 8 ∧
      keyAccepted (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true ∧
      (p.extendWitness (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
        (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      (p.extendWitness key0 (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      keys.1 = keys.2.extract 0 p.owfInputBytes ++ owf p (keys.2.extract p.owfInputBytes
        (p.owfInputBytes + p.lambda / 8)) (keys.2.extract 0 p.owfInputBytes))
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.owfRelation)
    (hpk : Prod.fst <$> hr.gen = Prod.fst <$> gen)
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldSignQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldHashQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qH)
    {D : ℕ} (hD : 4 * p.leaves ≤ 2 ^ D) :
    Pr{let b ← p.h5CmaExperiment t gen main}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr (p.h5KfSolver t hp D key0 main)}[b = true] +
        Pr{let b ← hardRelationExperiment hr (p.overlapSolver t D key0 main)}[b = true] +
        ∑ d ∈ Finset.range D, chalAdvantage (keyedReal p.prgAt) (keyedIdeal idealBytes)
          (simulateQ (chalRelay (KeyedTree.treeRelay
            (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) idealBytes d))
            (p.h5SignerReduction t gen main)) +
        p.byteNmaError (qH + qS * (p.tau + 6)) +
        ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost +
        2 * ((qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost) +
        (qH * (2 * qS / 256 ^ (p.lambda / 8)) + qS.choose 2 / 256 ^ (p.lambda / 8)) +
        (qS * qH + qS.choose 2 * 2) * (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹ +
        qS * (2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹) := by
  -- Strategy: per table, the salt hop and programming
  -- (`prEvent_cmaExperiment_le_grindFirstSigner`); the trees' hybrid over the table
  -- (`prEvent_grindFirstSigner_table_le`); the swap to the key-free signer in the domain world
  -- (`prEvent_treeSigner_table_le_keyFree`); its judge is the table game with the key-free
  -- signer, reduced per table (`cmaExperiment_keyFreeSigner_le_owf`), its overlap is the overlap
  -- solver's, and the repeat flag is bounded by `IvCollision`.
  have hSg : ∀ (g : p.H5In → H5Out) pk, IsQueryBoundP
      (simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) qS := fun g pk =>
    isQueryBoundP_simulateQ_tableAnswerCma g _ ((hS pk).of_imp fun q h => by
      rcases q with (q | q | q) | q <;> simp_all [worldQuery, IsWorldSignQuery, cmaSignQuery])
  have hHg : ∀ (g : p.H5In → H5Out) pk, IsQueryBoundP
      (simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH := fun g pk =>
    isQueryBoundP_simulateQ_tableAnswerCma g _ ((hH pk).of_imp fun q h => by
      rcases q with (q | q | q) | q <;> simp_all [worldQuery, IsWorldHashQuery, cmaHashQuery])
  have hpkSize : ∀ keys ∈ support gen, keys.1.size = p.pkBytes := by
    intro keys hk
    obtain ⟨hsize, -, -, -, hpk1⟩ := hgen keys hk
    rw [hpk1, ByteArray.size_append, size_owf p hp _ _ (by simp [hsize])]
    simp [hsize, ParamSet.pkBytes]
  have h1 : Pr{let b ← p.h5CmaExperiment t gen main}[b = true] ≤
      Pr{let b ← (do
        let g ← $ᵗ (p.H5In → H5Out)
        signerGame gen (p.grindFirstSigner (p.hash5Of g) t)
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] +
        ((qH * (2 * qS / 256 ^ (p.lambda / 8)) + qS.choose 2 / 256 ^ (p.lambda / 8)) +
          (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost) := by
    unfold ParamSet.h5CmaExperiment
    exact prEvent_bind_le_add_const _ _ _ _ _ fun g =>
      p.prEvent_cmaExperiment_le_grindFirstSigner (p.hash5Of g) t gen _ (hSg g) (hHg g)
  have h2 := p.prEvent_grindFirstSigner_table_le t hp hem gen main D
  have h3 := p.prEvent_treeSigner_table_le_keyFree t hp hem htab hcrt hbasis hshape gen key0 hkey0
    hgen main hS hD
  have h4 := prEvent_bind_bind_or_le gen (fun keys => p.keyFreeGame t D key0 main keys.1)
    (fun _ z => z.1 = true)
    (fun keys z => ∃ x ∈ z.2.2, (z.2.1 (p.keyEncoding.enc (p.skKey keys.2) x)).isSome)
  have h5 := p.prEvent_keyFreeGame_judge_eq_table t D key0 gen main
  have h6 : Pr{let b ← (do
        let g ← $ᵗ (p.H5In → H5Out)
        signerGame gen (fun pk _ m c => p.keyFreeSigner (p.hash5Of g) t D key0 pk m c)
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr (p.h5KfSolver t hp D key0 main)}[b = true] +
        (p.byteNmaError (qH + qS * (p.tau + 6)) +
          ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost +
          (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost) := by
    have hsolve : Pr{let b ← hardRelationExperiment hr (p.h5KfSolver t hp D key0 main)}[b = true] =
        Pr{let b ← (do
          let g ← $ᵗ (p.H5In → H5Out)
          hardRelationExperiment hr (p.kfSolver (p.hash5Of g) t hp D key0
            (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))))}[
              b = true] := by
      unfold hardRelationExperiment ParamSet.h5KfSolver
      refine (EvalDistEq.prEvent_eq ?_ (· = true))
      simp only [bind_assoc]
      exact EvalDistEq.bind_bind_swap _ _ _
    rw [hsolve]
    refine prEvent_bind_le_add_const _ _ _ _ _ fun g => ?_
    rw [← cmaExperiment_eq_signerGame]
    have h := p.cmaExperiment_keyFreeSigner_le_owf (p.hash5Of g) t hp hem htab hcrt D key0 gen
      hpkSize hr hpk _ (hSg g) (hHg g)
    rw [← prEvent_eq_evalDist_singleton] at h
    refine h.trans (le_of_eq ?_)
    ring
  have h7 : Pr{let keys ← gen; let z ← p.keyFreeGame t D key0 main keys.1}[
        ∃ x ∈ z.2.2, (z.2.1 (p.keyEncoding.enc (p.skKey keys.2) x)).isSome] ≤
      Pr{let b ← hardRelationExperiment hr (p.overlapSolver t D key0 main)}[b = true] :=
    p.prEvent_overlap_le_overlapSolver t D key0 gen hr hpk (fun keys hk => by
    obtain ⟨hsize, -, -, -, hpk1⟩ := hgen keys hk
    refine ⟨hsize, ?_⟩
    rw [hpk1]
    exact p.owfRelation_keyWitness hp (by simp [hsize])) main
  have h8 := p.prEvent_treeWorldSigner_repeat_le t hp D gen main hS hH
  refine h1.trans ?_
  refine (add_le_add h2 le_rfl).trans ?_
  refine (add_le_add (add_le_add h3 le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add h4 le_rfl) le_rfl) le_rfl)
    le_rfl).trans ?_
  rw [h5]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h6 h7) h8) le_rfl) le_rfl)
    le_rfl).trans (le_of_eq ?_)
  ring

end table

end FAEST
