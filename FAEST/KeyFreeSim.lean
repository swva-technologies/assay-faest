/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.KeyFreeHonest
public import FAEST.ByteOverlay

/-!
# The key-free signer as a signing simulator

With honest `chall_1` and `chall_2` queries, the key-free signer reads nothing secret and
programs only its grinding draws at `chall_2 ‖ …`: it is the programming signer of a simulator,
`kfSim`, whose queries `kfCore` chain the message to the prefix it programs through `μ`,
`chall_1` and `chall_2`. The simulator's game is then reduced to byte-level EUF-NMA by
`signerGame_progSigner_le_byteNma`.

* `ParamSet.kfCore`, `ParamSet.kfSim`: the key-free signer's queries and its simulator.
* `ParamSet.progSigner_kfSim`: **the honest key-free signer is the programming signer of
  `kfSim`**, on public keys of the scheme's size.
* `ParamSet.coreChains_kfCore`: the queries chain the message to the programmed prefix.
* `isQueryBoundP_chainGraph_kfSim`, `isQueryBoundP_all_kfSim`: three chain queries, `τ + 6`
  hash queries.
* `ParamSet.cmaExperiment_keyFreeSigner_le_byteNma`: **the key-free signer's chosen-message
  experiment** is bounded by byte-level EUF-NMA of the overlay forger of `kfSim`, a chain
  collision and the cost of programming the challenges.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec SecretEncoding
open scoped ENNReal

namespace FAEST
open Crt VCVio.Algorithms.Rijndael Assay.BinaryField
variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- A uniform `iv_pre`. -/
noncomputable def ivPreDraw : ProbComp {b : ByteArray // b.size = ivBytes} :=
  $ᵗ {b : ByteArray // b.size = ivBytes}

/-- The key-free signer's queries before programming, for the one-way function's input `owfIn`
and output `owfOut`: its signature, and the prefix `pre3` with the grinding draws to program
there. -/
noncomputable def ParamSet.kfCoreWith (ivD : ProbComp {b : ByteArray // b.size = ivBytes}) (D : ℕ)
    (key0 owfIn owfOut msg : ByteArray) :
    OracleComp (unifSpec + p.byteSpec) (ByteArray × Option (ByteArray × List p.RawChallenge)) := do
  let g ← (liftM (p.grindDraw grindFuel 0) : OracleComp (unifSpec + p.byteSpec) _)
  let mu ← p.byteQuery (.inr (.mu, owfIn ++ owfOut ++ msg))
  let ivPre ← (liftM ivD : OracleComp (unifSpec + p.byteSpec) _)
  let iv ← p.byteQuery (.inr (.iv, ivPre.1 ++ mu.1))
  let u ← p.uhashBy p.byteQuery iv.1
  let V ← (liftM (p.treeViewHybrid D (iv.1, p.grindHidden g.1, u)) :
    OracleComp (unifSpec + p.byteSpec) _)
  let gv ← (liftM (p.freshGates hash5 t iv.1 ((g.1.map Prod.fst).getD ByteArray.empty)
    (p.smallVolesOf (p.viewExps iv.1 (p.grindHidden g.1) V))) :
    OracleComp (unifSpec + p.byteSpec) _)
  let bavc ← p.bavcViewBy p.byteQuery iv.1 (p.grindHidden g.1) u V
  let X := p.keyFreePieces t (p.extendWitness key0 owfIn) owfIn owfOut
    (g, mu.1, ivPre.1, iv.1, u, ∅, ∅) V gv bavc
  let ch1 ← p.byteQuery (.inr (.chall1, X.1))
  let ch2 ← p.byteQuery (.inr (.chall2, X.2.1 ch1))
  return (X.2.2.2 ch1 ch2, some (X.2.2.1 ch1 ch2, g.2))

/-- The key-free signer's queries before programming, for the public key `pk`. -/
noncomputable def ParamSet.kfCore (D : ℕ) (key0 pk msg : ByteArray) :
    OracleComp (unifSpec + p.byteSpec) (ByteArray × Option (ByteArray × List p.RawChallenge)) :=
  p.kfCoreWith hash5 t ivPreDraw D key0 (p.pkIn pk) (p.pkOut pk) msg

/-- A run of verifier queries under the programming simulator is the random oracle on the
verifier part of the cache. -/
theorem ParamSet.run_simulateQ_progImpl_simEmbed {α : Type}
    (oa : OracleComp (unifSpec + p.byteSpec) α) (c : p.cmaSpec.QueryCache) :
    (simulateQ (progImpl (hs₁ := p.byteSpec) (hs₂ := p.randSpec))
        (simulateQ p.simEmbed oa)).run c =
      (fun z => (z.1, p.withByte c z.2)) <$> (simulateQ p.byteSpec.romImpl oa).run c.fst := by
  rw [← QueryImpl.simulateQ_compose]
  have h := map_run_simulateQ_eq_of_query_map_eq p.byteSpec.romImpl
    (progImpl (hs₁ := p.byteSpec) (hs₂ := p.randSpec) ∘ₛ p.simEmbed) (p.withByte c) ?_ oa c.fst
  · rw [p.withByte_fst_eq c c fun _ => rfl] at h
    rw [← h]
    rfl
  · rintro (n | q) b
    · simp [ParamSet.simEmbed, progImpl, QueryImpl.add, OracleSpec.romImpl, unifFwdImpl]
    · have hT : (p.withByte c b).toFn (.inl q) = b.toFn q := rfl
      have hC : ∀ u, p.withByte c (b.cacheQuery q u) = (p.withByte c b).cacheQuery (.inl q) u := by
        intro u
        have h1 := p.fst_cacheQuery_inl (p.withByte c b) q u
        rw [p.fst_withByte] at h1
        rw [← h1]
        refine p.withByte_fst_eq c _ fun x => ?_
        rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
        rfl
      simp [ParamSet.simEmbed, progImpl, QueryImpl.add, OracleSpec.romImpl]
      erw [hT]
      rcases b.toFn q with _ | u
      · simp [hC]
      · simp

/-- The commitment from a view commutes with simulating its queries. -/
theorem simulateQ_bavcViewBy {ι' : Type} {spec : OracleSpec ι'} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m)
    (byteQ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) →
      OracleComp spec (p.byteSpec.Range q))
    (iv : ByteArray) (hidden : Array ℕ) (uhash : ByteArray) (V : TreeView p.TreeKey ByteArray) :
    simulateQ impl (p.bavcViewBy byteQ iv hidden uhash V) =
      p.bavcViewBy (fun q => simulateQ impl (byteQ q)) iv hidden uhash V := by
  unfold ParamSet.bavcViewBy
  simp [List.mapM_map, Function.comp_def]

/-- The commitment from a view asks no challenge hash. -/
theorem ParamSet.bavcViewBy_congr {m : Type → Type} [Monad m]
    {byteQ byteQ' : (q : _) → m (p.byteSpec.Range q)}
    (h : ∀ q, isChallQuery q = false → byteQ q = byteQ' q) (iv : ByteArray) (hidden : Array ℕ)
    (uhash : ByteArray) (V : TreeView p.TreeKey ByteArray) :
    p.bavcViewBy byteQ iv hidden uhash V = p.bavcViewBy byteQ' iv hidden uhash V := by
  have hl : ∀ x, byteQ (.inl x) = byteQ' (.inl x) := fun x => h _ rfl
  unfold ParamSet.bavcViewBy
  simp only [hl]

/-- Simulating the queries of the leaf hash's key. -/
theorem simulateQ_uhashBy {ι' : Type} {spec : OracleSpec ι'} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m)
    (byteQ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) →
      OracleComp spec (p.byteSpec.Range q)) (iv : ByteArray) :
    simulateQ impl (p.uhashBy byteQ iv) = p.uhashBy (fun q => simulateQ impl (byteQ q)) iv := by
  unfold ParamSet.uhashBy
  split_ifs <;> simp

/-- The leaf hash's key asks no challenge hash. -/
theorem ParamSet.uhashBy_congr {m : Type → Type} [Monad m]
    {byteQ byteQ' : (q : _) → m (p.byteSpec.Range q)}
    (h : ∀ q, isChallQuery q = false → byteQ q = byteQ' q) (iv : ByteArray) :
    p.uhashBy byteQ iv = p.uhashBy byteQ' iv := by
  unfold ParamSet.uhashBy
  rw [h _ rfl]

/-- Programming the grinding draws writes them over the verifier part of the cache. -/
theorem ParamSet.run_simulateQ_progImpl_programGrind (pre3 : ByteArray) :
    ∀ (ctr : ℕ) (us : List p.RawChallenge) (c : p.cmaSpec.QueryCache),
      (simulateQ (progImpl (hs₁ := p.byteSpec) (hs₂ := p.randSpec))
          (p.programGrind pre3 ctr us)).run c =
        pure ((), p.withByte c (p.writeGrind pre3 ctr us c.fst))
  | _, [], c => by
    simp [ParamSet.programGrind, ParamSet.writeGrind, p.withByte_fst_eq c c fun _ => rfl]
  | ctr, u :: us, c => by
    rw [ParamSet.programGrind, simulateQ_bind, StateT.run_bind]
    have h1 : (simulateQ (progImpl (hs₁ := p.byteSpec) (hs₂ := p.randSpec))
        (liftM (p.simSpec.query (.inr ⟨.inr (.chall3, pre3 ++ u32le ctr), u⟩)) :
          OracleComp p.simSpec Unit)).run c =
        pure ((), c.cacheQuery (.inl (.inr (.chall3, pre3 ++ u32le ctr))) u) := by
      erw [simulateQ_spec_query]
      show (progWrite (hs₁ := p.byteSpec) (hs₂ := p.randSpec) _).run c = _
      simp only [progWrite]
      exact StateT.run_modify _ _
    rw [h1, pure_bind]
    dsimp only
    rw [ParamSet.run_simulateQ_progImpl_programGrind pre3 (ctr + 1) us, p.fst_cacheQuery_inl,
      ParamSet.writeGrind]
    congr 2

/-- A verifier query under the random oracle. -/
theorem ParamSet.simulateQ_romImpl_byteQuery (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) :
    simulateQ p.byteSpec.romImpl (p.byteQuery q) = p.byteSpec.randomOracle q := by
  erw [simulateQ_spec_query]
  rfl

/-- Off the challenge hashes, the programming hash is the random oracle. -/
theorem ParamSet.progQuery_of_not_chall {q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)}
    (hq : isChallQuery q = false) : p.progQuery q = p.byteSpec.randomOracle q := by
  simp [ParamSet.progQuery, hq]

/-- The pieces of the key-free signer read no cache of its state. -/
theorem ParamSet.keyFreePieces_caches (w0 owfIn owfOut : ByteArray)
    (g : Option (ByteArray × ℕ) × List p.RawChallenge) (mu ivPre iv u : ByteArray)
    (c : p.cmaSpec.QueryCache) (b : p.byteSpec.QueryCache) (V : TreeView p.TreeKey ByteArray)
    (gv : Array (ℕ × ℕ)) (bavc : Bavc) :
    p.keyFreePieces t w0 owfIn owfOut (g, mu, ivPre, iv, u, c, b) V gv bavc =
      p.keyFreePieces t w0 owfIn owfOut (g, mu, ivPre, iv, u, ∅, ∅) V gv bavc :=
  rfl

/-- Writing the verifier part twice keeps the last. -/
@[simp] theorem ParamSet.withByte_withByte (c : p.cmaSpec.QueryCache)
    (b b' : p.byteSpec.QueryCache) :
    p.withByte (p.withByte c b) b' = p.withByte c b' :=
  p.withByte_fst_eq (p.withByte c b) (p.withByte c b') fun _ => rfl

/-- **The key-free signing simulator**: the key-free signer's queries, then the programming of
its grinding draws. -/
noncomputable def ParamSet.kfSim (D : ℕ) (key0 pk msg : ByteArray) :
    OracleComp p.simSpec ByteArray :=
  p.signOfCore (p.kfCore hash5 t D key0 pk msg)

/-- **The honest key-free signer is the programming signer of the key-free simulator**, on a
public key of the scheme's size. -/
theorem ParamSet.progSigner_kfSim (D : ℕ) (key0 pk msg : ByteArray) (c : p.cmaSpec.QueryCache)
    (hpk : pk.size = p.pkBytes) :
    progSigner (p.kfSim hash5 t D key0 pk) msg c =
      p.keyFreeSignerWith hash5 t (fun q => p.byteSpec.randomOracle q) D key0 pk msg c := by
  have hout : p.pkOut pk = pk.extract p.owfInputBytes pk.size := by rw [ParamSet.pkOut, hpk]
  unfold progSigner ParamSet.kfSim ParamSet.signOfCore ParamSet.kfCore
  rw [hout, simulateQ_bind, StateT.run_bind, p.run_simulateQ_progImpl_simEmbed, bind_map_left]
  unfold ParamSet.kfCoreWith ParamSet.keyFreeSignerWith ParamSet.pkStart ParamSet.bavcRun
    ParamSet.twoChall
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, bind_map_left,
    simulateQ_bavcViewBy, simulateQ_uhashBy, bind_assoc, pure_bind, simulateQ_pure,
    StateT.run_pure,
    p.simulateQ_romImpl_byteQuery, p.run_simulateQ_progImpl_programGrind, p.withByte_withByte,
    p.fst_withByte]
  have hv : ∀ iv hidden uhash V, p.bavcViewBy (fun q => p.byteSpec.randomOracle q) iv hidden uhash V
      = p.bavcViewBy p.progQuery iv hidden uhash V :=
    fun _ _ _ _ => p.bavcViewBy_congr (fun q hq => (p.progQuery_of_not_chall hq).symm) _ _ _ _
  have hu : ∀ iv, p.uhashBy (fun q => p.byteSpec.randomOracle q) iv = p.uhashBy p.progQuery iv :=
    fun _ => p.uhashBy_congr (fun q hq => (p.progQuery_of_not_chall hq).symm) _
  simp only [hv, hu, p.progQuery_of_not_chall (show isChallQuery (.inr (.mu, _)) = false from rfl),
    p.progQuery_of_not_chall (show isChallQuery (.inr (.iv, _)) = false from rfl)]
  rfl

/-- The pieces' `chall_1`, `chall_2` and `chall_3` inputs begin with `μ`, `chall_1` and
`chall_2`. -/
theorem ParamSet.keyFreePieces_prefixes (w0 owfIn owfOut : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (gv : Array (ℕ × ℕ)) (bavc : Bavc) :
    (∃ r, (p.keyFreePieces t w0 owfIn owfOut s V gv bavc).1 = s.2.1 ++ r) ∧
    (∀ c1, ∃ r, (p.keyFreePieces t w0 owfIn owfOut s V gv bavc).2.1 c1 = c1.1 ++ r) ∧
    (∀ c1 c2, ∃ r, (p.keyFreePieces t w0 owfIn owfOut s V gv bavc).2.2.1 c1 c2 = c2.1 ++ r) := by
  simp only [ParamSet.keyFreePieces, ParamSet.a0Phase, ByteArray.append_assoc]
  exact ⟨⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩

/-- **The key-free core chains its message to the prefix it programs.** -/
theorem ParamSet.coreChains_kfCore (D : ℕ) (key0 pk msg : ByteArray) :
    p.CoreChains pk msg (p.kfCore hash5 t D key0 pk msg) := by
  intro s hO z hz pre3 drawn hr
  unfold ParamSet.kfCore ParamSet.kfCoreWith at hz
  dsimp only at hz
  have hOnone : ∀ tag x, tag ≠ .chall3 → s.1.1 (.inr (tag, x)) = none := by
    intro tag x htag
    by_contra h
    obtain ⟨x', hx'⟩ := hO _ h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hx'
    exact htag hx'.1
  obtain ⟨g, s₁, e₁, l₁, hz⟩ := p.exists_of_mem_support_core_bind _ _ s hz
  obtain ⟨mu, s₂, e₂, l₂, hmu, hz⟩ := p.exists_of_mem_support_core_query_bind _ _ s₁ hz
  obtain ⟨ivPre, s₃, e₃, l₃, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₂ hz
  obtain ⟨iv, s₄, e₄, l₄, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₃ hz
  obtain ⟨u, s₅, e₅, l₅, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₄ hz
  obtain ⟨V, s₆, e₆, l₆, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₅ hz
  obtain ⟨gv, s₇, e₇, l₇, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₆ hz
  obtain ⟨bavc, s₈, e₈, l₈, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₇ hz
  obtain ⟨ch1, s₉, e₉, l₉, hch1, hz⟩ := p.exists_of_mem_support_core_query_bind _ _ s₈ hz
  obtain ⟨ch2, s₁₀, e₁₀, l₁₀, hch2, hz⟩ := p.exists_of_mem_support_core_query_bind _ _ s₉ hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -⟩ := hr
  have E₁ : s₁.1 = s.1 := e₁
  have E₈ : s₈.1 = s.1 := by rw [e₈, e₇, e₆, e₅, e₄, e₃, e₂, e₁]
  have E₉ : s₉.1 = s.1 := by rw [e₉, E₈]
  rw [E₁] at hmu
  rw [E₈] at hch1
  rw [E₉] at hch2
  have hR₁ := eq_some_of_overlayCache hmu (hOnone _ _ (by decide))
  have hR₉ := eq_some_of_overlayCache hch1 (hOnone _ _ (by decide))
  have hR₁₀ := eq_some_of_overlayCache hch2 (hOnone _ _ (by decide))
  have L₂ : s₂.2 ≤ s₁₀.2 := l₃.trans <| l₄.trans <| l₅.trans <| l₆.trans <| l₇.trans <|
    l₈.trans <| l₉.trans l₁₀
  obtain ⟨⟨r1, e1⟩, h2, h3⟩ := p.keyFreePieces_prefixes t (p.extendWitness key0 (p.pkIn pk))
    (p.pkIn pk) (p.pkOut pk) (g, mu.1, ivPre.1, iv.1, u, ∅, ∅) V gv bavc
  obtain ⟨r2, e2⟩ := h2 ch1
  obtain ⟨r3, e3⟩ := h3 ch1 ch2
  exact ⟨mu, ch1, ch2, _, _, r1, r2, r3, L₂ hR₁, l₁₀ hR₉, e1, hR₁₀, e2, e3⟩

/-- The commitment from a view asks nothing selected by `g`, if `g` selects no `H0` or `H1`
query. -/
theorem isQueryBoundP_graph_bavcViewBy_bind
    (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool) (hg : ∀ x, g (.inl x) = false)
    {α : Type} (iv : ByteArray) (hidden : Array ℕ) (uhash : ByteArray)
    (V : TreeView p.TreeKey ByteArray) (k : Bavc → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ b, IsQueryBoundP (k b) (fun t => Sum.elim (fun _ => false) g t = true) m) :
    IsQueryBoundP (p.bavcViewBy p.byteQuery iv hidden uhash V >>= k)
      (fun t => Sum.elim (fun _ => false) g t = true) m := by
  unfold ParamSet.bavcViewBy
  simp only [bind_assoc]
  refine isQueryBoundP_graph_mapM_bind g hg _ _ _ fun ys => ?_
  refine (isQueryBoundP_graph_byteQuery_bind g (m := m) _ _ fun y => ?_).mono (by simp [hg])
  simpa using h _

/-- The commitment from a view asks at most `τ + 1` hash queries. -/
theorem isQueryBoundP_all_bavcViewBy_bind {α : Type} (iv : ByteArray) (hidden : Array ℕ)
    (uhash : ByteArray) (V : TreeView p.TreeKey ByteArray)
    (k : Bavc → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ b, IsQueryBoundP (k b) (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true)
      m) :
    IsQueryBoundP (p.bavcViewBy p.byteQuery iv hidden uhash V >>= k)
      (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (m + (p.tau + 1)) := by
  unfold ParamSet.bavcViewBy
  simp only [bind_assoc]
  refine (isQueryBoundP_all_mapM_bind (m := m + 1) _ _ _ fun ys => ?_).mono
    (by simp only [List.length_map, List.length_range]; omega)
  refine (isQueryBoundP_graph_byteQuery_bind (fun _ => true) (m := m) _ _ fun y => ?_).mono
    (by simp only [ite_true]; omega)
  simpa using h _

/-- The leaf hash's key asks nothing selected by `g`, if `g` selects no `H0` or `H1` query. -/
theorem isQueryBoundP_graph_uhashBy_bind
    (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool) (hg : ∀ x, g (.inl x) = false)
    {α : Type} (iv : ByteArray) (k : ByteArray → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ u, IsQueryBoundP (k u) (fun t => Sum.elim (fun _ => false) g t = true) m) :
    IsQueryBoundP (p.uhashBy p.byteQuery iv >>= k)
      (fun t => Sum.elim (fun _ => false) g t = true) m := by
  unfold ParamSet.uhashBy
  split_ifs
  · simpa using h _
  · rw [bind_map_left]
    refine (isQueryBoundP_graph_byteQuery_bind g (m := m) _ _ fun y => h _).mono (by simp [hg])

/-- The leaf hash's key asks at most one hash query. -/
theorem isQueryBoundP_all_uhashBy_bind {α : Type} (iv : ByteArray)
    (k : ByteArray → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ u, IsQueryBoundP (k u) (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true)
      m) :
    IsQueryBoundP (p.uhashBy p.byteQuery iv >>= k)
      (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (m + 1) := by
  unfold ParamSet.uhashBy
  split_ifs
  · simpa using (h _).mono (by omega)
  · rw [bind_map_left]
    exact (isQueryBoundP_graph_byteQuery_bind (fun _ => true) (m := m) _ _ fun y => h _).mono
      (by simp)

set_option maxRecDepth 4000 in
/-- **The key-free core asks at most three chain queries**: `μ`, `chall_1` and `chall_2`. -/
theorem isQueryBoundP_chainGraph_kfCore (D : ℕ) (key0 pk msg : ByteArray) :
    IsQueryBoundP (p.kfCore hash5 t D key0 pk msg)
      (fun t => Sum.elim (fun _ => false) p.chainGraph t = true) 3 := by
  have hg : ∀ x, p.chainGraph (.inl x) = false := fun _ => rfl
  unfold ParamSet.kfCore
  generalize ivPreDraw = ivD
  unfold ParamSet.kfCoreWith
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun g => ?_
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun mu => ?_).mono
    (by simp [ParamSet.chainGraph])
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun ivPre => ?_
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun iv => ?_).mono
    (by simp [ParamSet.chainGraph])
  refine isQueryBoundP_graph_uhashBy_bind p p.chainGraph hg _ _ fun u => ?_
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun V => ?_
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun gv => ?_
  refine isQueryBoundP_graph_bavcViewBy_bind p p.chainGraph hg _ _ _ _ _ fun bavc => ?_
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 1) _ _ fun ch1 => ?_).mono
    (by simp [ParamSet.chainGraph])
  exact (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 0) _ _ fun ch2 =>
    isQueryBoundP_pure _ _ _).mono (by simp [ParamSet.chainGraph])

/-- **The key-free core asks at most `τ + 6` hash queries.** -/
theorem isQueryBoundP_all_kfCore (D : ℕ) (key0 pk msg : ByteArray) :
    IsQueryBoundP (p.kfCore hash5 t D key0 pk msg)
      (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (p.tau + 6) := by
  have hstep : ∀ {α : Type} (q) (k : p.byteSpec.Range q → OracleComp (unifSpec + p.byteSpec) α)
      {m : ℕ}, (∀ y, IsQueryBoundP (k y)
        (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) m) →
      IsQueryBoundP (p.byteQuery q >>= k)
        (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (m + 1) :=
    fun q k _ h => (isQueryBoundP_graph_byteQuery_bind (fun _ => true) q k h).mono (by simp)
  unfold ParamSet.kfCore
  generalize ivPreDraw = ivD
  unfold ParamSet.kfCoreWith
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun g => ?_
  refine (hstep (m := p.tau + 5) _ _ fun mu => ?_).mono (by omega)
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun ivPre => ?_
  refine (hstep (m := p.tau + 4) _ _ fun iv => ?_).mono (by omega)
  refine (isQueryBoundP_all_uhashBy_bind p (m := p.tau + 3) _ _ fun u => ?_).mono (by omega)
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun V => ?_
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun gv => ?_
  refine (isQueryBoundP_all_bavcViewBy_bind p (m := 2) _ _ _ _ _ fun bavc => ?_).mono (by omega)
  refine (hstep (m := 1) _ _ fun ch1 => ?_).mono (by omega)
  exact (hstep (m := 0) _ _ fun ch2 => isQueryBoundP_pure _ _ _).mono (by omega)

/-- **The key-free simulator keeps the forger's invariant.** -/
theorem ParamSet.forgerInv_of_mem_support_kfSim (D : ℕ) (key0 pk msg : ByteArray)
    (s : OverlayState p.byteSpec p.randSpec) (log : QueryLog (ByteArray →ₒ ByteArray))
    (R : p.byteSpec.QueryCache) (hinv : p.ForgerInv pk s.1 log R) {z : ByteArray × p.ForgerState}
    (hz : z ∈ support ((simulateQ overlaySimFlat (p.kfSim hash5 t D key0 pk msg)).run (s, R))) :
    p.ForgerInv pk z.2.1.1 (log ++ [⟨msg, z.1⟩]) z.2.2 :=
  p.forgerInv_of_mem_support_signOfCore pk msg _ (p.coreChains_kfCore hash5 t D key0 pk msg) s log R
    hinv hz

/-- **The key-free simulator asks at most three chain queries.** -/
theorem isQueryBoundP_chainGraph_kfSim (D : ℕ) (key0 pk msg : ByteArray) :
    IsQueryBoundP (p.kfSim hash5 t D key0 pk msg)
      (fun t => simGraphQuery p.chainGraph t = true) 3 :=
  isQueryBoundP_signOfCore p _ _ (isQueryBoundP_chainGraph_kfCore p hash5 t D key0 pk msg)

/-- **The key-free simulator asks at most `τ + 6` hash queries of the verifier's oracles.** -/
theorem isQueryBoundP_all_kfSim (D : ℕ) (key0 pk msg : ByteArray) :
    IsQueryBoundP (p.kfSim hash5 t D key0 pk msg) (fun t => simGraphQuery (fun _ => true) t = true)
      (p.tau + 6) :=
  isQueryBoundP_signOfCore p _ _ (isQueryBoundP_all_kfCore p hash5 t D key0 pk msg)

/-- **The key-free signer's chosen-message experiment, reduced to byte-level EUF-NMA.** For keys
from `gen` of the scheme's public-key size and a forger making at most `qS` signing and `qH` hash
queries, the experiment with the key-free signer (judged by the verifier with the hash `hash5`)
is won at most as often as the overlay forger of the key-free simulator `kfSim` wins byte-level
EUF-NMA, plus a collision among the `qH + 3 qS + 3` chain queries and the cost of programming the
challenges. -/
theorem ParamSet.cmaExperiment_keyFreeSigner_le_byteNma (D : ℕ) (key0 : ByteArray)
    (gen : ProbComp (ByteArray × ByteArray)) (hgen : ∀ keys ∈ support gen, keys.1.size = p.pkBytes)
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH) :
    𝒟[cmaExperiment gen (p.verifyCma hash5 t)
        (fun pk _ m c => p.keyFreeSigner hash5 t D key0 pk m c) main] {true} ≤
      Pr{let b ← byteNmaExperiment p hash5 t gen
          (fun pk => (·.1) <$> overlayForger (p.kfSim hash5 t D key0 pk) (main pk))}[b = true] +
        ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost +
        (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost := by
  -- Program honestly (`KeyFreeHonest`), read the honest signer as the key-free simulator's
  -- programming signer, then reduce the simulator's game.
  have hprog := p.cmaExperiment_keyFreeSigner_le_honest hash5 t D key0 gen (p.verifyCma hash5 t)
    main hS hH
  have hswap : cmaExperiment gen (p.verifyCma hash5 t) (fun pk _ m c => p.keyFreeSignerWith hash5 t
      (fun q => p.byteSpec.randomOracle q) D key0 pk m c) main =
      signerGame gen (fun pk _ => progSigner (p.kfSim hash5 t D key0 pk)) main
        (fun pk a log => simulateQ (liftLeft p.randSpec)
          (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk a log)) := by
    rw [cmaExperiment_eq_signerGame]
    have hjudge : forgeryJudge (p.verifyCma hash5 t) = fun pk a log =>
        simulateQ (liftLeft p.randSpec)
          (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk a log) := by
      funext pk a log
      exact p.forgeryJudge_verifyCma hash5 t pk a log
    rw [hjudge]
    unfold signerGame
    refine bind_congr_of_forall_mem_support _ fun x hx => ?_
    have hsig : (fun m c => p.keyFreeSignerWith hash5 t (fun q => p.byteSpec.randomOracle q) D
        key0 x.1 m c) = progSigner (p.kfSim hash5 t D key0 x.1) :=
      funext₂ fun m c => (p.progSigner_kfSim hash5 t D key0 x.1 m c (hgen x hx)).symm
    rcases x with ⟨pk, sk⟩
    simp only at hsig ⊢
    rw [hsig]
  have hred := signerGame_progSigner_le_byteNma p hash5 t gen (p.kfSim hash5 t D key0)
    (fun pk msg s log R _ hI hz => p.forgerInv_of_mem_support_kfSim hash5 t D key0 pk msg s log R
      hI hz) (isQueryBoundP_chainGraph_kfSim p hash5 t D key0) main hH hS
  rw [hswap] at hprog
  simp only [← prEvent_eq_evalDist_singleton] at hprog ⊢
  exact hprog.trans (add_le_add hred le_rfl)

end FAEST
