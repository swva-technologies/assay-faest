/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import FAEST.ByteLink
public import Assay.RandomOracle.Sampling

/-!
# EUF-NMA of the byte-level signatures

The probabilistic half of the reduction of the byte-level signatures' EUF-NMA to the chained
experiment of `FAEST.ParamSet.byteGames`. A byte-level forger, run through the router of
`ByteReduction.lean`, wins exactly when the chained forger does (the routed run has the
distribution of the byte-level run, `prEvent_byteVerdict_eq`), unless the vector commitment's
binding breaks; that costs the bound of `VoleBinding.lean` on the router's `H0` and `H1` queries
(`prEvent_bindingBad_le`). The chained experiment is bounded by Assay's round-by-round
Fiat–Shamir theorem on the padded response games.

## Main statements

* `FAEST.prEvent_byteNmaExperiment_le` — EUF-NMA of the byte-level signatures (non-EM sets):
  at most the named key-recovery solver's success, plus `Q` times the largest round error, plus
  the chained hashing's and the binding's collision terms, `Q = 4 (q + τ + 7) + 3`.
* `FAEST.prEvent_byteNmaExperiment_le_owf` — the same, with key recovery for the one-way
  function: a key mapping the public key's input to its output.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp RoundByRound Assay Assay.MultiRound Assay.RandomOracle
open scoped ENNReal

attribute [local instance] KnowledgeExtractionFamily.chainSpec.sampleable

variable {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
  (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-! ## The router with the extra queries -/

/-- **The router with the extra queries caches its answers in its mirror.** -/
theorem caches_byteRoutedImpl_withExtra (pk : ByteArray) :
    Caches (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra p.byteExtra) (fun s => s.1.1.1) := by
  intro q s z hz
  simp only [QueryImpl.apply_compose, withExtra_apply, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨⟨u, s₁⟩, h₁, hz⟩ := hz
  have hle := mirror_le_of_mem_support_routedImpl _ _ (p.byteExtra (.inr q)) s h₁
  have hz' : z ∈ support ((p.byteRoutedImpl hp hash5 t pk (.inr q)).run s₁) := by simpa using hz
  have hm := mem_support_routedImpl_run_inr_mirror _ _ q s₁ hz'
  exact ⟨hm.1, fun q' y h => hm.2 q' y (hle q' y h)⟩

/-- The router's start: empty mirror, no snapshots, empty chained cache. -/
def ParamSet.routerStart (p : ParamSet) [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    (t : Crt.Tables) :
    (p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache :=
  (((∅, []), fun _ => none), ∅)

/-- The router's invariant holds at the start. -/
theorem routerInvExtra_routerStart (pk : ByteArray) :
    p.RouterInvExtra hp hash5 t pk (p.routerStart hp t) := by
  refine ⟨⟨fun _ h => by simp [ParamSet.routerStart] at h, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [ParamSet.routerStart]

/-- **An accepting run through the router**: the verifier's hash functions read from the end
mirror accept the forgery and cache its queries, and the invariant holds at the end. -/
theorem verifyWith_of_mem_support_routed
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) {z : ((ByteArray × ByteArray) × Bool) ×
      ((p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache)}
    (hz : z ∈ support ((simulateQ (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra p.byteExtra)
      (p.forgeAndVerify hash5 t forger pk)).run (p.routerStart hp t)))
    (htrue : z.1.2 = true) :
    p.verifyWith t (p.cacheHashes hash5 z.2.1.1.1) pk z.1.1.1 z.1.1.2 = true ∧
      p.VerifierCached hash5 t z.2.1.1.1 pk z.1.1.1 z.1.1.2 ∧ p.RouterInvExtra hp hash5 t pk z.2 :=
          by
  have hinv := simulateQ_run_preservesInv _ _ (preservesInv_routerInvExtra p hp hash5 t pk) _ _
    (routerInvExtra_routerStart hp hash5 t pk) z hz
  unfold ParamSet.forgeAndVerify at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨out, s₁⟩, -, ⟨w, hw, rfl⟩⟩ := hz
  have := verifyWith_of_mem_support_verifyQ p hash5 t (caches_byteRoutedImpl_withExtra hp hash5
      t pk)
    pk out.1 out.2 s₁ hw htrue
  exact ⟨this.1, this.2, hinv⟩

/-- A binding break on the router's mirror: a graph-game win on its `H0`/`H1` trace, or a bad
`H0` answer in its cache. -/
def ParamSet.BindingBad (p : ParamSet) (M : p.ByteMirror) : Prop :=
  GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace M.2) ∨
    (p.bavcCache M.1).HasBadAnswer p.uhashBad

/-- The chained run of `chainForger` is the run through the router followed by the chained
verifier on the forged proof, from the chained cache the router left. -/
theorem fsChainExtractionRun_chainForger
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    (p.byteGames hp t).fsChainExtractionRun
        ((fun out => (pk, out.2)) <$> p.chainForger hp hash5 t forger pk) =
      (simulateQ (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra p.byteExtra)
          (p.forgeAndVerify hash5 t forger pk)).run (p.routerStart hp t) >>= fun z =>
        (fun v => ((pk, v.1), v.2)) <$>
          (simulateQ (p.byteGames hp t).chainSpec.romImpl ((p.byteGames hp t).fsChainVerifyTrace
            pk (p.forgedProof hp hash5 t z.2.1 pk z.1.1.1 z.1.1.2))).run z.2.2 := by
  unfold KnowledgeExtractionFamily.fsChainExtractionRun ParamSet.chainForger
  rw [QueryImpl.simulateQ_compose]
  simp only [map_bind, bind_assoc, simulateQ_bind, StateT.run_bind, simulateQ_pure]
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp [ParamSet.routerStart, map_eq_bind_pure_comp, bind_assoc]
  rfl

/-- **A binding break for a forgery** `out = (msg, sig)` under `pk`, on a mirror: a graph-game
win on its `H0`/`H1` trace, or an ambiguous leaf commitment among its `H1` inputs at the
forgery's IV (`LeafBad`). Unlike `BindingBad`, it asks nothing of `H0`'s other answers, so it
fits FAEST-EM. -/
def ParamSet.ForgeryBindingBad (p : ParamSet) (pk : ByteArray) (out : ByteArray × ByteArray)
    (M : p.ByteMirror) : Prop :=
  GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace M.2) ∨ p.LeafBad M pk out.1 out.2

/-- Without a binding break on the mirror, there is none for any forgery. -/
theorem ParamSet.not_forgeryBindingBad_of_not_bindingBad (p : ParamSet) {pk : ByteArray}
    {out : ByteArray × ByteArray} {M : p.ByteMirror} (h : ¬ p.BindingBad M) :
    ¬ p.ForgeryBindingBad pk out M := by
  rintro (hg | ⟨u, hu, i, hi, _, _, _, _, r, r', hr, hr', hc, hc', hne⟩)
  · exact h (Or.inl hg)
  · exact h (Or.inr ⟨_, u, hu, i, hi, ⟨r, hr⟩, ⟨r', hr'⟩, hne, hc.trans hc'.symm⟩)

/-- **An accepted forgery without a binding break for it is an accepted chained proof**, in
every parameter set: in the run through the router, the forgery verifies with no
`ForgeryBindingBad` on the mirror with at most the probability that the chained verifier accepts
`chainForger`'s proof. -/
theorem prEvent_routed_le_chain_of_forgery (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    Pr{let z ← (simulateQ (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra p.byteExtra)
            (p.forgeAndVerify hash5 t forger pk)).run (p.routerStart hp t)}[
          z.1.2 = true ∧ ¬ p.ForgeryBindingBad pk z.1.1 z.2.1.1] ≤
      Pr{let z ← (p.byteGames hp t).fsChainExtractionRun
            ((fun out => (pk, out.2)) <$> p.chainForger hp hash5 t forger pk)}[z.1.2.1 = true] := by
  rw [fsChainExtractionRun_chainForger]
  refine prEvent_le_prEvent_bind_of_support _ _ _ _ fun z hz hzE => ?_
  obtain ⟨hacc, hcached, hinv⟩ := verifyWith_of_mem_support_routed hp hash5 t forger pk hz hzE.1
  rcases z with ⟨out, ⟨M, τ⟩, C⟩
  obtain ⟨ws, hws⟩ := chainVerify_forgedProof_of_not_leafBad hp htab hcrt hinv hacc hcached
    (not_or.1 hzE.2).1 (not_or.1 hzE.2).2
  erw [hws]
  simp only [map_pure]
  refine prEvent_eq_one_of_forall_mem_support _ _ fun w hw => ?_
  have hw' : w = ((pk, true, ws), C) := (mem_support_pure_iff _ _).1 hw
  rw [hw']

/-- **An accepted forgery without a binding break is an accepted chained proof**: in the run
through the router, the forgery verifies with no binding break on the mirror with at most the
probability that the chained verifier accepts `chainForger`'s proof. -/
theorem prEvent_routed_le_chain (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    Pr{let z ← (simulateQ (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra p.byteExtra)
            (p.forgeAndVerify hash5 t forger pk)).run (p.routerStart hp t)}[
          z.1.2 = true ∧ ¬ p.BindingBad z.2.1.1] ≤
      Pr{let z ← (p.byteGames hp t).fsChainExtractionRun
            ((fun out => (pk, out.2)) <$> p.chainForger hp hash5 t forger pk)}[z.1.2.1 = true] :=
  (prEvent_mono_of_support _ _ _ fun _ _ h =>
    ⟨h.1, p.not_forgeryBindingBad_of_not_bindingBad h.2⟩).trans
      (prEvent_routed_le_chain_of_forgery hp hash5 t htab hcrt forger pk)

/-! ## The laws of the runs -/

omit [Fact (Irreducible p.field.modulus)] in
/-- **The byte-level verdict is read off the traced run with the extra queries.** -/
theorem prEvent_byteVerdict_eq
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    Pr{let b ← (simulateQ p.byteSpec.romImpl (do
        let out ← forger pk
        p.verifyQ hash5 t pk out.1 out.2)).run' ∅}[b = true] =
      Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec)
          (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])}[
            w.1.2 = true] := by
  -- The verdict is the second output of `forgeAndVerify`; the extra queries do not change its
  -- law; the traced run projects to the random oracle's run.
  have h1 : (do
      let out ← forger pk
      p.verifyQ hash5 t pk out.1 out.2) = (fun x => x.2) <$> p.forgeAndVerify hash5 t forger pk :=
          by
    simp [ParamSet.forgeAndVerify, map_bind]
  let : MeasurableSpace ((ByteArray × ByteArray) × Bool) := ⊤
  have h3 : (simulateQ p.byteSpec.romImpl (simulateQ (withExtra p.byteExtra)
      (p.forgeAndVerify hash5 t forger pk))).run' ∅ =ᵈ
        (simulateQ p.byteSpec.romImpl (p.forgeAndVerify hash5 t forger pk)).run' ∅ :=
    EvalDistEq.of_evalDist_eq (evalDist_run'_simulateQ_withExtra _ _ _)
  have h4 : Prod.fst <$> (simulateQ (tracedOracleImpl p.byteSpec)
      (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, []) =
        (simulateQ p.byteSpec.romImpl (simulateQ (withExtra p.byteExtra)
          (p.forgeAndVerify hash5 t forger pk))).run' ∅ := by
    rw [StateT.run'_eq, ← tracedOracleImpl_run_proj_eq, Functor.map_map]
    rfl
  calc _ = Pr{let x ← (simulateQ p.byteSpec.romImpl (p.forgeAndVerify hash5 t forger pk)).run' ∅}[
          x.2 = true] := by
        rw [h1, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map]
        simp only [Functor.map_map]
    _ = Pr{let x ← (simulateQ p.byteSpec.romImpl (simulateQ (withExtra p.byteExtra)
          (p.forgeAndVerify hash5 t forger pk))).run' ∅}[x.2 = true] := (h3.prEvent_eq _).symm
    _ = _ := by
        rw [← h4, prEvent_map]

/-- **The run through the router, read back through its mirror, is the traced run** of the
forger and the verifier with the extra queries. -/
theorem routed_evalDistEq_traced
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    (fun z => (z.1, z.2.1.1)) <$> (simulateQ (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra
        p.byteExtra)
        (p.forgeAndVerify hash5 t forger pk)).run (p.routerStart hp t) =ᵈ
      (simulateQ (tracedOracleImpl p.byteSpec)
        (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, []) := by
  have key := evalDist_routeImpl_run (p.byteRoute hp hash5 t pk) (fun s q _ => p.byteRecord s q)
    (p.byteDecode hp t) (byteDecode_of_byteRoute p hp hash5 t pk)
    (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk)) ((∅, []), fun _ =>
        none) ∅
    (fun _ h => by simp at h)
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map] at key
  rw [QueryImpl.simulateQ_compose]
  exact key

/-- **An event of the forgery, the verdict and the mirror** has the same probability in the run
through the router and in the traced run. -/
theorem prEvent_routed_eq_traced_of
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) (P : (ByteArray × ByteArray) × Bool → p.ByteMirror → Prop) :
    Pr{let z ← (simulateQ (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra p.byteExtra)
            (p.forgeAndVerify hash5 t forger pk)).run (p.routerStart hp t)}[P z.1 z.2.1.1] =
      Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec)
          (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])}[
            P w.1 w.2] := by
  rw [← (routed_evalDistEq_traced hp hash5 t forger pk).prEvent_eq, prEvent_map]

/-- **The forgery verifies with no binding break** with the same probability in the run through
the router and in the traced run. -/
theorem prEvent_routed_eq_traced
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    Pr{let z ← (simulateQ (p.byteRoutedImpl hp hash5 t pk ∘ₛ withExtra p.byteExtra)
            (p.forgeAndVerify hash5 t forger pk)).run (p.routerStart hp t)}[
          z.1.2 = true ∧ ¬ p.BindingBad z.2.1.1] =
      Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec)
          (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])}[
            w.1.2 = true ∧ ¬ p.BindingBad w.2] :=
  prEvent_routed_eq_traced_of hp hash5 t forger pk fun o M => o.2 = true ∧ ¬ p.BindingBad M

/-! ## The binding break on the traced run -/

/-- The `H1` queries among the verifier's hash functions. -/
def byteGraph : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool :=
  Sum.elim bavcGraph fun _ => false

/-- The nodes of an `H1` query; none for the other hash functions. -/
def ParamSet.byteNodeIn (p : ParamSet) :
    (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Finset ByteArray :=
  Sum.elim p.bavcNodeIn fun _ => ∅

/-- The node of an `H0` or `H1` answer. -/
def ParamSet.byteNodeOut (p : ParamSet) :
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) → p.byteSpec.Range q → ByteArray
  | .inl t, y => p.bavcNodeOut t y
  | .inr _, _ => ByteArray.empty

/-- A bad `H0` answer among the verifier's hash functions. -/
def ParamSet.byteBad (p : ParamSet) :
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) → p.byteSpec.Range q → Prop
  | .inl t, y => p.uhashBad t y
  | .inr _, _ => False

omit [Fact (Irreducible p.field.modulus)] in
/-- The graph nodes of a trace are those of its `H0`/`H1` part. -/
theorem graphNodes_byteGraph (l : List ((q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) ×
    p.byteSpec.Range q)) :
    graphNodes byteGraph p.byteNodeIn p.byteNodeOut l =
      graphNodes bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨q | q, y⟩ := e
    · simp only [graphNodes, ParamSet.bavcTrace, List.filterMap_cons] at ih ⊢
      rw [ih]
      rfl
    · simp only [graphNodes, ParamSet.bavcTrace, List.filterMap_cons] at ih ⊢
      rw [← ih]
      rfl

omit [Fact (Irreducible p.field.modulus)] in
/-- The graph game is won on a trace exactly when it is won on its `H0`/`H1` part. -/
theorem graphFlag_byteGraph_iff (l : List ((q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) ×
    p.byteSpec.Range q)) :
    GraphFlag byteGraph p.byteNodeIn p.byteNodeOut l ↔
      GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨q | q, y⟩ := e
    · simp only [GraphFlag, ParamSet.bavcTrace, List.filterMap_cons] at ih ⊢
      rw [ih, graphNodes_byteGraph]
      rfl
    · simp only [GraphFlag, ParamSet.bavcTrace, List.filterMap_cons] at ih ⊢
      rw [← ih]
      simp [byteGraph]

omit [Fact (Irreducible p.field.modulus)] in
/-- A bad `H0` answer in the `H0`/`H1` part of a cache is a bad answer of the cache. -/
theorem hasBadAnswer_bavcCache_iff (c : p.byteSpec.QueryCache) :
    (p.bavcCache c).HasBadAnswer p.uhashBad ↔ c.HasBadAnswer p.byteBad := by
  constructor
  · rintro ⟨t, u, h, hb⟩
    exact ⟨.inl t, u, h, hb⟩
  · rintro ⟨q | q, u, h, hb⟩
    · exact ⟨q, u, h, hb⟩
    · exact hb.elim

omit [Fact (Irreducible p.field.modulus)] in
/-- **A binding break on a traced run** of a computation making at most `Q` hash queries has
probability at most `(τ + 1) Q² / 2^(2λ) + Q τ / 2^λ`: a graph-game win among the `H1` queries,
or a bad `H0` answer. -/
theorem prEvent_bindingBad_le (hp : p ∈ allParamSets) (hem : p.em = false) {α : Type}
    (oa : OracleComp (unifSpec + p.byteSpec) α) {Q : ℕ}
    (hQ : IsQueryBoundP oa (fun t => t.isRight = true) Q) :
    Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec) oa).run (∅, [])}[p.BindingBad w.2] ≤
      (p.tau + 1) * (Q : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
        (Q : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹) := by
  -- As for `prEvent_bindingBreak_le`: the graph game among the `H1` queries, and a bad `H0`
  -- answer in the cache, each on the same traced run.
  set run := (simulateQ (tracedOracleImpl p.byteSpec) oa).run (∅, [])
  let GF : p.byteSpec.QueryCache × List ((q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) ×
      p.byteSpec.Range q) → Prop := fun s =>
    GraphFlag byteGraph p.byteNodeIn p.byteNodeOut s.2 ∧ graphCount byteGraph s.2 ≤ Q
  have hsupp : ∀ w ∈ support run, p.BindingBad w.2 → GF w.2 ∨ w.2.1.HasBadAnswer p.byteBad := by
    intro w hw hbad
    have hcnt := graphCount_le_of_mem_support_tracedOracleImpl byteGraph
      (hQ.of_imp fun t ht => by rcases t with _ | _ <;> simp_all) (∅, []) hw
    simp only [graphCount, zero_add] at hcnt
    rcases hbad with hg | hb
    · exact Or.inl ⟨(graphFlag_byteGraph_iff _).2 hg, hcnt⟩
    · exact Or.inr ((hasBadAnswer_bavcCache_iff _).1 hb)
  have hgf : Pr{let w ← run}[GF w.2] ≤
      (p.tau + 1) * (Q : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ := by
    have hk : ∀ q, byteGraph q = true → (p.byteNodeIn q).card ≤ p.tau + 1 := by
      rintro ((_ | x) | _) hq
      · simp [byteGraph, bavcGraph] at hq
      · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact Finset.card_image_le.trans (Finset.card_range _).le
      · simp [byteGraph] at hq
    have hspread : ∀ q, byteGraph q = true → ∀ W : Finset ByteArray,
        Pr{let y ← ($ᵗ p.byteSpec.Range q : ProbComp (p.byteSpec.Range q))}[
          p.byteNodeOut q y ∈ W] ≤ W.card * (2 ^ (2 * p.lambda) : ℝ≥0∞)⁻¹ := by
      rintro (t | _) hq W
      · exact prEvent_bavcNodeOut_mem_le hp t hq W
      · simp [byteGraph] at hq
    have := prEvent_graphFlag_le byteGraph p.byteNodeIn p.byteNodeOut (Nat.le_add_left 1 _) hk
      _ (by simp) hspread oa Q
    simpa using this
  have hbad : Pr{let w ← run}[w.2.1.HasBadAnswer p.byteBad] ≤
      (Q : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹) := by
    have e : Pr{let w ← run}[w.2.1.HasBadAnswer p.byteBad] =
        Pr{let w ← (simulateQ (unifFwdImpl p.byteSpec + p.byteSpec.randomOracle) oa).run ∅}[
          w.2.HasBadAnswer p.byteBad] := by
      rw [← tracedOracleImpl_run_proj_eq, prEvent_map]
      rfl
    rw [e]
    refine (prEvent_run_hasBadAnswer_le p.byteBad (fun _ => p.tau * (2 ^ p.lambda)⁻¹)
      (fun q => ?_) oa hQ).trans ?_
    · rcases q with t | _
      · exact prEvent_uhashBad_le hp hem t
      · change Pr{let u ← ($ᵗ _ : ProbComp _)}[False] ≤ _
        simp
    · rw [ciSup_const]
  calc Pr{let w ← run}[p.BindingBad w.2]
      ≤ Pr{let w ← run}[GF w.2 ∨ w.2.1.HasBadAnswer p.byteBad] :=
        prEvent_mono_of_support _ _ _ hsupp
    _ ≤ Pr{let w ← run}[GF w.2] + Pr{let w ← run}[w.2.1.HasBadAnswer p.byteBad] :=
        prEvent_or_le _ _ _
    _ ≤ _ := add_le_add hgf hbad

omit [Fact (Irreducible p.field.modulus)] in
/-- **The graph game on a traced run** of a computation making at most `Q` hash queries: its
`H1` queries win with probability at most `(τ + 1) Q² / 2^(2λ)`. -/
theorem prEvent_graphFlag_bavcTrace_le (hp : p ∈ allParamSets) {α : Type}
    (oa : OracleComp (unifSpec + p.byteSpec) α) {Q : ℕ}
    (hQ : IsQueryBoundP oa (fun t => t.isRight = true) Q) :
    Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec) oa).run (∅, [])}[
      GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut (p.bavcTrace w.2.2)] ≤
      (p.tau + 1) * (Q : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ := by
  -- As in `prEvent_bindingBad_le`: the graph game among the `H1` queries, with the count.
  refine (prEvent_mono_of_support _ _ (fun w => GraphFlag byteGraph p.byteNodeIn p.byteNodeOut
      w.2.2 ∧ graphCount byteGraph w.2.2 ≤ Q) fun w hw hg => ?_).trans ?_
  · have hcnt := graphCount_le_of_mem_support_tracedOracleImpl byteGraph
      (hQ.of_imp fun t ht => by rcases t with _ | _ <;> simp_all) (∅, []) hw
    simp only [graphCount, zero_add] at hcnt
    exact ⟨(graphFlag_byteGraph_iff _).2 hg, hcnt⟩
  · have hk : ∀ q, byteGraph q = true → (p.byteNodeIn q).card ≤ p.tau + 1 := by
      rintro ((_ | x) | _) hq
      · simp [byteGraph, bavcGraph] at hq
      · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact Finset.card_image_le.trans (Finset.card_range _).le
      · simp [byteGraph] at hq
    have hspread : ∀ q, byteGraph q = true → ∀ W : Finset ByteArray,
        Pr{let y ← ($ᵗ p.byteSpec.Range q : ProbComp (p.byteSpec.Range q))}[
          p.byteNodeOut q y ∈ W] ≤ W.card * (2 ^ (2 * p.lambda) : ℝ≥0∞)⁻¹ := by
      rintro (t | _) hq W
      · exact prEvent_bavcNodeOut_mem_le hp t hq W
      · simp [byteGraph] at hq
    have := prEvent_graphFlag_le byteGraph p.byteNodeIn p.byteNodeOut (Nat.le_add_left 1 _) hk
      _ (by simp) hspread oa Q
    simpa using this

/-! ## Query counts -/

omit [Fact (Irreducible p.field.modulus)] in
/-- A hash query, then a computation making at most `m` hash queries. -/
theorem isQueryBoundP_byteQuery_bind {α : Type}
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (k : p.byteSpec.Range q → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ y, IsQueryBoundP (k y) (fun t => t.isRight = true) m) :
    IsQueryBoundP (p.byteQuery q >>= k) (fun t => t.isRight = true) (m + 1) := by
  rw [ParamSet.byteQuery, isQueryBoundP_query_bind_iff]
  simpa using h

omit [Fact (Irreducible p.field.modulus)] in
/-- The `H1` queries over a list. -/
theorem isQueryBoundP_mapM_byteQuery_bind {α : Type} (g : ℕ → ByteArray) :
    ∀ (l : List ℕ) (k : List p.H1Value → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ},
      (∀ ys, IsQueryBoundP (k ys) (fun t => t.isRight = true) m) →
        IsQueryBoundP ((l.mapM fun i => p.byteQuery (.inl (.inr (g i)))) >>= k)
          (fun t => t.isRight = true) (m + l.length)
  | [], k, m, h => by simpa using h []
  | a :: l, k, m, h => by
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.length_cons]
    rw [← Nat.add_assoc]
    exact isQueryBoundP_byteQuery_bind _ _ fun y =>
      isQueryBoundP_mapM_byteQuery_bind g l _ fun ys => h (y :: ys)

omit [Fact (Irreducible p.field.modulus)] in
/-- **The verifier makes at most `τ + 7` hash queries.** -/
theorem isQueryBoundP_verifyQ (pk msg sig : ByteArray) :
    IsQueryBoundP (p.verifyQ hash5 t pk msg sig) (fun t => t.isRight = true) (p.tau + 7) := by
  unfold ParamSet.verifyQ
  dsimp only
  split
  · trivial
  refine (isQueryBoundP_byteQuery_bind (m := p.tau + 6) _ _ fun mu =>
    (isQueryBoundP_byteQuery_bind (m := p.tau + 5) _ _ fun iv =>
      (isQueryBoundP_byteQuery_bind (m := p.tau + 4) _ _ fun uh => ?_).mono
        (by omega)).mono (by omega)).mono (by omega)
  split
  · exact isQueryBoundP_pure _ _ _
  · rw [show p.tau + 4 = 4 + (List.range p.tau).length by simp; omega]
    refine isQueryBoundP_mapM_byteQuery_bind _ _ _ fun ys => ?_
    exact isQueryBoundP_byteQuery_bind _ _ fun h => isQueryBoundP_byteQuery_bind _ _ fun c1 =>
      isQueryBoundP_byteQuery_bind _ _ fun c2 => isQueryBoundP_byteQuery_bind _ _ fun c3 =>
        isQueryBoundP_pure _ _ _

omit [Fact (Irreducible p.field.modulus)] in
/-- The forger and the verifier make at most `q + τ + 7` hash queries. -/
theorem isQueryBoundP_forgeAndVerify
    {forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)} {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) (pk : ByteArray) :
    IsQueryBoundP (p.forgeAndVerify hash5 t forger pk) (fun t => t.isRight = true) (q + (p.tau +
        7)) :=
  isQueryBoundP_bind (hq pk) fun out _ =>
    (isQueryBoundP_bind (isQueryBoundP_verifyQ hash5 t pk out.1 out.2) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono le_rfl

omit [Fact (Irreducible p.field.modulus)] in
/-- The extra queries: three before an `H9` query, none otherwise. -/
theorem isQueryBoundP_byteExtra (q : (unifSpec + p.byteSpec).Domain) :
    IsQueryBoundP (p.byteExtra q) (fun t => t.isRight = true)
      (if q.isRight = true then 3 else 0) := by
  rcases q with n | ((_ | _) | ⟨tag, x⟩)
  · trivial
  · trivial
  · trivial
  · cases tag
    case chall1 =>
      exact isQueryBoundP_byteQuery_bind _ _ fun _ => isQueryBoundP_byteQuery_bind _ _ fun _ =>
        isQueryBoundP_byteQuery_bind _ _ fun _ => isQueryBoundP_pure _ _ _
    all_goals trivial

omit [Fact (Irreducible p.field.modulus)] in
/-- With the extra queries, the forger and the verifier make at most `4 (q + τ + 7)` hash
queries. -/
theorem isQueryBoundP_withExtra_forgeAndVerify
    {forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)} {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) (pk : ByteArray) :
    IsQueryBoundP (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))
      (fun t => t.isRight = true) (4 * (q + (p.tau + 7))) :=
  isQueryBoundP_simulateQ_withExtra p.byteExtra isQueryBoundP_byteExtra _
    (isQueryBoundP_forgeAndVerify hash5 t hq pk)

/-- `chainForger` makes at most `4 (q + τ + 7)` queries to the chained random oracle. -/
theorem isQueryBoundP_chainForger
    {forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)} {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) (pk : ByteArray) :
    IsQueryBoundP (p.chainForger hp hash5 t forger pk) (fun t => t.isRight = true)
      (4 * (q + (p.tau + 7))) :=
  (isQueryBoundP_bind (isQueryBoundP_simulateQ_routeImpl_run _ _
    (isQueryBoundP_withExtra_forgeAndVerify hash5 t hq pk) _) fun _ _ => isQueryBoundP_pure _ _
        0).mono
      le_rfl

/-! ## FAEST-EM: the binding break as an almost-injectivity game -/

/-- **The almost-injectivity adversary of a byte-level forger** for one public key (the
specification's `B_t` for the forgery): the traced run of the forger and the verifier with the
extra queries, then the IV the verifier read for the forgery with the tweaks and blocks of every
`H1` input of the run. It never inverts the PRG. -/
noncomputable def ParamSet.byteInjectivityAdversary
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) : ProbComp (ByteArray × List (ℕ × ByteArray)) :=
  (fun w : ((ByteArray × ByteArray) × Bool) × p.ByteMirror =>
      (p.cacheTagged w.2.1 .iv ((p.sigFields w.1.1.2).ivPre ++
        p.cacheTagged w.2.1 .mu (p.pkIn pk ++ p.pkOut pk ++ w.1.1.1)),
      p.leafTuples (p.bavcTrace w.2.2))) <$>
    (simulateQ (tracedOracleImpl p.byteSpec)
      (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])

omit [Fact (Irreducible p.field.modulus)] in
/-- **The binding break for a forgery in FAEST-EM** has probability at most the graph game's
`(τ + 1) Q² / 2^(2λ)`, `Q = 4 (q + τ + 7)`, plus the success of the named adversary
`byteInjectivityAdversary` in the PRG's almost-injectivity game. -/
theorem prEvent_forgeryBindingBad_le_em (hp : p ∈ allParamSets) (hem : p.em = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) (pk : ByteArray) :
    Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec)
        (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])}[
          p.ForgeryBindingBad pk w.1.1 w.2] ≤
      (p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
        Pr{let z ← p.byteInjectivityAdversary hash5 t forger pk}[p.InjectivityWin z] := by
  -- The graph game, and an ambiguous commitment at the forgery's IV, which wins the game.
  refine (prEvent_or_le _ _ _).trans (add_le_add
    (prEvent_graphFlag_bavcTrace_le hp _ (isQueryBoundP_withExtra_forgeAndVerify hash5 t hq pk))
    ?_)
  unfold ParamSet.byteInjectivityAdversary
  rw [prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun w _ ⟨_, _, hla⟩ => injectivityWin_leafTuples hem hla

/-! ## The reduction for one public key -/

/-- **For one public key, the byte-level forger wins at most as often as `chainForger` against
the chained random oracle, plus a binding break for its forgery**, in every parameter set: as
`prEvent_byteVerdict_le`, with `ForgeryBindingBad` on the traced run. -/
theorem prEvent_byteVerdict_le_of_forgery (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    Pr{let b ← (simulateQ p.byteSpec.romImpl (do
        let out ← forger pk
        p.verifyQ hash5 t pk out.1 out.2)).run' ∅}[b = true] ≤
      Pr{let z ← (p.byteGames hp t).fsChainExtractionRun
          ((fun out => (pk, out.2)) <$> p.chainForger hp hash5 t forger pk)}[z.1.2.1 = true] +
        Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec)
          (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])}[
            p.ForgeryBindingBad pk w.1.1 w.2] := by
  -- Split on a binding break in the traced run; without one, the run through the router
  -- (with the same law) gives an accepted chained proof.
  classical
  rw [prEvent_byteVerdict_eq]
  calc _ ≤ Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec)
          (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])}[
            (w.1.2 = true ∧ ¬ p.ForgeryBindingBad pk w.1.1 w.2) ∨
              p.ForgeryBindingBad pk w.1.1 w.2] :=
        prEvent_mono_of_support _ _ _ fun w _ h =>
          (em (p.ForgeryBindingBad pk w.1.1 w.2)).elim Or.inr fun hb => Or.inl ⟨h, hb⟩
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add_left
        ((prEvent_routed_eq_traced_of hp hash5 t forger pk
          fun o M => o.2 = true ∧ ¬ p.ForgeryBindingBad pk o.1 M).symm.trans_le
          (prEvent_routed_le_chain_of_forgery hp hash5 t htab hcrt forger pk)) _)

/-- **For one public key, the byte-level forger wins at most as often as `chainForger` against
the chained random oracle, plus a binding break**: a forgery verifies with at most the
probability that the chained verifier accepts `chainForger`'s proof plus that of a binding break
on the traced run of the forger and the verifier with the extra queries. -/
theorem prEvent_byteVerdict_le (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    Pr{let b ← (simulateQ p.byteSpec.romImpl (do
        let out ← forger pk
        p.verifyQ hash5 t pk out.1 out.2)).run' ∅}[b = true] ≤
      Pr{let z ← (p.byteGames hp t).fsChainExtractionRun
          ((fun out => (pk, out.2)) <$> p.chainForger hp hash5 t forger pk)}[z.1.2.1 = true] +
        Pr{let w ← (simulateQ (tracedOracleImpl p.byteSpec)
          (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run (∅, [])}[
            p.BindingBad w.2] :=
  (prEvent_byteVerdict_le_of_forgery hp hash5 t htab hcrt forger pk).trans
    (add_le_add le_rfl (prEvent_mono_of_support _
      (fun w : ((ByteArray × ByteArray) × Bool) × p.ByteMirror =>
        p.ForgeryBindingBad pk w.1.1 w.2) (fun w => p.BindingBad w.2) fun w _ h => by
          by_contra hn
          exact p.not_forgeryBindingBad_of_not_bindingBad hn h))

/-! ## EUF-NMA of the byte-level signatures -/

/-- Each challenge value has probability at most `2^-λ`: the challenge spaces have `2^(8λ+64)`,
`2^(3λ+64)` and `2^λ` elements. -/
theorem prEvent_byteChallenge_le (round : Fin 3) (c : (p.byteGames hp t).Challenge round) :
    Pr{let u ← (p.byteGames hp t).sampleChallenge round}[u = c] ≤ (2 ^ p.lambda : ℝ≥0∞)⁻¹ := by
  have hl := eight_mul_lambda_div hp
  fin_cases round
  · revert c
    change ∀ c : p.Challenge, Pr{let u ← ($ᵗ p.Challenge : ProbComp _)}[u = c] ≤ _
    intro c
    rw [SampleableType.prEvent_uniformSample_eq_singleton, card_challenge hp]
    push_cast
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by omega))
  · revert c
    change ∀ c : p.ChallengeRest, Pr{let u ← ($ᵗ p.ChallengeRest : ProbComp _)}[u = c] ≤ _
    intro c
    rw [SampleableType.prEvent_uniformSample_eq_singleton, card_challengeRest hp]
    push_cast
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by omega))
  · revert c
    change ∀ c : p.RawChallenge, Pr{let u ← ($ᵗ p.RawChallenge : ProbComp _)}[u = c] ≤ _
    intro c
    rw [SampleableType.prEvent_uniformSample_eq_singleton, card_byteString, hl]
    push_cast
    exact le_rfl

/-- Equality of proof queries, classically: the key-recovery solver needs it only to look up
its forger's queries. -/
noncomputable instance ParamSet.decEqFSQuery : DecidableEq (p.byteGames hp t).FSQuery :=
  Classical.decEq _

/-- **EUF-NMA of FAEST's byte-level signatures in the random-oracle model, in every parameter
set, with the binding break left as an event**: as `prEvent_byteNmaExperiment_le`, with the last
term the probability of a binding break for the forgery (`ForgeryBindingBad`) on the traced run,
over the public key. `prEvent_byteNmaExperiment_le` bounds it statistically outside FAEST-EM,
`prEvent_byteNmaExperiment_le_em` by the PRG's almost-injectivity game in FAEST-EM. -/
theorem prEvent_byteNmaExperiment_le_of_forgery (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) {r : ByteArray → (p.byteGames hp t).Witness → Bool}
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness r)
    (hrel : ∀ pk w, Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.byteConstraints pk) w →
      r pk w = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← byteNmaExperiment p hash5 t hr.gen forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) r (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t forger pk))}[
              b = true] +
        ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
          p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
            (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            (2 * (2 ^ p.lambda)⁻¹)) +
        Pr{let w ← hr.gen >>= fun x => (fun w => (x.1, w)) <$>
          (simulateQ (tracedOracleImpl p.byteSpec)
            (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger x.1))).run (∅, [])}[
            p.ForgeryBindingBad w.1 w.2.1.1 w.2.2] := by
  -- Per public key, the byte-level verdict is the chained verdict plus a binding break
  -- (`prEvent_byteVerdict_le`); the chained experiment is bounded by
  -- `prEvent_chainNmaExperiment_le` on the padded response games.
  classical
  let : Fintype (AdjoinRoot p.field.modulus) := Fintype.ofEquiv _ (p.elemEquiv hp)
  have hgames := KnowledgeExtractionFamily.extensionalConditions_pad _ (fun _ => ByteArray)
    (responseGames_extensionalConditions (p.voleHashFamily (p.ell + 6))
      (p.zkBatch p.byteCount) p.byteConstraints (fun _ => p.transcriptMasks) (p.rawKey hp t)
      (catchesNonzero_voleHashChallenge_points hp (p.ell + 6))
      (batchesNonzero_zkBatch_exceptions hp p.byteCount)
      (fun pk j => totalDegree_transcriptConstraints_le hp _ _ _) (rawKey_injective hp t))
  have hext := KnowledgeExtractionFamily.extend_injective_pad _ (fun _ => ByteArray)
    fun round c m ch c' m' ch' h => responseGames_extend_injective (d := 7)
      (p.voleHashFamily (p.ell + 6)) (p.zkBatch p.byteCount) p.byteConstraints
      (fun _ => p.transcriptMasks) (p.rawKey hp t) round c c' m m' ch ch' h
  have hchain := prEvent_chainNmaExperiment_le (p.byteGames hp t) hr (fun pk (_ : ByteArray) => pk)
    (fun pk _ w h => hrel pk w h) hgames (prEvent_byteChallenge_le hp t) hext
    (p.chainForger hp hash5 t forger) (isQueryBoundP_chainForger hp hash5 t hq)
  refine le_trans ?_ (add_le_add hchain le_rfl)
  -- The byte-level experiment, key by key.
  unfold byteNmaExperiment chainNmaExperiment
  refine prEvent_bind_le_add_of_forall_le hr.gen _ _
    (fun x => (fun w => (x.1, w)) <$> (simulateQ (tracedOracleImpl p.byteSpec)
      (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger x.1))).run (∅, []))
    (fun b => b = true) _
    (fun w : ByteArray × ((ByteArray × ByteArray) × Bool) × p.ByteMirror =>
      p.ForgeryBindingBad w.1 w.2.1.1 w.2.2) fun x => ?_
  obtain ⟨pk, sk⟩ := x
  simp only [bind_pure_comp]
  rw [prEvent_map, prEvent_map]
  exact prEvent_byteVerdict_le_of_forgery hp hash5 t htab hcrt forger pk

/-- **EUF-NMA of FAEST's byte-level signatures in the random-oracle model** (non-EM parameter
sets). A forger making at most `q` queries to the verifier's hash functions forges without
signing queries with probability at most the success of the named key-recovery solver (run on
`chainForger`), plus `(Q + 3)` times the largest round-by-round error, the collision term of
chained hashing at `2^-λ` per challenge value, and the binding term
`(τ + 1) Q² / 2^(2λ) + Q τ / 2^λ` of the VOLE commitment, where `Q = 4 (q + τ + 7)`. The solver
returns a witness of the relation `r`, which holds of every witness of the constraints of the
public key (`hrel`). -/
theorem prEvent_byteNmaExperiment_le (hem : p.em = false) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) {r : ByteArray → (p.byteGames hp t).Witness → Bool}
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness r)
    (hrel : ∀ pk w, Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.byteConstraints pk) w →
      r pk w = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← byteNmaExperiment p hash5 t hr.gen forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) r (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t forger pk))}[
              b = true] +
        ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
          p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
            (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            (2 * (2 ^ p.lambda)⁻¹)) +
        ((p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
          ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹)) := by
  -- `prEvent_byteNmaExperiment_le_of_forgery`; a binding break for the forgery is one on the
  -- mirror, bounded statistically key by key.
  refine (prEvent_byteNmaExperiment_le_of_forgery hp hash5 t htab hcrt hr hrel forger hq).trans
    (add_le_add le_rfl ?_)
  refine (prEvent_mono_of_support _ _ (fun w => p.BindingBad w.2.2) fun w _ h => by
    by_contra hn
    exact p.not_forgeryBindingBad_of_not_bindingBad hn h).trans ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
  rw [prEvent_map]
  exact prEvent_bindingBad_le hp hem _ (isQueryBoundP_withExtra_forgeAndVerify hash5 t hq x.1)

/-- **The almost-injectivity adversary of a byte-level forger** (FAEST-EM): draw a public key
from the generator, then run `byteInjectivityAdversary` on it. -/
noncomputable def ParamSet.nmaInjectivityAdversary {W : Type} (gen : ProbComp (ByteArray × W))
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) :
    ProbComp (ByteArray × List (ℕ × ByteArray)) := do
  let x ← gen
  p.byteInjectivityAdversary hash5 t forger x.1

/-- **EUF-NMA of FAEST-EM's byte-level signatures in the random-oracle model.** As
`prEvent_byteNmaExperiment_le`, with the binding term `(τ + 1) Q² / 2^(2λ)` plus the success of the
named adversary `nmaInjectivityAdversary` in the PRG's almost-injectivity game (the
specification's Definition 10.13), `Q = 4 (q + τ + 7)`, in place of the `H0` term. -/
theorem prEvent_byteNmaExperiment_le_em (hem : p.em = true) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) {r : ByteArray → (p.byteGames hp t).Witness → Bool}
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness r)
    (hrel : ∀ pk w, Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.byteConstraints pk) w →
      r pk w = true)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← byteNmaExperiment p hash5 t hr.gen forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) r (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t forger pk))}[
              b = true] +
        ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
          p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
            (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            (2 * (2 ^ p.lambda)⁻¹)) +
        (Pr{let z ← p.nmaInjectivityAdversary hash5 t hr.gen forger}[p.InjectivityWin z] +
          (p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹) := by
  -- `prEvent_byteNmaExperiment_le_of_forgery`, then the binding break key by key.
  refine (prEvent_byteNmaExperiment_le_of_forgery hp hash5 t htab hcrt hr hrel forger hq).trans
    (add_le_add le_rfl ?_)
  refine prEvent_bind_le_add_const _ _ _ _ _ fun x => ?_
  rw [prEvent_map, add_comm]
  exact prEvent_forgeryBindingBad_le_em hash5 t hp hem forger hq x.1

/-! ## Key recovery is recovering the one-way function's key -/

/-- In the parameter sets without the Even–Mansour shape, the cipher's state has four words. -/
theorem nst_of_em_false : ∀ p ∈ allParamSets, p.em = false → p.nst = 4 := by
  decide

/-- The one-way function's input has the cipher state's `4 nst` bytes and its output `β` times
as many, in every parameter set. -/
theorem owfBytes_shape : ∀ p ∈ allParamSets,
    p.owfInputBytes = 4 * p.nst ∧ p.owfOutputBytes = 4 * p.nst * p.beta := by
  decide

/-- **The relation of the one-way function**: for a public key of the right size, the key held
by the witness's first `ℓ` entries maps its input to its output. -/
noncomputable def ParamSet.owfRelation (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (pk : ByteArray) (w : Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus) : Bool :=
  decide (pk.size = p.pkBytes →
    owf p (p.witnessKey (w ∘ Fin.castLE (by omega))) (p.pkIn pk) = p.pkOut pk)

/-- **A witness of a public key's constraints holds a key of the one-way function**: the bit
constraints make its first `ℓ` entries bits, and the circuit's constraints then give the key
(`owf_witnessKey`). -/
theorem owfRelation_of_satisfies (hp : p ∈ allParamSets) (pk : ByteArray)
    (w : Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus)
    (h : Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.byteConstraints pk) w) :
    p.owfRelation pk w = true := by
  -- Read each constraint of `signatureConstraints` at the witness's first `ℓ` entries.
  simp only [ParamSet.owfRelation, decide_eq_true_eq]
  intro hsize
  set w' : Fin p.ell → AdjoinRoot p.field.modulus := w ∘ Fin.castLE (by omega)
  have hall : ∀ j, MvPolynomial.eval w'
      (p.signatureConstraints (p.pkIn pk) (p.pkOut pk) j) = 0 := by
    intro j
    have := h (Fin.cast (by rw [ParamSet.byteCount, p.constraintCount_eq]) j)
    simp only [ParamSet.byteConstraints, ParamSet.transcriptConstraints, Fin.cast_cast,
      Fin.cast_eq_self, MvPolynomial.eval_rename] at this
    simpa using this
  have hbin : ∀ i, w' i = 0 ∨ w' i = 1 := by
    intro i
    have := hall (Fin.castAdd _ i)
    simp only [ParamSet.signatureConstraints, Fin.append_left, ParamSet.bitPoly,
      MvPolynomial.eval_mul, MvPolynomial.eval_add, MvPolynomial.eval_X,
      map_one, mul_eq_zero] at this
    rcases this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination h1 - two_eq_zero_field p)
  have hc : ∀ j, MvPolynomial.eval w' (p.constraintPolys (p.pkIn pk) (p.pkOut pk) j) = 0 := by
    intro j
    simpa [ParamSet.signatureConstraints] using hall (Fin.natAdd _ j)
  obtain ⟨hin, hout⟩ := owfBytes_shape p hp
  refine ParamSet.owf_witnessKey hp _ _ ?_ ?_ w' hbin hc
  · simp only [ParamSet.pkIn, ByteArray.size_extract, ParamSet.pkBytes] at hsize ⊢
    omega
  · simp only [ParamSet.pkOut, ByteArray.size_extract, ParamSet.pkBytes] at hsize ⊢
    omega

/-- **EUF-NMA of FAEST's byte-level signatures, reduced to recovering a key of the one-way
function** (non-EM parameter sets): `prEvent_byteNmaExperiment_le` with the relation
`owfRelation`, which every witness of a public key's constraints meets. For any generator of
public keys with witnesses of the one-way function, the named solver's success is that of
recovering, from the public key, a key that maps its input to its output. -/
theorem prEvent_byteNmaExperiment_le_owf (hem : p.em = false) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.owfRelation)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← byteNmaExperiment p hash5 t hr.gen forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) p.owfRelation (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t forger pk))}[
              b = true] +
        ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
          p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
            (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            (2 * (2 ^ p.lambda)⁻¹)) +
        ((p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
          ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹)) :=
  prEvent_byteNmaExperiment_le hp hash5 t hem htab hcrt hr (owfRelation_of_satisfies hp) forger
      hq

/-! ## FAEST-EM key recovery -/

/-- **The relation of FAEST-EM's one-way function** (the Even–Mansour one-wayness the
specification assumes): for a public key `(x, y)` of the right size, the key `k` held by the
witness's first `ℓ` entries satisfies `E_x(k) ⊕ k = y`, where `E_x` is the cipher keyed by the
public input. -/
noncomputable def ParamSet.emRelation (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (pk : ByteArray) (w : Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus) : Bool :=
  decide (pk.size = p.pkBytes →
    owfEm p (p.witnessKey (w ∘ Fin.castLE (by omega))) (p.pkIn pk) = p.pkOut pk)

/-- In FAEST-EM the one-way function's relation is the Even–Mansour relation. -/
theorem owfRelation_eq_emRelation (hem : p.em = true) : p.owfRelation = p.emRelation := by
  funext pk w
  simp [ParamSet.owfRelation, ParamSet.emRelation, owf, hem]

/-- **EUF-NMA of FAEST-EM's byte-level signatures, reduced to FAEST-EM key recovery**:
`prEvent_byteNmaExperiment_le_em` with the relation `emRelation`, which every witness of a public
key's constraints meets. For any generator of public keys with witnesses, the named solver's
success is that of finding, from `(x, y)`, a key `k` with `E_x(k) ⊕ k = y`. -/
theorem prEvent_byteNmaExperiment_le_em_owf (hem : p.em = true) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.emRelation)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← byteNmaExperiment p hash5 t hr.gen forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) p.emRelation (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t forger pk))}[
              b = true] +
        ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
          p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
            (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            (2 * (2 ^ p.lambda)⁻¹)) +
        (Pr{let z ← p.nmaInjectivityAdversary hash5 t hr.gen forger}[p.InjectivityWin z] +
          (p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹) :=
  prEvent_byteNmaExperiment_le_em hp hash5 t hem htab hcrt hr
    (fun pk w h => owfRelation_eq_emRelation hem ▸ owfRelation_of_satisfies hp pk w h) forger hq

end FAEST
