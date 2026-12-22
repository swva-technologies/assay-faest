/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteReduction

/-!
# What the router keeps

The invariants of the router of `ByteReduction.lean`, run with the chained random oracle: the
mirror's trace holds exactly its cached queries; every mirrored challenge query is cached in the
chained oracle at the point the router routed it to, with the same answer; every `H9` input that
was asked has a snapshot, an earlier mirror, at which `iv`, `H0(iv)` and `H1(h)` were already
asked.

## Main definitions

* `FAEST.ParamSet.byteDecode` — the `H9`, `H10` or `H11` query a chained query pads.
* `FAEST.ParamSet.canonPoint` — where the router sends a query, given its snapshots.
* `FAEST.ParamSet.RouterInv` — the invariant of one step of the router.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp RoundByRound Assay Assay.MultiRound Assay.RandomOracle

attribute [local instance] KnowledgeExtractionFamily.chainSpec.sampleable

variable (p : ParamSet) [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
  (t : Crt.Tables)

/-- The query a chained query pads: `H9`, `H10` or `H11` at the padding. -/
noncomputable def ParamSet.byteDecode (q : (p.byteGames hp t).ChainQuery) :
    (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) :=
  match q with
  | ⟨⟨0, _⟩, _, m⟩ => .inr (.chall1, m.2)
  | ⟨⟨1, _⟩, _, m⟩ => .inr (.chall2, m.2)
  | ⟨⟨2, _⟩, _, m⟩ => .inr (.chall3, m.2)

/-- **The router's chained queries pad the queries routed to them.** -/
theorem byteDecode_of_byteRoute (pk : ByteArray) (s : p.ByteMirror × p.Snapshots)
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) (q' : (p.byteGames hp t).ChainQuery)
    (e : (p.byteGames hp t).chainSpec.Range q' ≃ p.byteSpec.Range q)
    (h : p.byteRoute hp t pk s q = some ⟨q', e⟩) : p.byteDecode hp t q' = q := by
  rcases q with q | ⟨tag, x⟩
  · simp [ParamSet.byteRoute] at h
  · cases tag <;> simp only [ParamSet.byteRoute, Option.some.injEq, reduceCtorEq] at h
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h
      rfl
    · split at h
      · simp only [Option.some.injEq] at h
        obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h
        rfl
      · cases h
    · split at h
      · simp only [Option.some.injEq] at h
        obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h
        rfl
      · cases h

/-- Caching an uncached query keeps every cached answer. -/
theorem cacheQuery_of_eq_some {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    {c : spec.QueryCache} {q : ι} (hc : c q = none) (u : spec.Range q) {q' : ι}
    {y : spec.Range q'} (h : c q' = some y) : c.cacheQuery q u q' = some y := by
  by_cases hq : q' = q
  · subst hq
    rw [hc] at h
    cases h
  · rw [QueryCache.cacheQuery_of_ne _ _ hq]
    exact h

/-- **The router's invariant.** The target points decode to mirrored queries
(`Assay.RandomOracle.RouteInv`); the mirror's trace holds exactly its cached queries; a mirrored
`H9` input has a snapshot, and the chained query of round 0 at it is cached with the same answer;
a mirrored `H10` or `H11` input long enough to start with a challenge is cached in the chained
oracle at its chained query, with the same answer; and each snapshot is an earlier mirror, whose
trace holds exactly its cached queries. -/
def ParamSet.RouterInv (pk : ByteArray)
    (s : (p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache) : Prop :=
  RouteInv (p.byteDecode hp t) s ∧
    (∀ q (y : p.byteSpec.Range q),
      (⟨q, y⟩ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q) ∈
        s.1.1.2 ↔ s.1.1.1 q = some y) ∧
    (∀ x (y : p.Challenge), s.1.1.1 (.inr (.chall1, x)) = some y →
      ∃ m, s.1.2 x = some m ∧ s.2 (p.point1 hp t pk m x) = some y) ∧
    (∀ x (y : p.ChallengeRest), s.1.1.1 (.inr (.chall2, x)) = some y →
      ∀ h, s.2 (p.point2 hp t x h) = some y) ∧
    (∀ x (y : p.RawChallenge), s.1.1.1 (.inr (.chall3, x)) = some y →
      ∀ h, s.2 (p.point3 hp t x h) = some y) ∧
    (∀ x m, s.1.2 x = some m → (∃ l, s.1.1.2 = l ++ m.2) ∧
      (∀ q (y : p.byteSpec.Range q), m.1 q = some y → s.1.1.1 q = some y) ∧
      ∀ q (y : p.byteSpec.Range q),
        (⟨q, y⟩ : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q) ∈
          m.2 ↔ m.1 q = some y)

/-- The router and the chained random oracle, as one handler. -/
noncomputable abbrev ParamSet.byteRoutedImpl (pk : ByteArray) :
    QueryImpl (unifSpec + p.byteSpec)
      (StateT ((p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache) ProbComp) :=
  routedImpl (p.byteRoute hp t pk) fun s q _ => p.byteRecord s q

/-- **The router keeps its invariant.** -/
theorem preservesInv_routerInv (pk : ByteArray) :
    QueryImpl.PreservesInv (p.byteRoutedImpl hp t pk) (p.RouterInv hp t pk) := by
  have hdec := byteDecode_of_byteRoute p hp t pk
  rintro (n | q) s hs z hz
  · rw [mem_support_routedImpl_run_inl _ _ n s hz]
    exact hs
  have hR' := preservesInv_routedImpl _ _ (p.byteDecode hp t) hdec (.inr q) s hs.1 z hz
  obtain ⟨hR, htr, h1, h2, h3, hsnap⟩ := hs
  obtain ⟨⟨⟨c, tr⟩, τ⟩, C⟩ := s
  obtain ⟨y, s'⟩ := z
  simp only at htr h1 h2 h3 hsnap
  rcases mem_support_routedImpl_run_inr _ _ _ hdec q _ hR hz with
    ⟨-, hs'⟩ | ⟨hc, q', e, hr, hfresh, hs'⟩ | ⟨hc, hr, hs'⟩
  · simp only at hs'
    subst hs'
    exact ⟨hR, htr, h1, h2, h3, hsnap⟩
  · simp only at hs' hc hr hfresh
    subst hs'
    have hext : ∀ q₂ (y₂ : p.byteSpec.Range q₂), c q₂ = some y₂ → c.cacheQuery q y q₂ = some y₂ :=
      fun _ _ h => cacheQuery_of_eq_some hc y h
    have hCext : ∀ q₂ (y₂ : (p.byteGames hp t).chainSpec.Range q₂), C q₂ = some y₂ →
        C.cacheQuery q' (e.symm y) q₂ = some y₂ := fun _ _ h => cacheQuery_of_eq_some hfresh _ h
    have htr' := mem_cons_iff_cacheQuery htr hc y
    rcases q with q | ⟨tag, x⟩
    · simp [ParamSet.byteRoute] at hr
    cases tag
    · simp [ParamSet.byteRoute] at hr
    · simp [ParamSet.byteRoute] at hr
    · -- `H9`: routed to round 0 at the current mirror, which becomes the snapshot.
      simp only [ParamSet.byteRoute, Option.some.injEq] at hr
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 hr
      cases eq_of_heq he
      refine ⟨hR', htr', fun x' y' hy' => ?_, fun x' y' hy' h => ?_, fun x' y' hy' h => ?_,
        fun x' m hm => ?_⟩
      · by_cases hx : x' = x
        · subst hx
          rw [QueryCache.cacheQuery_self, Option.some.injEq] at hy'
          subst hy'
          exact ⟨(c, tr), by simp [ParamSet.byteRecord], by simp; rfl⟩
        · have hne : (.inr (.chall1, x') : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) ≠
              .inr (.chall1, x) := by simp [hx]
          rw [QueryCache.cacheQuery_of_ne _ _ hne] at hy'
          obtain ⟨m, hm, hCm⟩ := h1 x' y' hy'
          exact ⟨m, by simp [ParamSet.byteRecord, Function.update_of_ne hx, hm], hCext _ _ hCm⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hy'
        exact hCext _ _ (h2 x' y' hy' h)
      · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hy'
        exact hCext _ _ (h3 x' y' hy' h)
      · by_cases hx : x' = x
        · subst hx
          simp only [ParamSet.byteRecord, Function.update_self, Option.some.injEq] at hm
          subst hm
          exact ⟨⟨[_], rfl⟩, hext, htr⟩
        · simp only [ParamSet.byteRecord, Function.update_of_ne hx] at hm
          obtain ⟨⟨l, hl⟩, hle, hmtr⟩ := hsnap x' m hm
          exact ⟨⟨_ :: l, by rw [hl]; rfl⟩, fun q₂ y₂ h => hext _ _ (hle _ _ h), hmtr⟩
    · -- `H10`: routed to round 1.
      simp only [ParamSet.byteRoute] at hr
      split at hr
      · next hlen =>
        simp only [Option.some.injEq] at hr
        obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 hr
        cases eq_of_heq he
        refine ⟨hR', htr', fun x' y' hy' => ?_, fun x' y' hy' h => ?_, fun x' y' hy' h => ?_,
          fun x' m hm => ?_⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hy'
          obtain ⟨m, hm, hCm⟩ := h1 x' y' hy'
          exact ⟨m, by simpa [ParamSet.byteRecord] using hm, hCext _ _ hCm⟩
        · by_cases hx : x' = x
          · subst hx
            rw [QueryCache.cacheQuery_self, Option.some.injEq] at hy'
            subst hy'
            simp only [QueryCache.cacheQuery_self]
            rfl
          · rw [QueryCache.cacheQuery_of_ne _ _ (by simp [hx])] at hy'
            exact hCext _ _ (h2 x' y' hy' h)
        · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hy'
          exact hCext _ _ (h3 x' y' hy' h)
        · simp only [ParamSet.byteRecord] at hm
          obtain ⟨⟨l, hl⟩, hle, hmtr⟩ := hsnap x' m hm
          exact ⟨⟨_ :: l, by rw [hl]; rfl⟩, fun q₂ y₂ h => hext _ _ (hle _ _ h), hmtr⟩
      · cases hr
    · -- `H11`: routed to round 2.
      simp only [ParamSet.byteRoute] at hr
      split at hr
      · next hlen =>
        simp only [Option.some.injEq] at hr
        obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 hr
        cases eq_of_heq he
        refine ⟨hR', htr', fun x' y' hy' => ?_, fun x' y' hy' h => ?_, fun x' y' hy' h => ?_,
          fun x' m hm => ?_⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hy'
          obtain ⟨m, hm, hCm⟩ := h1 x' y' hy'
          exact ⟨m, by simpa [ParamSet.byteRecord] using hm, hCext _ _ hCm⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hy'
          exact hCext _ _ (h2 x' y' hy' h)
        · by_cases hx : x' = x
          · subst hx
            rw [QueryCache.cacheQuery_self, Option.some.injEq] at hy'
            subst hy'
            simp only [QueryCache.cacheQuery_self]
            rfl
          · rw [QueryCache.cacheQuery_of_ne _ _ (by simp [hx])] at hy'
            exact hCext _ _ (h3 x' y' hy' h)
        · simp only [ParamSet.byteRecord] at hm
          obtain ⟨⟨l, hl⟩, hle, hmtr⟩ := hsnap x' m hm
          exact ⟨⟨_ :: l, by rw [hl]; rfl⟩, fun q₂ y₂ h => hext _ _ (hle _ _ h), hmtr⟩
      · cases hr
  · -- Answered by the router: no `H9` input, and no `H10` or `H11` input with a challenge.
    simp only at hs' hc hr
    subst hs'
    have hext : ∀ q₂ (y₂ : p.byteSpec.Range q₂), c q₂ = some y₂ → c.cacheQuery q y q₂ = some y₂ :=
      fun _ _ h => cacheQuery_of_eq_some hc y h
    refine ⟨hR', mem_cons_iff_cacheQuery htr hc y, fun x' y' hy' => ?_, fun x' y' hy' h => ?_,
      fun x' y' hy' h => ?_, fun x' m hm => ?_⟩
    · have hne : q ≠ .inr (.chall1, x') := by
        rintro rfl
        simp [ParamSet.byteRoute] at hr
      rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne)] at hy'
      exact h1 x' y' hy'
    · have hne : q ≠ .inr (.chall2, x') := by
        rintro rfl
        simp [ParamSet.byteRoute, h] at hr
      rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne)] at hy'
      exact h2 x' y' hy' h
    · have hne : q ≠ .inr (.chall3, x') := by
        rintro rfl
        simp [ParamSet.byteRoute, h] at hr
      rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne)] at hy'
      exact h3 x' y' hy' h
    · obtain ⟨⟨l, hl⟩, hle, hmtr⟩ := hsnap x' m hm
      exact ⟨⟨_ :: l, by rw [hl]; rfl⟩, fun q₂ y₂ h => hext _ _ (hle _ _ h), hmtr⟩

/-- A step of the router keeps its snapshots, except that an `H9` input routed for the first time
gets the mirror as its snapshot. -/
theorem snapshots_of_mem_support_byteRoutedImpl (pk : ByteArray)
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (s : (p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache)
    (hs : RouteInv (p.byteDecode hp t) s)
    {z : p.byteSpec.Range q ×
      ((p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache)}
    (hz : z ∈ support ((p.byteRoutedImpl hp t pk (.inr q)).run s)) :
    z.2.1.2 = s.1.2 ∨
      ∃ x, q = .inr (.chall1, x) ∧ z.2.1.2 = Function.update s.1.2 x (some s.1.1) := by
  rcases mem_support_routedImpl_run_inr _ _ _ (byteDecode_of_byteRoute p hp t pk) q _ hs hz with
    ⟨-, hs'⟩ | ⟨-, q', e, -, -, hs'⟩ | ⟨-, -, hs'⟩ <;> rw [hs']
  · exact Or.inl rfl
  · rcases q with q | ⟨tag, x⟩
    · exact Or.inl rfl
    · cases tag
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨x, rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
  · exact Or.inl rfl

/-- At the snapshot `m`, `iv = H4(iv_pre ‖ μ)`, `H0(iv)` and `H1(h)` of the `H9` input `x` were
asked. -/
def ParamSet.ExtrasCached (m : p.ByteMirror) (x : ByteArray) : Prop :=
  let f := p.chall1Fields x
  (m.1 (.inr (.iv, f.2.2.2.2 ++ f.1))).isSome ∧
    (m.1 (.inl (.inl (p.cacheTagged m.1 .iv (f.2.2.2.2 ++ f.1))))).isSome ∧
    (m.1 (.inl (.inr f.2.1))).isSome

/-- **The invariant of the router with the extra queries**: the router's, and every snapshot
was taken after the extra queries of its `H9` input. -/
def ParamSet.RouterInvExtra (pk : ByteArray)
    (s : (p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache) : Prop :=
  p.RouterInv hp t pk s ∧ ∀ x m, s.1.2 x = some m → p.ExtrasCached m x

/-- One query of a run of the router. -/
theorem exists_of_mem_support_byteRoutedImpl_bind (pk : ByteArray) {α : Type}
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (k : p.byteSpec.Range q → OracleComp (unifSpec + p.byteSpec) α)
    (s : (p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache)
    {z : α × ((p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache)}
    (hz : z ∈ support ((simulateQ (p.byteRoutedImpl hp t pk) (p.byteQuery q >>= k)).run s)) :
    ∃ y s₁, (y, s₁) ∈ support ((p.byteRoutedImpl hp t pk (.inr q)).run s) ∧
      z ∈ support ((simulateQ (p.byteRoutedImpl hp t pk) (k y)).run s₁) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨y, s₁⟩, h₁, hz⟩ := hz
  exact ⟨y, s₁, by simpa [ParamSet.byteQuery] using h₁, hz⟩

/-- A query step of the router keeps the invariant with the extra queries when its query is not
an `H9` query. -/
theorem routerInvExtra_of_step (pk : ByteArray)
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) (hq : ∀ x, q ≠ .inr (.chall1, x))
    (s : (p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache)
    (hs : p.RouterInvExtra hp t pk s)
    {z : p.byteSpec.Range q ×
      ((p.ByteMirror × p.Snapshots) × (p.byteGames hp t).chainSpec.QueryCache)}
    (hz : z ∈ support ((p.byteRoutedImpl hp t pk (.inr q)).run s)) :
    p.RouterInvExtra hp t pk z.2 ∧ z.2.1.2 = s.1.2 := by
  have hτ : z.2.1.2 = s.1.2 := by
    rcases snapshots_of_mem_support_byteRoutedImpl p hp t pk q s hs.1.1 hz with h | ⟨x, rfl, -⟩
    · exact h
    · exact absurd rfl (hq x)
  refine ⟨⟨preservesInv_routerInv p hp t pk (.inr q) s hs.1 z hz, fun x m hm => ?_⟩, hτ⟩
  rw [hτ] at hm
  exact hs.2 x m hm

/-- **The router with the extra queries keeps its invariant.** -/
theorem preservesInv_routerInvExtra (pk : ByteArray) :
    QueryImpl.PreservesInv (p.byteRoutedImpl hp t pk ∘ₛ withExtra p.byteExtra)
      (p.RouterInvExtra hp t pk) := by
  rintro (n | q) s hs z hz
  · simp only [QueryImpl.apply_compose, withExtra_apply, ParamSet.byteExtra, pure_bind] at hz
    rw [mem_support_routedImpl_run_inl _ _ n s (by simpa using hz)]
    exact hs
  simp only [QueryImpl.apply_compose, withExtra_apply] at hz
  rcases q with q | ⟨tag, x⟩
  · simp only [ParamSet.byteExtra, pure_bind] at hz
    exact (routerInvExtra_of_step p hp t pk (.inl q) (by simp) s hs (by simpa using hz)).1
  cases tag
  case chall1 =>
    -- The extra queries keep the snapshots and cache `iv`, `H0(iv)`, `H1(h)`; then a first
    -- `H9` query takes the mirror, which has them, as its snapshot.
    simp only [ParamSet.byteExtra, bind_assoc, pure_bind] at hz
    obtain ⟨y₁, s₁, h₁, hz⟩ := exists_of_mem_support_byteRoutedImpl_bind p hp t pk _ _ s hz
    obtain ⟨hs₁, -⟩ := routerInvExtra_of_step p hp t pk _ (by simp) s hs h₁
    obtain ⟨y₂, s₂, h₂, hz⟩ := exists_of_mem_support_byteRoutedImpl_bind p hp t pk _ _ s₁ hz
    obtain ⟨hs₂, -⟩ := routerInvExtra_of_step p hp t pk _ (by simp) s₁ hs₁ h₂
    obtain ⟨y₃, s₃, h₃, hz⟩ := exists_of_mem_support_byteRoutedImpl_bind p hp t pk _ _ s₂ hz
    obtain ⟨hs₃, -⟩ := routerInvExtra_of_step p hp t pk _ (by simp) s₂ hs₂ h₃
    have hz' : z ∈ support ((p.byteRoutedImpl hp t pk (.inr (.inr (.chall1, x)))).run s₃) := by
      simpa using hz
    have hm₁ := mem_support_routedImpl_run_inr_mirror _ _ _ s h₁
    have hm₂ := mem_support_routedImpl_run_inr_mirror _ _ _ s₁ h₂
    have hm₃ := mem_support_routedImpl_run_inr_mirror _ _ _ s₂ h₃
    simp only at hm₁ hm₂ hm₃
    refine ⟨preservesInv_routerInv p hp t pk _ s₃ hs₃.1 z hz', fun x' m hm => ?_⟩
    rcases snapshots_of_mem_support_byteRoutedImpl p hp t pk _ s₃ hs₃.1.1 hz' with
      hτ | ⟨x'', hq, hτ⟩
    · rw [hτ] at hm
      exact hs₃.2 x' m hm
    · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hq
      subst hq
      rw [hτ] at hm
      by_cases hx : x' = x
      · subst hx
        simp only [Function.update_self, Option.some.injEq] at hm
        subst hm
        have hiv : s₃.1.1.1 (.inr (.iv, (p.chall1Fields x').2.2.2.2 ++ (p.chall1Fields x').1)) =
            some y₁ := hm₃.2 _ _ (hm₂.2 _ _ hm₁.1)
        refine ⟨by simp [hiv], ?_, by simp [hm₃.1]⟩
        rw [p.cacheTagged_of_eq hiv]
        show (s₃.1.1.1 (.inl (.inl y₁.1))).isSome = true
        simp [hm₃.2 _ _ hm₂.1]
      · rw [Function.update_of_ne hx] at hm
        exact hs₃.2 x' m hm
  case iv =>
    simp only [ParamSet.byteExtra, pure_bind] at hz
    exact (routerInvExtra_of_step p hp t pk (.inr (.iv, x)) (by simp) s hs (by simpa using hz)).1
  case mu =>
    simp only [ParamSet.byteExtra, pure_bind] at hz
    exact (routerInvExtra_of_step p hp t pk (.inr (.mu, x)) (by simp) s hs (by simpa using hz)).1
  case chall2 =>
    simp only [ParamSet.byteExtra, pure_bind] at hz
    exact (routerInvExtra_of_step p hp t pk (.inr (.chall2, x)) (by simp) s hs
      (by simpa using hz)).1
  case chall3 =>
    simp only [ParamSet.byteExtra, pure_bind] at hz
    exact (routerInvExtra_of_step p hp t pk (.inr (.chall3, x)) (by simp) s hs
      (by simpa using hz)).1

end FAEST
