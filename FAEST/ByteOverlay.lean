/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteSimulator
public import Assay.RandomOracle.CacheCollision

/-!
# The simulator's game, reduced to the byte-level EUF-NMA experiment

The chosen-message game with the programming simulator `simSign` is bounded by the byte-level
EUF-NMA experiment of Assay's overlay forger, plus a collision among the `μ`, `chall_1` and
`chall_2` answers of the random oracle. The simulator programs `chall_3` only, at a point
`chall_2 ‖ …` whose `chall_2` answers `chall_1 ‖ …`, whose `chall_1` answers `μ ‖ …`, whose `μ`
answers `pk ‖ msg` for a signed message `msg`. A forgery whose verification asks a programmed
point has the same shape of chain, from its own message, which was never signed: the two chains
meet at the programmed point, so they collide somewhere below it.

## Main definitions

* `FAEST.ParamSet.ChainTo` — a chain of `μ`, `chall_1` and `chall_2` answers in a cache, from a
  message to the prefix of a `chall_3` input.
* `FAEST.ParamSet.chainGraph`, `FAEST.ParamSet.chainNode` — the `μ`, `chall_1` and `chall_2`
  queries and their answers' nodes.
* `FAEST.ParamSet.collisionCost` — the chance that a fresh answer hits a given node.

## Main statements

* `FAEST.ParamSet.nodeCollision_of_chainTo` — two chains from distinct messages to the same point
  collide.
* `FAEST.signerGame_progSigner_le_byteNma` — the game of any simulator that keeps the forger's
  invariant and asks at most three chain queries, reduced to byte-level EUF-NMA; for a core
  whose queries chain its message to its prefix (`ParamSet.CoreChains`), its simulator
  `signOfCore` keeps the invariant (`ParamSet.forgerInv_of_mem_support_signOfCore`).
* `FAEST.signerGame_simSign_le` — the same for the simulator `simSign`.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Assay.RandomOracle
open scoped ENNReal

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-! ## Chains of challenge answers -/

/-- **A chain in a cache, from `msg` to `x`**: `μ = H(pk ‖ msg)`, then a `chall_1` answer at an
input starting with `μ`, then a `chall_2` answer at an input starting with that `chall_1`, which
starts `x`. -/
def ParamSet.ChainTo (R : p.byteSpec.QueryCache) (pk msg x : ByteArray) : Prop :=
  ∃ (m : p.HashOut .mu) (c1 : p.HashOut .chall1) (c2 : p.HashOut .chall2)
    (x1 x2 r1 r2 r3 : ByteArray),
    R (.inr (.mu, p.pkIn pk ++ p.pkOut pk ++ msg)) = some m ∧
    R (.inr (.chall1, x1)) = some c1 ∧ x1 = m.1 ++ r1 ∧
    R (.inr (.chall2, x2)) = some c2 ∧ x2 = c1.1 ++ r2 ∧ x = c2.1 ++ r3

variable {p} in
/-- A chain stays in a larger cache. -/
theorem ParamSet.ChainTo.mono {R R' : p.byteSpec.QueryCache} (hR : R ≤ R') {pk msg x : ByteArray}
    (h : p.ChainTo R pk msg x) : p.ChainTo R' pk msg x := by
  obtain ⟨m, c1, c2, x1, x2, r1, r2, r3, h1, h2, e1, h3, e2, hx⟩ := h
  exact ⟨m, c1, c2, x1, x2, r1, r2, r3, hR h1, hR h2, e1, hR h3, e2, hx⟩

variable {p} in
/-- A chain to `x` is a chain to every extension of `x`. -/
theorem ParamSet.ChainTo.append {R : p.byteSpec.QueryCache} {pk msg x : ByteArray}
    (h : p.ChainTo R pk msg x) (y : ByteArray) : p.ChainTo R pk msg (x ++ y) := by
  obtain ⟨m, c1, c2, x1, x2, r1, r2, r3, h1, h2, e1, h3, e2, rfl⟩ := h
  exact ⟨m, c1, c2, x1, x2, r1, r2, r3 ++ y, h1, h2, e1, h3, e2, ByteArray.append_assoc⟩

/-- The `μ`, `chall_1` and `chall_2` queries. -/
def ParamSet.chainGraph (_p : ParamSet) : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool
  | .inr (.mu, _) => true
  | .inr (.chall1, _) => true
  | .inr (.chall2, _) => true
  | _ => false

/-- The node of an answer: its tag and its bytes. -/
def ParamSet.chainNode (p : ParamSet) :
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) → p.byteSpec.Range q →
      HashTag × ByteArray
  | .inr (tag, _), y => (tag, p.outBytes tag y)
  | .inl _, _ => (.iv, ByteArray.empty)

/-- **Two chains from distinct messages to the same point collide**: two distinct `μ`, `chall_1`
or `chall_2` inputs of the cache with equal answers. -/
theorem ParamSet.nodeCollision_of_chainTo {R : p.byteSpec.QueryCache} {pk m₁ m₂ x : ByteArray}
    (h₁ : p.ChainTo R pk m₁ x) (h₂ : p.ChainTo R pk m₂ x) (hne : m₁ ≠ m₂) :
    NodeCollision p.chainGraph p.chainNode R := by
  -- Peel the chains from the top: equal answers at distinct inputs collide, equal inputs give
  -- equal answers one level down.
  classical
  obtain ⟨m, c1, c2, x1, x2, r1, r2, r3, hm, hc1, rfl, hc2, rfl, rfl⟩ := h₁
  obtain ⟨m', c1', c2', x1', x2', r1', r2', r3', hm', hc1', rfl, hc2', rfl, hx⟩ := h₂
  obtain ⟨e2, -⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_left hx (by rw [c2.2, c2'.2])
  by_cases q2 : c1.1 ++ r2 = c1'.1 ++ r2'
  · obtain ⟨e1, -⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_left q2 (by rw [c1.2, c1'.2])
    by_cases q1 : m.1 ++ r1 = m'.1 ++ r1'
    · obtain ⟨e0, -⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_left q1 (by rw [m.2, m'.2])
      refine ⟨.inr (.mu, p.pkIn pk ++ p.pkOut pk ++ m₁), .inr (.mu, p.pkIn pk ++ p.pkOut pk ++ m₂),
        m, m', fun h => hne ?_, rfl, rfl, hm, hm', by simp [chainNode, outBytes, e0]⟩
      exact (Assay.Kat.Bytes.append_inj_of_size_eq_left (Prod.ext_iff.1 (Sum.inr.inj h)).2 rfl).2
    · exact ⟨.inr (.chall1, m.1 ++ r1), .inr (.chall1, m'.1 ++ r1'), c1, c1',
        fun h => q1 (Prod.ext_iff.1 (Sum.inr.inj h)).2, rfl, rfl, hc1, hc1',
        by simp [chainNode, outBytes, e1]⟩
  · exact ⟨.inr (.chall2, c1.1 ++ r2), .inr (.chall2, c1'.1 ++ r2'), c2, c2',
      fun h => q2 (Prod.ext_iff.1 (Sum.inr.inj h)).2, rfl, rfl, hc2, hc2',
      by simp [chainNode, outBytes, e2]⟩

/-! ## The simulator's queries, run by the forger -/

section Walk

variable {p}

/-- The forger's state: its overlay and table, and its random oracle's cache. -/
abbrev ParamSet.ForgerState (p : ParamSet) : Type :=
  OverlayState p.byteSpec p.randSpec × p.byteSpec.QueryCache

/-- The simulator's queries before programming, run by the forger. -/
noncomputable abbrev ParamSet.coreImpl (p : ParamSet) :
    QueryImpl (unifSpec + p.byteSpec) (StateT p.ForgerState ProbComp) :=
  overlaySimFlat ∘ₛ p.simEmbed

/-- A step of the simulator's queries leaves the forger's tables alone and only adds to its
cache. -/
theorem ParamSet.mem_support_coreImpl (q : (unifSpec + p.byteSpec).Domain) (s : p.ForgerState)
    {z} (hz : z ∈ support ((p.coreImpl q).run s)) : z.2.1 = s.1 ∧ s.2 ≤ z.2.2 := by
  rcases q with n | b
  · have hz' : z ∈ support ((overlaySimFlat (.inl (.inl n))).run s) := by
      simpa [ParamSet.simEmbed] using hz
    rw [mem_support_overlaySimFlat_unif n s hz']
    exact ⟨rfl, le_rfl⟩
  · have hz' : z ∈ support ((overlaySimFlat (.inl (.inr (.inl b)))).run s) := by
      simpa [ParamSet.simEmbed] using hz
    exact ⟨(mem_support_overlaySimFlat_hash b s hz').1, (mem_support_overlaySimFlat_hash b s hz').2.1⟩

/-- A hash query of the simulator is cached in the forger's cache read through its overlay. -/
theorem ParamSet.mem_support_coreImpl_inr (b : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (s : p.ForgerState) {z} (hz : z ∈ support ((p.coreImpl (.inr b)).run s)) :
    overlayCache s.1.1 z.2.2 b = some z.1 := by
  have hz' : z ∈ support ((overlaySimFlat (.inl (.inr (.inl b)))).run s) := by
    simpa [ParamSet.simEmbed] using hz
  exact (mem_support_overlaySimFlat_hash b s hz').2.2

/-- The simulator's queries leave the forger's tables alone and only add to its cache. -/
theorem ParamSet.mem_support_run_coreImpl {α : Type} (oa : OracleComp (unifSpec + p.byteSpec) α)
    (s : p.ForgerState) {z} (hz : z ∈ support ((simulateQ p.coreImpl oa).run s)) :
    z.2.1 = s.1 ∧ s.2 ≤ z.2.2 :=
  simulateQ_run_preservesInv p.coreImpl (fun s' => s'.1 = s.1 ∧ s.2 ≤ s'.2)
    (fun q s' hs' _y hy => ⟨(p.mem_support_coreImpl q s' hy).1.trans hs'.1,
      hs'.2.trans (p.mem_support_coreImpl q s' hy).2⟩) oa s ⟨rfl, le_rfl⟩ z hz

/-- One step of a run of the simulator's queries. -/
theorem ParamSet.exists_of_mem_support_core_bind {α β : Type}
    (oa : OracleComp (unifSpec + p.byteSpec) α) (k : α → OracleComp (unifSpec + p.byteSpec) β)
    (s : p.ForgerState) {z} (hz : z ∈ support ((simulateQ p.coreImpl (oa >>= k)).run s)) :
    ∃ a s₁, s₁.1 = s.1 ∧ s.2 ≤ s₁.2 ∧ z ∈ support ((simulateQ p.coreImpl (k a)).run s₁) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨a, s₁⟩, h₁, hz⟩ := hz
  exact ⟨a, s₁, (p.mem_support_run_coreImpl oa s h₁).1, (p.mem_support_run_coreImpl oa s h₁).2, hz⟩

/-- One hash query of a run of the simulator's queries, cached through the overlay. -/
theorem ParamSet.exists_of_mem_support_core_query_bind {β : Type}
    (b : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (k : p.byteSpec.Range b → OracleComp (unifSpec + p.byteSpec) β)
    (s : p.ForgerState) {z} (hz : z ∈ support ((simulateQ p.coreImpl (p.byteQuery b >>= k)).run s)) :
    ∃ y s₁, s₁.1 = s.1 ∧ s.2 ≤ s₁.2 ∧ overlayCache s.1.1 s₁.2 b = some y ∧
      z ∈ support ((simulateQ p.coreImpl (k y)).run s₁) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨y, s₁⟩, h₁, hz⟩ := hz
  have h₁' : (y, s₁) ∈ support ((p.coreImpl (.inr b)).run s) := by
    simpa [ParamSet.byteQuery] using h₁
  exact ⟨y, s₁, (p.mem_support_coreImpl _ s h₁').1, (p.mem_support_coreImpl _ s h₁').2,
    p.mem_support_coreImpl_inr b s h₁', hz⟩

/-- A cache read through an overlay with nothing at `b` holds the cache's answer. -/
theorem eq_some_of_overlayCache {O R : p.byteSpec.QueryCache} {b} {y : p.byteSpec.Range b}
    (h : overlayCache O R b = some y) (hO : O b = none) : R b = some y := by
  simpa [overlayCache_apply, hO] using h

/-- An overlay holding only `chall_3` inputs. -/
def ParamSet.OnlyChall3 (O : p.byteSpec.QueryCache) : Prop :=
  ∀ b, O b ≠ none → ∃ x, b = .inr (.chall3, x)

/-- **The simulator's queries chain its message to the prefix it programs**: run by the forger
with an overlay of `chall_3` inputs only, they leave the tables alone, add to the cache, and the
prefix `pre3` they return has a chain from `msg` in the final cache. -/
theorem ParamSet.chainTo_of_mem_support_simCore (pk msg : ByteArray) (s : p.ForgerState)
    (hO : p.OnlyChall3 s.1.1) {z}
    (hz : z ∈ support ((simulateQ p.coreImpl (p.simCore hash5 t pk msg)).run s)) :
    z.2.1 = s.1 ∧ s.2 ≤ z.2.2 ∧
      ∀ pre3 drawn, z.1.2 = some (pre3, drawn) → p.ChainTo z.2.2 pk msg pre3 := by
  have hgrow := p.mem_support_run_coreImpl _ s hz
  refine ⟨hgrow.1, hgrow.2, fun pre3 drawn hr => ?_⟩
  -- Walk the queries; only `μ`, `chall_1` and `chall_2` matter, the rest only add to the cache.
  unfold ParamSet.simCore at hz
  dsimp only at hz
  have hOnone : ∀ tag x, tag ≠ .chall3 → s.1.1 (.inr (tag, x)) = none := by
    intro tag x htag
    by_contra h
    obtain ⟨x', hx'⟩ := hO _ h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hx'
    exact htag hx'.1
  obtain ⟨mu, s₁, e₁, -, hmu, hz⟩ := p.exists_of_mem_support_core_query_bind _ _ s hz
  obtain ⟨h3v, s₂, e₂, l₂, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₁ hz
  obtain ⟨iv, s₃, e₃, l₃, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₂ hz
  obtain ⟨bavc, s₄, e₄, l₄, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₃ hz
  obtain ⟨grind, s₅, e₅, l₅, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₄ hz
  rcases hg : grind.1 with _ | ⟨decom, chall3, ctr⟩
  · simp only [hg, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    simp [hz] at hr
  simp only [hg] at hz
  obtain ⟨c, s₆, e₆, l₆, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₅ hz
  obtain ⟨cMult, s₇, e₇, l₇, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₆ hz
  obtain ⟨uTilde, s₈, e₈, l₈, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₇ hz
  obtain ⟨d, s₉, e₉, l₉, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₈ hz
  obtain ⟨a1toi, s₁₀, e₁₀, l₁₀, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₉ hz
  obtain ⟨uhash, s₁₁, e₁₁, l₁₁, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₁₀ hz
  rcases hk : p.bavcKeys decom (p.decodeChallenge chall3) iv.1 with _ | keys
  · simp only [hk, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    simp [hz] at hr
  simp only [hk] at hz
  obtain ⟨ys, s₁₂, e₁₂, l₁₂, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₁₁ hz
  obtain ⟨h, s₁₃, e₁₃, l₁₃, hz⟩ := p.exists_of_mem_support_core_bind _ _ s₁₂ hz
  obtain ⟨ch1, s₁₄, e₁₄, l₁₄, hch1, hz⟩ := p.exists_of_mem_support_core_query_bind _ _ s₁₃ hz
  obtain ⟨ch2, s₁₅, e₁₅, l₁₅, hch2, hz⟩ := p.exists_of_mem_support_core_query_bind _ _ s₁₄ hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -⟩ := hr
  -- The tables never changed, so the three answers are the cache's.
  have E₁₃ : s₁₃.1 = s.1 := by
    rw [e₁₃, e₁₂, e₁₁, e₁₀, e₉, e₈, e₇, e₆, e₅, e₄, e₃, e₂, e₁]
  have E₁₄ : s₁₄.1 = s.1 := by rw [e₁₄, E₁₃]
  have hR₁ := eq_some_of_overlayCache hmu (hOnone _ _ (by decide))
  rw [E₁₃] at hch1
  rw [E₁₄] at hch2
  have hR₁₄ := eq_some_of_overlayCache hch1 (hOnone _ _ (by decide))
  have hR₁₅ := eq_some_of_overlayCache hch2 (hOnone _ _ (by decide))
  have L₁ : s₁.2 ≤ s₁₅.2 := l₂.trans <| l₃.trans <| l₄.trans <| l₅.trans <| l₆.trans <| l₇.trans <|
    l₈.trans <| l₉.trans <| l₁₀.trans <| l₁₁.trans <| l₁₂.trans <| l₁₃.trans <| l₁₄.trans l₁₅
  refine ⟨mu, ch1, ch2, _, _, ?r1, ?r2, ?r3, L₁ hR₁, l₁₅ hR₁₄, ?e1, hR₁₅, ?e2, ?e3⟩
  case e1 => simp only [ByteArray.append_assoc]; rfl
  case e2 => simp only [ByteArray.append_assoc]; rfl
  case e3 => simp only [ByteArray.append_assoc]; rfl

/-- **A core whose queries chain its message to the prefix it programs**: run by the forger with
an overlay of `chall_3` inputs only, every prefix `pre3` it returns has a chain from `msg` in the
final cache. -/
def ParamSet.CoreChains (pk msg : ByteArray)
    (core : OracleComp (unifSpec + p.byteSpec)
      (ByteArray × Option (ByteArray × List p.RawChallenge))) : Prop :=
  ∀ s : p.ForgerState, p.OnlyChall3 s.1.1 → ∀ z ∈ support ((simulateQ p.coreImpl core).run s),
    ∀ pre3 drawn, z.1.2 = some (pre3, drawn) → p.ChainTo z.2.2 pk msg pre3

/-- The simulator's core chains its message to the prefix it programs. -/
theorem ParamSet.coreChains_simCore (pk msg : ByteArray) :
    p.CoreChains pk msg (p.simCore hash5 t pk msg) :=
  fun s hO _ hz => (p.chainTo_of_mem_support_simCore hash5 t pk msg s hO hz).2.2

/-- **Programming the drawn challenges**, run by the forger: it writes only to the overlay, at
`pre3 ‖ ctr` inputs of `chall_3`. -/
theorem ParamSet.mem_support_programGrind (pre3 : ByteArray) :
    ∀ (drawn : List p.RawChallenge) (ctr : ℕ) (st : p.ForgerState) {z},
      z ∈ support ((simulateQ overlaySimFlat (p.programGrind pre3 ctr drawn)).run st) →
      z.2.2 = st.2 ∧ ∀ b, z.2.1.1 b ≠ none →
        st.1.1 b ≠ none ∨ ∃ n, b = .inr (.chall3, pre3 ++ u32le n)
  | [], ctr, st, z, hz => by
    simp only [ParamSet.programGrind, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun b hb => .inl hb⟩
  | u :: us, ctr, st, z, hz => by
    simp only [ParamSet.programGrind] at hz
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨_, st₁⟩, h₁, hz⟩ := hz
    erw [simulateQ_spec_query] at h₁
    have e₁ := mem_support_overlaySimFlat_prog _ st h₁
    simp only at e₁
    obtain ⟨e₂, h₂⟩ := ParamSet.mem_support_programGrind pre3 us (ctr + 1) st₁ hz
    refine ⟨by rw [e₂, e₁], fun b hb => ?_⟩
    rcases h₂ b hb with hb | hb
    · rw [e₁] at hb
      by_cases hbq : b = .inr (.chall3, pre3 ++ u32le ctr)
      · exact .inr ⟨ctr, hbq⟩
      · simp only at hb
        rw [QueryCache.cacheQuery_of_ne _ _ hbq] at hb
        exact .inl hb
    · exact .inr hb

/-- **The forger's invariant**: each input of its overlay is a `chall_3` input with a chain from a
signed message in its random oracle's cache. -/
def ParamSet.ForgerInv (pk : ByteArray) (O : p.byteSpec.QueryCache)
    (log : QueryLog (ByteArray →ₒ ByteArray)) (R : p.byteSpec.QueryCache) : Prop :=
  ∀ b, O b ≠ none → ∃ x, b = .inr (.chall3, x) ∧ ∃ msg ∈ log.map (·.1), p.ChainTo R pk msg x

/-- **A signing query of a chaining core's simulator keeps the forger's invariant.** -/
theorem ParamSet.forgerInv_of_mem_support_signOfCore (pk msg : ByteArray)
    (core : OracleComp (unifSpec + p.byteSpec)
      (ByteArray × Option (ByteArray × List p.RawChallenge)))
    (hcore : p.CoreChains pk msg core) (s : OverlayState p.byteSpec p.randSpec)
    (log : QueryLog (ByteArray →ₒ ByteArray)) (R : p.byteSpec.QueryCache)
    (hinv : p.ForgerInv pk s.1 log R) {z : ByteArray × p.ForgerState}
    (hz : z ∈ support ((simulateQ overlaySimFlat (p.signOfCore core)).run (s, R))) :
    p.ForgerInv pk z.2.1.1 (log ++ [⟨msg, z.1⟩]) z.2.2 := by
  have hO : p.OnlyChall3 s.1 := fun b hb => by
    obtain ⟨x, hx, -⟩ := hinv b hb
    exact ⟨x, hx⟩
  unfold ParamSet.signOfCore at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨r, st₁⟩, h₁, hz⟩ := hz
  rw [← QueryImpl.simulateQ_compose] at h₁
  obtain ⟨e₁, l₁⟩ := p.mem_support_run_coreImpl _ (s, R) h₁
  have hchain := hcore (s, R) hO _ h₁
  simp only at e₁ l₁ hchain
  have hlog : ∀ m ∈ log.map (·.1),
      m ∈ (log ++ [⟨msg, z.1⟩] : QueryLog (ByteArray →ₒ ByteArray)).map (·.1) := fun m hm => by
    simp only [List.map_append, List.mem_append]
    exact .inl hm
  rcases hr : r.2 with _ | ⟨pre3, drawn⟩
  · simp only [hr, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    intro b hb
    rw [e₁] at hb
    obtain ⟨x, hx, m, hm, hc⟩ := hinv b hb
    exact ⟨x, hx, m, hlog m hm, hc.mono l₁⟩
  · simp only [hr] at hz
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨_, st₂⟩, h₂, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨e₂, h₂⟩ := p.mem_support_programGrind pre3 drawn 0 st₁ h₂
    intro b hb
    rcases h₂ b hb with hb | ⟨n, rfl⟩
    · rw [e₁] at hb
      obtain ⟨x, hx, m, hm, hc⟩ := hinv b hb
      exact ⟨x, hx, m, hlog m hm, (hc.mono l₁).mono (le_of_eq (by rw [e₂]))⟩
    · refine ⟨_, rfl, msg, by simp, ?_⟩
      rw [e₂]
      exact (hchain pre3 drawn hr).append _

/-- **A signing query keeps the forger's invariant.** -/
theorem ParamSet.forgerInv_of_mem_support_simSign (pk msg : ByteArray)
    (s : OverlayState p.byteSpec p.randSpec)
    (log : QueryLog (ByteArray →ₒ ByteArray)) (R : p.byteSpec.QueryCache)
    (hinv : p.ForgerInv pk s.1 log R) {z : ByteArray × p.ForgerState}
    (hz : z ∈ support ((simulateQ overlaySimFlat (p.simSign hash5 t pk msg)).run (s, R))) :
    p.ForgerInv pk z.2.1.1 (log ++ [⟨msg, z.1⟩]) z.2.2 :=
  p.forgerInv_of_mem_support_signOfCore pk msg _ (p.coreChains_simCore hash5 t pk msg) s log R
    hinv hz

end Walk

/-! ## The judge's walk -/

section Judge

variable {p}

/-- The `chall_3` queries. -/
def isChall3 : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool
  | .inr (.chall3, _) => true
  | _ => false

/-- A hash query, then a computation making at most `m` queries selected by `g`. -/
theorem isQueryBoundP_graph_byteQuery_bind (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool)
    {α : Type} (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (k : p.byteSpec.Range q → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ y, IsQueryBoundP (k y) (fun t => Sum.elim (fun _ => false) g t = true) m) :
    IsQueryBoundP (p.byteQuery q >>= k) (fun t => Sum.elim (fun _ => false) g t = true)
      (m + if g q then 1 else 0) := by
  rw [ParamSet.byteQuery, isQueryBoundP_query_bind_iff]
  by_cases hq : g q = true <;> simp [hq, h]

/-- The `H1` queries over a list ask nothing selected by `g`, if `g` selects no `H0` or `H1`
query. -/
theorem isQueryBoundP_graph_mapM_bind (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool)
    (hg : ∀ x, g (.inl x) = false) {α β : Type} (f : β → ByteArray) :
    ∀ (l : List β) (k : List p.H1Value → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ},
      (∀ ys, IsQueryBoundP (k ys) (fun t => Sum.elim (fun _ => false) g t = true) m) →
        IsQueryBoundP ((l.mapM fun i => p.byteQuery (.inl (.inr (f i)))) >>= k)
          (fun t => Sum.elim (fun _ => false) g t = true) m
  | [], k, m, h => by simpa using h []
  | a :: l, k, m, h => by
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    simpa [hg] using isQueryBoundP_graph_byteQuery_bind g (m := m) (.inl (.inr (f a))) _
      fun y => isQueryBoundP_graph_mapM_bind g hg f l _ fun ys => h (y :: ys)

variable (p) in
/-- **The verifier asks `chall_3` at most once.** -/
theorem isQueryBoundP_chall3_verifyQ (pk msg sig : ByteArray) :
    IsQueryBoundP (p.verifyQ hash5 t pk msg sig) (fun t => Sum.elim (fun _ => false) isChall3 t =
        true)
      1 := by
  unfold ParamSet.verifyQ
  dsimp only
  split
  · trivial
  refine (isQueryBoundP_graph_byteQuery_bind isChall3 (m := 1) _ _ fun mu =>
    (isQueryBoundP_graph_byteQuery_bind isChall3 (m := 1) _ _ fun iv =>
      (isQueryBoundP_graph_byteQuery_bind isChall3 (m := 1) _ _ fun uh => ?_).mono
        (by simp [isChall3])).mono (by simp [isChall3])).mono (by simp [isChall3])
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_graph_mapM_bind isChall3 (fun _ => rfl) _ _ _ fun ys => ?_
    refine (isQueryBoundP_graph_byteQuery_bind isChall3 (m := 1) _ _ fun h => ?_).mono
      (by simp [isChall3])
    refine (isQueryBoundP_graph_byteQuery_bind isChall3 (m := 1) _ _ fun c1 => ?_).mono
      (by simp [isChall3])
    refine (isQueryBoundP_graph_byteQuery_bind isChall3 (m := 1) _ _ fun c2 => ?_).mono
      (by simp [isChall3])
    exact (isQueryBoundP_graph_byteQuery_bind isChall3 (m := 0) _ _ fun c3 =>
      isQueryBoundP_pure _ _ _).mono (by simp [isChall3])

/-- **An accepting verification against a caching handler asks a `chall_3` input with a chain
from the message**, in the end cache. -/
theorem chainTo_of_mem_support_verifyQ {σ : Type}
    {impl : QueryImpl (unifSpec + p.byteSpec) (StateT σ ProbComp)}
    {cacheOf : σ → p.byteSpec.QueryCache} (himpl : Caches impl cacheOf) (pk msg sig : ByteArray)
    (s₀ : σ) {z : Bool × σ} (hz : z ∈ support ((simulateQ impl (p.verifyQ hash5 t pk msg sig)).run
        s₀))
    (htrue : z.1 = true) :
    ∃ x3, cacheOf z.2 (.inr (.chall3, x3)) ≠ none ∧ p.ChainTo (cacheOf z.2) pk msg x3 := by
  -- Walk the queries as `verifyWith_of_mem_support_verifyQ` does, keeping the chain's answers.
  classical
  unfold ParamSet.verifyQ at hz
  by_cases hchk : pk.size ≠ p.pkBytes ∨ sig.size ≠ p.sigBytes ∨
      p.grindOk (p.sigFields sig).chall3 = false
  · simp only [hchk, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz] at htrue
  simp only [hchk, ↓reduceIte] at hz
  obtain ⟨mu, s₁, hmu, hc₁, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨iv, s₂, -, hc₂, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨uh, s₃, -, hc₃, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  rcases hk : p.bavcKeys (p.sigFields sig).decom (p.decodeChallenge (p.sigFields sig).chall3)
    iv.1 with _ | keys
  · simp only [hk, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz] at htrue
  simp only [hk] at hz
  obtain ⟨ys, s₄, -, hc₄, hz⟩ := exists_of_mem_support_mapM_byteQuery himpl _ _ _ _ hz
  obtain ⟨h, s₅, -, hc₅, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨ch1, s₆, hch1, hc₆, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨ch2, s₇, hch2, hc₇, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨ch3, s₈, hch3, hc₈, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have m₇ : ∀ q y, cacheOf s₇ q = some y → cacheOf s₈ q = some y := hc₈
  have m₆ : ∀ q y, cacheOf s₆ q = some y → cacheOf s₈ q = some y := fun q y h => m₇ _ _ (hc₇ _ _ h)
  have m₁ : ∀ q y, cacheOf s₁ q = some y → cacheOf s₈ q = some y := fun q y h =>
    m₆ _ _ (hc₆ _ _ (hc₅ _ _ (hc₄ _ _ (hc₃ _ _ (hc₂ _ _ h)))))
  refine ⟨_, ne_of_eq_of_ne hch3 (Option.some_ne_none _), mu, ch1, ch2, _, _, ?r1, ?r2, ?r3,
    m₁ _ _ hmu, m₆ _ _ hch1, ?e1,
    m₇ _ _ hch2, ?e2, ?e3⟩
  case e1 => simp only [ByteArray.append_assoc]; rfl
  case e2 => simp only [ByteArray.append_assoc]; rfl
  case e3 => simp only [ByteArray.append_assoc]; rfl

/-- A chain whose answers below `chall_3` are in a second cache is a chain there. -/
theorem ParamSet.ChainTo.of_agree {T R : p.byteSpec.QueryCache}
    (hTR : ∀ tag x (y : p.HashOut tag), tag ≠ .chall3 → T (.inr (tag, x)) = some y →
      R (.inr (tag, x)) = some y) {pk msg x : ByteArray}
    (h : p.ChainTo T pk msg x) : p.ChainTo R pk msg x := by
  obtain ⟨m, c1, c2, x1, x2, r1, r2, r3, h1, h2, e1, h3, e2, hx⟩ := h
  exact ⟨m, c1, c2, x1, x2, r1, r2, r3, hTR _ _ _ (by decide) h1, hTR _ _ _ (by decide) h2, e1,
    hTR _ _ _ (by decide) h3, e2, hx⟩

variable (p) in
/-- The judge against an overlay caches its answers in its record. -/
theorem caches_touchFlat (O : p.byteSpec.QueryCache) :
    Caches (touchFlat O) (fun st : p.byteSpec.QueryCache × p.byteSpec.QueryCache => st.1) := by
  intro q st z hz
  obtain ⟨h1, h2, -, -⟩ := mem_support_touchFlat_hash O q st hz
  exact ⟨h1, fun _ _ h => h2 h⟩

/-- The judge's record stays below the cache read through the overlay, and the cache only
grows. -/
theorem le_of_mem_support_run_touchFlat (O R : p.byteSpec.QueryCache) {β : Type}
    (oa : OracleComp (unifSpec + p.byteSpec) β) {z}
    (hz : z ∈ support ((simulateQ (touchFlat O) oa).run (∅, R))) :
    z.2.1 ≤ overlayCache O z.2.2 ∧ R ≤ z.2.2 := by
  refine simulateQ_run_preservesInv (touchFlat O)
    (fun st => st.1 ≤ overlayCache O st.2 ∧ R ≤ st.2) ?_ oa (∅, R)
    ⟨fun _ _ h => by simp at h, le_rfl⟩ z hz
  rintro (n | q) st ⟨h1, h2⟩ y hy
  · rw [mem_support_touchFlat_unif O n st hy]
    exact ⟨h1, h2⟩
  · exact ⟨le_of_mem_support_touchFlat O _ st.1 st.2 h1 hy,
      h2.trans (mem_support_touchFlat_hash O q st hy).2.2.2⟩

/-- The judge's record holds at most one `chall_3` input, if the judge asks at most one. -/
theorem encard_chall3_le_of_mem_support_touchFlat (O R : p.byteSpec.QueryCache) {β : Type}
    (oa : OracleComp (unifSpec + p.byteSpec) β)
    (hoa : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) isChall3 t = true) 1) {z}
    (hz : z ∈ support ((simulateQ (touchFlat O) oa).run (∅, R))) :
    ({b | z.2.1 b ≠ none ∧ isChall3 b = true} : Set _).encard ≤ 1 := by
  have := hoa.resource_le_add_of_mem_support_run_simulateQ
    (fun st : p.byteSpec.QueryCache × p.byteSpec.QueryCache =>
      ({b | st.1 b ≠ none ∧ isChall3 b = true} : Set _).encard) (fun q st w hw => ?_) hz
  · simpa using this
  rcases q with n | q
  · rw [mem_support_touchFlat_unif O n st hw]
    simp
  · obtain ⟨-, -, hoff, -⟩ := mem_support_touchFlat_hash O q st hw
    have hsub : {b | w.2.1 b ≠ none ∧ isChall3 b = true} ⊆
        insert q {b | st.1 b ≠ none ∧ isChall3 b = true} := by
      intro b ⟨hb, hc⟩
      by_cases hbq : b = q
      · exact .inl hbq
      · exact .inr ⟨by rwa [← hoff b hbq], hc⟩
    by_cases hq : isChall3 q = true
    · simp only [Sum.elim_inr, hq, ↓reduceIte]
      exact (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)
    · simp only [Sum.elim_inr, hq, Bool.false_eq_true, ↓reduceIte, add_zero]
      refine Set.encard_le_encard fun b ⟨hb, hc⟩ => ⟨?_, hc⟩
      have hbq : b ≠ q := fun h => hq (h ▸ hc)
      rwa [hoff b hbq] at hb

variable (p) in
/-- **The bad event is a collision**: if the judge, against the forger's overlay, accepts after
asking a programmed input, two distinct `μ`, `chall_1` or `chall_2` inputs of the random oracle's
cache have equal answers. -/
theorem nodeCollision_of_mem_support_overlayJudged (pk : ByteArray)
    (sim : ByteArray → OracleComp p.simSpec ByteArray)
    (hsim : ∀ msg s log R (z : ByteArray × p.ForgerState), p.ForgerInv pk s.1 log R →
      z ∈ support ((simulateQ overlaySimFlat (sim msg)).run (s, R)) →
        p.ForgerInv pk z.2.1.1 (log ++ [⟨msg, z.1⟩]) z.2.2)
    (main : OracleComp ((unifSpec + (p.byteSpec + p.randSpec)) +
      (ByteArray →ₒ ByteArray)) (ByteArray × ByteArray))
    {z} (hz : z ∈ support ((simulateQ p.byteSpec.romImpl (overlayJudged sim main
      (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk))).run ∅))
    (hbad : z.1.1.1 = true ∧ ∃ b, z.1.1.2 b ≠ none ∧ z.1.2.1.1 b ≠ none) :
    NodeCollision p.chainGraph p.chainNode z.2 := by
  -- The forger's overlay holds only `chall_3` points chained from signed messages; the judge's
  -- record holds one `chall_3` point, chained from the forged message. Both chains reach the same
  -- point from distinct messages.
  classical
  rw [run_overlayJudged, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hinv : p.ForgerInv pk y.1.2.1.1 y.1.2.2 y.2 :=
    inv_of_mem_support_overlayForger _ _ (p.ForgerInv pk) (fun _ hb => absurd (by simp) hb)
      (fun _ _ _ _ h hR b hb => by
        obtain ⟨x, hx, m, hm, hc⟩ := h b hb
        exact ⟨x, hx, m, hm, hc.mono hR⟩)
      (fun msg s log R z hI hz => hsim msg s log R z hI hz) hy
  set O := y.1.2.1.1
  unfold forgeryJudge at hw
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
  obtain ⟨v, hv, hw⟩ := hw
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  obtain ⟨hacc, b, hbT, hbO⟩ := hbad
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hacc hbT
  obtain ⟨hfresh, hver⟩ := hacc
  obtain ⟨x3, hx3, hchain⟩ := chainTo_of_mem_support_verifyQ hash5 t (caches_touchFlat p O) _ _ _ _
      hv hver
  have hcount := encard_chall3_le_of_mem_support_touchFlat O y.2 _
    (isQueryBoundP_chall3_verifyQ p hash5 t pk y.1.1.1 y.1.1.2) hv
  obtain ⟨hTO, hRR⟩ := le_of_mem_support_run_touchFlat O y.2 _ hv
  obtain ⟨x, rfl, msg', hmsg', hc'⟩ := hinv b hbO
  have hx : x = x3 := by
    have := Set.encard_le_one_iff.1 hcount _ _ (show _ ∈ {b | _ ∧ _} from ⟨hbT, rfl⟩)
      (show _ ∈ {b | _ ∧ _} from ⟨hx3, rfl⟩)
    exact (Prod.ext_iff.1 (Sum.inr.inj this)).2
  subst hx
  refine p.nodeCollision_of_chainTo (hc'.mono hRR) (hchain.of_agree fun tag x' u htag hu => ?_)
    fun h => ?_
  · have hO : O (.inr (tag, x')) = none := by
      by_contra hne
      obtain ⟨_, he, -⟩ := hinv _ hne
      exact htag (Prod.ext_iff.1 (Sum.inr.inj he)).1
    have := hTO hu
    simpa [hO] using this
  · subst h
    have := @QueryLog.wasQueried_eq_decide_mem_map_fst _ _ (fun a b => Classical.propDecidable _)
      y.1.2.2 y.1.1.1
    rw [this, decide_eq_false_iff_not] at hfresh
    exact hfresh hmsg'

end Judge

/-! ## Counting the chain queries -/

section ChainCount

variable {p}

/-- A probabilistic computation, then a computation making at most `m` hash queries selected by
`g`. -/
theorem isQueryBoundP_graph_liftM_bind (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool)
    {α β : Type} (oa : ProbComp β) (k : β → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ y, IsQueryBoundP (k y) (fun t => Sum.elim (fun _ => false) g t = true) m) :
    IsQueryBoundP ((liftM oa : OracleComp (unifSpec + p.byteSpec) β) >>= k)
      (fun t => Sum.elim (fun _ => false) g t = true) m := by
  refine (isQueryBoundP_bind (((isQueryBoundP_liftM_isRight (hs := p.byteSpec) oa)).of_imp
    fun t ht => ?_) fun y _ => h y).mono (by simp)
  rcases t with n | q
  · simp at ht
  · rfl

/-- The commitment's queries ask nothing selected by `g`, if `g` selects no `H0` or `H1`
query. -/
theorem isQueryBoundP_graph_bavcCommitBy_bind
    (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool) (hg : ∀ x, g (.inl x) = false)
    {α : Type} (rootKey iv : ByteArray) (k : Bavc → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ b, IsQueryBoundP (k b) (fun t => Sum.elim (fun _ => false) g t = true) m) :
    IsQueryBoundP (p.bavcCommitBy p.byteQuery rootKey iv >>= k)
      (fun t => Sum.elim (fun _ => false) g t = true) m := by
  unfold ParamSet.bavcCommitBy
  have rest : ∀ uhash : ByteArray, IsQueryBoundP ((do
      let ys ← ((List.range p.tau).map (p.commitLeaves (p.ggmNodes rootKey iv) iv uhash)).mapM
        fun l => p.byteQuery (.inl (.inr (concatComs l)))
      let h ← p.byteQuery (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
      pure ⟨p.ggmNodes rootKey iv,
        (((List.range p.tau).map (p.commitLeaves (p.ggmNodes rootKey iv) iv uhash)).flatMap
          fun l => l.map Prod.fst).toArray,
        (((List.range p.tau).map (p.commitLeaves (p.ggmNodes rootKey iv) iv uhash)).flatMap
          fun l => l.map Prod.snd).toArray, h.1⟩) >>= k)
      (fun t => Sum.elim (fun _ => false) g t = true) m := fun uhash => by
    simp only [bind_assoc]
    refine isQueryBoundP_graph_mapM_bind g hg _ _ _ fun ys => ?_
    refine (isQueryBoundP_graph_byteQuery_bind g (m := m) _ _ fun y => ?_).mono (by simp [hg])
    simpa using h _
  by_cases hem : p.em = true
  · simpa [hem, bind_assoc] using rest ByteArray.empty
  · simp only [hem, Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left]
    refine (isQueryBoundP_graph_byteQuery_bind g (m := m) _ _ fun y => ?_).mono (by simp [hg])
    simpa [bind_assoc] using rest y.1

variable (p) in
/-- **The verifier asks at most three chain queries**: `μ`, `chall_1` and `chall_2`. -/
theorem isQueryBoundP_chainGraph_verifyQ (pk msg sig : ByteArray) :
    IsQueryBoundP (p.verifyQ hash5 t pk msg sig)
      (fun t => Sum.elim (fun _ => false) p.chainGraph t = true) 3 := by
  unfold ParamSet.verifyQ
  dsimp only
  split
  · trivial
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun mu =>
    (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun iv =>
      (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun uh => ?_).mono
        (by simp [ParamSet.chainGraph])).mono (by simp [ParamSet.chainGraph])).mono
          (by simp [ParamSet.chainGraph])
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_graph_mapM_bind p.chainGraph (fun _ => rfl) _ _ _ fun ys => ?_
    refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun h => ?_).mono
      (by simp [ParamSet.chainGraph])
    refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 1) _ _ fun c1 => ?_).mono
      (by simp [ParamSet.chainGraph])
    refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 0) _ _ fun c2 => ?_).mono
      (by simp [ParamSet.chainGraph])
    exact (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 0) _ _ fun c3 =>
      isQueryBoundP_pure _ _ _).mono (by simp [ParamSet.chainGraph])

variable (p) in
/-- **The simulator's core asks at most three chain queries**: `μ`, `chall_1` and `chall_2`. -/
theorem isQueryBoundP_chainGraph_simCore (pk msg : ByteArray) :
    IsQueryBoundP (p.simCore hash5 t pk msg)
      (fun t => Sum.elim (fun _ => false) p.chainGraph t = true) 3 := by
  have hg : ∀ x, p.chainGraph (.inl x) = false := fun _ => rfl
  unfold ParamSet.simCore
  dsimp only
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun mu => ?_).mono
    (by simp [ParamSet.chainGraph])
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun h3v => ?_
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun iv => ?_).mono
    (by simp [ParamSet.chainGraph])
  refine isQueryBoundP_graph_bavcCommitBy_bind p.chainGraph hg _ _ _ fun bavc => ?_
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun grind => ?_
  split
  · exact isQueryBoundP_pure _ _ _
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun c => ?_
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun cMult => ?_
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun uTilde => ?_
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun d => ?_
  refine isQueryBoundP_graph_liftM_bind p.chainGraph _ _ fun a1toi => ?_
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun uhash => ?_).mono
    (by simp [ParamSet.chainGraph])
  split
  · exact isQueryBoundP_pure _ _ _
  refine isQueryBoundP_graph_mapM_bind p.chainGraph hg _ _ _ fun ys => ?_
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 2) _ _ fun h => ?_).mono
    (by simp [ParamSet.chainGraph])
  refine (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 1) _ _ fun ch1 => ?_).mono
    (by simp [ParamSet.chainGraph])
  exact (isQueryBoundP_graph_byteQuery_bind p.chainGraph (m := 0) _ _ fun ch2 =>
    isQueryBoundP_pure _ _ _).mono (by simp [ParamSet.chainGraph])

/-- Programming asks no hash query. -/
theorem isQueryBoundP_programGrind (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool)
    (pre3 : ByteArray) :
    ∀ (ctr : ℕ) (us : List p.RawChallenge),
      IsQueryBoundP (p.programGrind pre3 ctr us)
        (fun t => simGraphQuery g t = true) 0
  | _, [] => trivial
  | ctr, u :: us => by
    rw [ParamSet.programGrind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := p.simSpec) _ _ 0).2 fun h => by simp [simGraphQuery] at h)
      fun _ => isQueryBoundP_programGrind g pre3 (ctr + 1) us

variable (p) in
/-- **A core's simulator asks the core's hash queries of the verifier's oracles**, among those
in a graph `g`: programming asks none. -/
theorem isQueryBoundP_signOfCore (g : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) → Bool)
    (core : OracleComp (unifSpec + p.byteSpec)
      (ByteArray × Option (ByteArray × List p.RawChallenge))) {n : ℕ}
    (h : IsQueryBoundP core (fun t => Sum.elim (fun _ => false) g t = true) n) :
    IsQueryBoundP (p.signOfCore core) (fun t => simGraphQuery g t = true) n := by
  unfold ParamSet.signOfCore
  refine (isQueryBoundP_bind (h.simulateQ_of_step (fun q hq => ?_) fun q hq => ?_) fun r _ =>
    (?_ : IsQueryBoundP _ _ 0)).mono (by simp)
  · rcases q with n | q
    · simp at hq
    · exact (isQueryBoundP_query_iff (spec := p.simSpec) _ _ 1).2 fun _ => Nat.one_pos
  · rcases q with n | q
    · exact (isQueryBoundP_query_iff (spec := p.simSpec) _ _ 0).2 fun h => by
        simp [simGraphQuery, hashGraphQuery] at h
    · exact (isQueryBoundP_query_iff (spec := p.simSpec) _ _ 0).2 fun h => (hq (by
        simpa [simGraphQuery, hashGraphQuery] using h)).elim
  · split
    · trivial
    · exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_programGrind _ _ _ _) fun _ => trivial

variable (p) in
/-- **The signing simulator asks at most three chain queries.** -/
theorem isQueryBoundP_chainGraph_simSign (pk msg : ByteArray) :
    IsQueryBoundP (p.simSign hash5 t pk msg) (fun t => simGraphQuery p.chainGraph t = true) 3 :=
  isQueryBoundP_signOfCore p _ _ (isQueryBoundP_chainGraph_simCore p hash5 t pk msg)

/-- The `H1` queries over a list: one hash query per entry. -/
theorem isQueryBoundP_all_mapM_bind {α β : Type} (f : β → ByteArray) :
    ∀ (l : List β) (k : List p.H1Value → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ},
      (∀ ys, IsQueryBoundP (k ys) (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true)
        m) →
        IsQueryBoundP ((l.mapM fun i => p.byteQuery (.inl (.inr (f i)))) >>= k)
          (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (m + l.length)
  | [], k, m, h => by simpa using h []
  | a :: l, k, m, h => by
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    refine (isQueryBoundP_graph_byteQuery_bind (fun _ => true) (m := m + l.length)
      (.inl (.inr (f a))) _ fun y => isQueryBoundP_all_mapM_bind f l _ fun ys => h (y :: ys)).mono
        (by simp only [List.length_cons, ite_true]; omega)

/-- The commitment asks at most `τ + 2` hash queries. -/
theorem isQueryBoundP_all_bavcCommitBy_bind {α : Type} (rootKey iv : ByteArray)
    (k : Bavc → OracleComp (unifSpec + p.byteSpec) α) {m : ℕ}
    (h : ∀ b, IsQueryBoundP (k b) (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true)
      m) :
    IsQueryBoundP (p.bavcCommitBy p.byteQuery rootKey iv >>= k)
      (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (m + (p.tau + 2)) := by
  unfold ParamSet.bavcCommitBy
  have rest : ∀ uhash : ByteArray, IsQueryBoundP ((do
      let ys ← ((List.range p.tau).map (p.commitLeaves (p.ggmNodes rootKey iv) iv uhash)).mapM
        fun l => p.byteQuery (.inl (.inr (concatComs l)))
      let h ← p.byteQuery (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
      pure ⟨p.ggmNodes rootKey iv,
        (((List.range p.tau).map (p.commitLeaves (p.ggmNodes rootKey iv) iv uhash)).flatMap
          fun l => l.map Prod.fst).toArray,
        (((List.range p.tau).map (p.commitLeaves (p.ggmNodes rootKey iv) iv uhash)).flatMap
          fun l => l.map Prod.snd).toArray, h.1⟩) >>= k)
      (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (m + (p.tau + 1)) :=
    fun uhash => by
    simp only [bind_assoc]
    refine (isQueryBoundP_all_mapM_bind (m := m + 1) _ _ _ fun ys => ?_).mono
      (by simp only [List.length_map, List.length_range]; omega)
    refine (isQueryBoundP_graph_byteQuery_bind (fun _ => true) (m := m) _ _ fun y => ?_).mono
      (by simp only [ite_true]; omega)
    simpa using h _
  by_cases hem : p.em = true
  · simpa [hem, bind_assoc] using (rest ByteArray.empty).mono (by omega)
  · simp only [hem, Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left]
    refine (isQueryBoundP_graph_byteQuery_bind (fun _ => true) (m := m + (p.tau + 1)) _ _
      fun y => ?_).mono (by simp only [ite_true]; omega)
    simpa [bind_assoc] using rest y.1

variable (p) in
/-- **The simulator's core asks at most `2τ + 8` hash queries.** -/
theorem isQueryBoundP_all_simCore (pk msg : ByteArray) :
    IsQueryBoundP (p.simCore hash5 t pk msg)
      (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (2 * p.tau + 8) := by
  have hstep : ∀ {α : Type} (q) (k : p.byteSpec.Range q → OracleComp (unifSpec + p.byteSpec) α)
      {m : ℕ}, (∀ y, IsQueryBoundP (k y)
        (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) m) →
      IsQueryBoundP (p.byteQuery q >>= k)
        (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) (m + 1) :=
    fun q k _ h => (isQueryBoundP_graph_byteQuery_bind (fun _ => true) q k h).mono (by simp)
  unfold ParamSet.simCore
  dsimp only
  refine (hstep (m := 2 * p.tau + 7) _ _ fun mu => ?_).mono (by omega)
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun h3v => ?_
  refine (hstep (m := 2 * p.tau + 6) _ _ fun iv => ?_).mono (by omega)
  refine (isQueryBoundP_all_bavcCommitBy_bind (m := p.tau + 4) _ _ _ fun bavc => ?_).mono
    (by omega)
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun grind => ?_
  split
  · exact isQueryBoundP_pure _ _ _
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun c => ?_
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun cMult => ?_
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun uTilde => ?_
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun d => ?_
  refine isQueryBoundP_graph_liftM_bind _ _ _ fun a1toi => ?_
  refine (hstep (m := p.tau + 3) _ _ fun uhash => ?_).mono (by omega)
  split
  · exact isQueryBoundP_pure _ _ _
  refine (isQueryBoundP_all_mapM_bind (m := 3) _ _ _ fun ys => ?_).mono
    (by simp only [List.length_range]; omega)
  refine (hstep (m := 2) _ _ fun h => ?_).mono (by omega)
  refine (hstep (m := 1) _ _ fun ch1 => ?_).mono (by omega)
  exact (hstep (m := 0) _ _ fun ch2 => isQueryBoundP_pure _ _ _).mono (by omega)

variable (p) in
/-- **The signing simulator asks at most `2τ + 8` hash queries of the verifier's oracles.** -/
theorem isQueryBoundP_all_simSign (pk msg : ByteArray) :
    IsQueryBoundP (p.simSign hash5 t pk msg) (fun t => simGraphQuery (fun _ => true) t = true)
      (2 * p.tau + 8) :=
  isQueryBoundP_signOfCore p _ _ (isQueryBoundP_all_simCore p hash5 t pk msg)

end ChainCount

/-! ## The simulator's game, reduced to byte-level EUF-NMA -/

section Reduction

/-- **The collision cost**: the chance that a fresh `μ`, `chall_1` or `chall_2` answer hits one
given value, summed over the three. -/
noncomputable def ParamSet.collisionCost : ℝ≥0∞ :=
  (Nat.card (p.HashOut .mu) : ℝ≥0∞)⁻¹ + (Nat.card (p.HashOut .chall1) : ℝ≥0∞)⁻¹ +
    (Nat.card (p.HashOut .chall2) : ℝ≥0∞)⁻¹

/-- The collision cost is finite. -/
theorem collisionCost_ne_top : p.collisionCost ≠ ⊤ := by
  have h : ∀ tag, (Nat.card (p.HashOut tag) : ℝ≥0∞)⁻¹ ≠ ⊤ := fun _ =>
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h _, h _⟩, h _⟩

/-- A fresh chain answer lands in a set `W` of nodes with probability at most
`|W| · collisionCost`. -/
theorem prEvent_chainNode_mem_le (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (hq : p.chainGraph q = true) (W : Finset (HashTag × ByteArray)) :
    Pr{let y ← ($ᵗ p.byteSpec.Range q : ProbComp (p.byteSpec.Range q))}[p.chainNode q y ∈ W] ≤
      W.card * p.collisionCost := by
  -- The node map is injective on each chain tag: the tag, then the answer's bytes.
  rcases q with _ | ⟨tag, x⟩
  · simp [ParamSet.chainGraph] at hq
  have hinj : Function.Injective (p.chainNode (.inr (tag, x))) := fun a b h => by
    cases tag <;>
      exact Subtype.ext (by simpa [ParamSet.chainNode, ParamSet.outBytes] using h)
  refine (prEvent_uniformSample_apply_mem_le hinj W).trans (mul_le_mul_right ?_ _)
  unfold ParamSet.collisionCost
  cases tag
  · exact absurd hq Bool.false_ne_true
  · exact le_add_right (le_add_right le_rfl)
  · exact le_add_right (le_add_left le_rfl)
  · exact le_add_left le_rfl
  · exact absurd hq Bool.false_ne_true

/-- **A chaining simulator's chosen-message game, reduced to byte-level EUF-NMA.** For a
simulator `sim` that keeps the forger's invariant (its programmed inputs chain from signed
messages) and asks at most three chain queries, a forger making at most `qH` hash queries and
`qS` signing queries, signed by the programming simulator and judged by the forgery judge on the
verifier, wins at most as often as the no-message forger `overlayForger` (the forger with the
simulator run against its own overlay) wins byte-level EUF-NMA, plus the chance of a collision
among the `(qH + 3 qS + 3)` chain queries. -/
theorem signerGame_progSigner_le_byteNma {W : Type} (gen : ProbComp (ByteArray × W))
    (sim : ByteArray → ByteArray → OracleComp p.simSpec ByteArray)
    (hsim : ∀ pk msg s log R (z : ByteArray × p.ForgerState), p.ForgerInv pk s.1 log R →
      z ∈ support ((simulateQ overlaySimFlat (sim pk msg)).run (s, R)) →
        p.ForgerInv pk z.2.1.1 (log ++ [⟨msg, z.1⟩]) z.2.2)
    (hchain : ∀ pk msg,
      IsQueryBoundP (sim pk msg) (fun t => simGraphQuery p.chainGraph t = true) 3)
    (main : ByteArray → OracleComp ((unifSpec + (p.byteSpec + p.randSpec)) +
      (ByteArray →ₒ ByteArray)) (ByteArray × ByteArray)) {qH qS : ℕ}
    (hH : ∀ pk, IsQueryBoundP (main pk)
      (fun t => cmaHashQuery (p.byteSpec + p.randSpec) ByteArray ByteArray t = true) qH)
    (hS : ∀ pk, IsQueryBoundP (main pk)
      (fun t => cmaSignQuery (p.byteSpec + p.randSpec) ByteArray ByteArray t = true) qS) :
    Pr{let b ← signerGame gen (fun pk _ => progSigner (sim pk)) main
        (fun pk a log => simulateQ (liftLeft p.randSpec)
          (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk a log))}[b = true] ≤
      Pr{let b ← byteNmaExperiment p hash5 t gen
          (fun pk => (·.1) <$> overlayForger (sim pk) (main pk))}[b = true] +
        ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost := by
  -- The overlay hop, then: the judge accepts only when the verifier does, and its bad event is
  -- a collision among the chain queries.
  refine (signerGame_progSigner_le gen sim main _).trans
    (add_le_add ?_ ?_)
  · unfold byteNmaExperiment
    apply prEvent_bind_mono_of_forall_le
    intro x
    obtain ⟨pk, w⟩ := x
    dsimp only
    set A := overlayForger (sim pk) (main pk)
    have hL : (A >>= fun w => forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk w.1
        w.2.2)
        = (fun z => (!(@QueryLog.wasQueried _ _ (fun a b => Classical.propDecidable (a = b))
            z.1.2.2 z.1.1.1) && z.2)) <$>
          (A >>= fun w => (fun v => (w, v)) <$> p.verifyQ hash5 t pk w.1.1 w.1.2) := by
      simp [forgeryJudge, map_bind]
    have hR : ((fun x => x.1) <$> A >>= fun out => p.verifyQ hash5 t pk out.1 out.2) =
        Prod.snd <$> (A >>= fun w => (fun v => (w, v)) <$> p.verifyQ hash5 t pk w.1.1 w.1.2) := by
      simp [map_bind]
    rw [hL, hR, simulateQ_map, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
      StateT.run_map, Functor.map_map, Functor.map_map, prEvent_map, prEvent_map]
    refine prEvent_mono _ _ _ fun z hz => ?_
    simp only [Bool.and_eq_true] at hz ⊢
    exact hz.2
  · refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
    have hq := isQueryBoundP_overlayJudged p.chainGraph (sim x.1) (main x.1)
      (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) x.1) (hH x.1) (hS x.1)
      (fun msg => hchain x.1 msg) (j := 3) fun a log =>
        (isQueryBoundP_bind (isQueryBoundP_chainGraph_verifyQ p hash5 t x.1 a.1 a.2)
          fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
    exact (prEvent_mono_of_support _ _ _ fun z hz hbad =>
      nodeCollision_of_mem_support_overlayJudged p hash5 t x.1 (sim x.1) (hsim x.1) (main x.1) hz
        hbad).trans
      (prEvent_nodeCollision_le p.chainGraph p.chainNode _ (collisionCost_ne_top p)
        (prEvent_chainNode_mem_le p) _ hq)

/-- **The simulator's chosen-message game, reduced to byte-level EUF-NMA.** A forger making at
most `qH` hash queries and `qS` signing queries, signed by the programming simulator `simSign`
and judged by the forgery judge on the verifier, wins at most as often as the no-message forger
`overlayForger` (the forger with the simulator run against its own overlay) wins byte-level
EUF-NMA, plus the chance of a collision among the `(qH + 3 qS + 3)` chain queries. -/
theorem signerGame_simSign_le {W : Type} (gen : ProbComp (ByteArray × W))
    (main : ByteArray → OracleComp ((unifSpec + (p.byteSpec + p.randSpec)) +
      (ByteArray →ₒ ByteArray)) (ByteArray × ByteArray)) {qH qS : ℕ}
    (hH : ∀ pk, IsQueryBoundP (main pk)
      (fun t => cmaHashQuery (p.byteSpec + p.randSpec) ByteArray ByteArray t = true) qH)
    (hS : ∀ pk, IsQueryBoundP (main pk)
      (fun t => cmaSignQuery (p.byteSpec + p.randSpec) ByteArray ByteArray t = true) qS) :
    Pr{let b ← signerGame gen (fun pk _ => progSigner (p.simSign hash5 t pk)) main
        (fun pk a log => simulateQ (liftLeft p.randSpec)
          (forgeryJudge (fun pk msg sig => p.verifyQ hash5 t pk msg sig) pk a log))}[b = true] ≤
      Pr{let b ← byteNmaExperiment p hash5 t gen
          (fun pk => (·.1) <$> overlayForger (p.simSign hash5 t pk) (main pk))}[b = true] +
        ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost :=
  signerGame_progSigner_le_byteNma p hash5 t gen (p.simSign hash5 t)
    (fun pk msg s log R _ hI hz => p.forgerInv_of_mem_support_simSign hash5 t pk msg s log R hI hz)
    (isQueryBoundP_chainGraph_simSign p hash5 t) main hH hS

end Reduction

end FAEST
