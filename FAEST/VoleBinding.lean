/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.VoleExtraction
public import VCVio.OracleComp.QueryTracking.RandomOracle.GraphGameTrace
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# Extractable binding of the VOLE commitment in the random-oracle model

The specification's Lemma 10.19 with `H0` and `H1` as random oracles. An adversary commits to
`(h, iv)`, then opens; the extractor reads the response from the `H1` inputs queried by the
commitment's time (`FAEST.ParamSet.extractedResponse`). The experiment queries `H0(iv)` and
`H1(h)` when the commitment is made, so that `uhash` and the node `h` are fixed then, and the
verifier's queries when the opening is checked.

Two bad events cover a break: the graph game on the `H1` queries (a fresh answer lands on an
earlier input, a block of an earlier input, or an earlier answer), and an `H0` answer that makes
some leaf commitment ambiguous (`card_ambiguousUhash_le`). Without them, an accepted opening is
the extracted response (`extractedResponse_eq`).

## Main definitions

* `FAEST.ParamSet.bavcSpec` — `H0` and `H1` as oracles on byte strings of fixed output size.
* `FAEST.BindingAdversary`, `FAEST.BindingAdversary.experiment` — the binding experiment.
* `FAEST.ParamSet.BindingBreak` — an accepted opening that is not the extracted response.

## Main results

* `FAEST.not_bindingBreak_of_mem_support` — without the bad events there is no break.
* `FAEST.prEvent_bindingBreak_le` — a break has probability at most
  `(τ + 1) Q² 2^(-2λ) + Q τ 2^(2λ) / 2^(3λ)` for `Q` hash queries in all.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp
open scoped ENNReal

/-! ## The oracles -/

/-- The values of `H0`: `3λ` bits. -/
abbrev ParamSet.UhashValue (p : ParamSet) : Type := {b : ByteArray // b.size = 3 * (p.lambda / 8)}

/-- The values of `H1`: `2λ` bits. -/
abbrev ParamSet.H1Value (p : ParamSet) : Type := {b : ByteArray // b.size = p.h1Bytes}

/-- `H0` has an answer: the zero string. -/
instance (p : ParamSet) : Nonempty p.UhashValue :=
  ⟨⟨⟨Array.replicate _ 0⟩, Array.size_replicate⟩⟩

/-- `H1` has an answer: the zero string. -/
instance (p : ParamSet) : Nonempty p.H1Value :=
  ⟨⟨⟨Array.replicate _ 0⟩, Array.size_replicate⟩⟩

/-- `H0` (left) and `H1` (right) as oracles on byte strings. -/
abbrev ParamSet.bavcSpec (p : ParamSet) : OracleSpec (ByteArray ⊕ ByteArray) :=
  (ByteArray →ₒ p.UhashValue) + (ByteArray →ₒ p.H1Value)

/-- Uniform answers of both oracles. -/
noncomputable instance ParamSet.sampleableBavc (p : ParamSet) :
    ∀ t, SampleableType (p.bavcSpec.Range t)
  | .inl _ => SampleableType.ofFintype p.UhashValue
  | .inr _ => SampleableType.ofFintype p.H1Value

/-- `H0` as a function, read from a cache (zero where not cached). -/
def ParamSet.cacheHash0 (p : ParamSet) (c : p.bavcSpec.QueryCache) (x : ByteArray) : ByteArray :=
  match c (.inl x) with
  | some u => u.1
  | none => ⟨Array.replicate (3 * (p.lambda / 8)) 0⟩

/-- `H1` as a function, read from a cache (zero where not cached). -/
def ParamSet.cacheHash1 (p : ParamSet) (c : p.bavcSpec.QueryCache) (x : ByteArray) : ByteArray :=
  match c (.inr x) with
  | some y => y.1
  | none => ⟨Array.replicate p.h1Bytes 0⟩

/-- A query to `H0` or `H1`. -/
abbrev ParamSet.bavcQuery (p : ParamSet) (t : ByteArray ⊕ ByteArray) :
    OracleComp (unifSpec + p.bavcSpec) (p.bavcSpec.Range t) :=
  liftM ((unifSpec + p.bavcSpec).query (Sum.inr t))

/-! ## The graph and the bad events -/

/-- The graph queries are the `H1` queries. -/
def bavcGraph : ByteArray ⊕ ByteArray → Bool := Sum.isRight

/-- The nodes of an `H1` query: its input and the input's `τ` blocks of `2λ` bits. -/
def ParamSet.bavcNodeIn (p : ParamSet) : ByteArray ⊕ ByteArray → Finset ByteArray
  | .inl _ => ∅
  | .inr x => insert x ((Finset.range p.tau).image fun i =>
      x.extract (p.h1Bytes * i) (p.h1Bytes * (i + 1)))

/-- The node of an answer: its bytes. -/
def ParamSet.bavcNodeOut (p : ParamSet) :
    (t : ByteArray ⊕ ByteArray) → p.bavcSpec.Range t → ByteArray
  | .inl _, u => u.1
  | .inr _, y => y.1

/-- An `H0` answer is bad when it makes a leaf commitment ambiguous: two keys of `λ/8` bytes,
one commitment, different seeds, in some tree. -/
def ParamSet.uhashBad (p : ParamSet) : (t : ByteArray ⊕ ByteArray) → p.bavcSpec.Range t → Prop
  | .inl iv, u => ∃ i < p.tau, ∃ r r' : {b : ByteArray // b.size = p.lambda / 8},
      (p.leafCommit r.1 iv u.1 i).1 ≠ (p.leafCommit r'.1 iv u.1 i).1 ∧
        (p.leafCommit r.1 iv u.1 i).2 = (p.leafCommit r'.1 iv u.1 i).2
  | .inr _, _ => False

/-- The `H1` inputs of a trace. -/
def ParamSet.knownInputs (p : ParamSet)
    (tr : List ((t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t)) : Set ByteArray :=
  {x | ∃ y, (⟨.inr x, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ tr}

/-! ## The experiment -/

/-- The verifier's queries for an opening: `H0(iv)`, then `H1` of each tree's commitments, then
`H1` of their hashes' concatenation (none past `H0` if the opening is malformed). -/
def ParamSet.verifierQueries (p : ParamSet) (iv decom : ByteArray) (hidden : Array ℕ) :
    OracleComp (unifSpec + p.bavcSpec) Unit := do
  let u ← p.bavcQuery (.inl iv)
  match p.bavcKeys decom hidden iv with
  | none => pure ()
  | some keys => do
    let ys ← (List.range p.tau).mapM fun i =>
      p.bavcQuery (.inr (p.treeComs decom hidden keys iv u.1 i))
    let _ ← p.bavcQuery (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty))
    pure ()

/-- An adversary against binding: it commits to `(h, iv)` with a state, then opens with
`(chall_3, decom, c, c_mult)`. -/
structure BindingAdversary (p : ParamSet) (σ : Type) where
  /-- The commitment `(h, iv)` and the state. -/
  commit : OracleComp (unifSpec + p.bavcSpec) (ByteArray × ByteArray × σ)
  /-- The opening `(chall_3, decom, c, c_mult)` from the state. -/
  opening : σ → OracleComp (unifSpec + p.bavcSpec) (ByteArray × ByteArray × ByteArray × ByteArray)

namespace BindingAdversary

variable {p : ParamSet} {σ : Type}

/-- The commitment stage: the adversary commits, then `H0(iv)` and `H1(h)` are queried. -/
def commitStage (adv : BindingAdversary p σ) :
    OracleComp (unifSpec + p.bavcSpec) (ByteArray × ByteArray × σ) := do
  let c ← adv.commit
  let _ ← p.bavcQuery (.inl c.2.1)
  let _ ← p.bavcQuery (.inr c.1)
  pure c

/-- The opening stage: the adversary opens, then the verifier's queries are made. -/
def openStage (adv : BindingAdversary p σ) (iv : ByteArray) (st : σ) :
    OracleComp (unifSpec + p.bavcSpec) (ByteArray × ByteArray × ByteArray × ByteArray) := do
  let o ← adv.opening st
  p.verifierQueries iv o.2.1 (p.decodeChallenge o.1)
  pure o

/-- The state of the traced random oracle: the cache and the trace. -/
abbrev State (p : ParamSet) : Type :=
  p.bavcSpec.QueryCache × List ((t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t)

/-- **The binding experiment**: the two stages on the traced random oracle, keeping the state at
the commitment's time and at the end. -/
noncomputable def experiment (adv : BindingAdversary p σ) :
    ProbComp ((ByteArray × ByteArray × σ) × (ByteArray × ByteArray × ByteArray × ByteArray) ×
      State p × State p) := do
  let (c, s₁) ← (simulateQ (tracedOracleImpl p.bavcSpec) adv.commitStage).run (∅, [])
  let (o, s₂) ← (simulateQ (tracedOracleImpl p.bavcSpec) (adv.openStage c.2.1 c.2.2)).run s₁
  pure (c, o, s₁, s₂)

end BindingAdversary

/-- **A break of binding**: the opening `(chall_3, decom, c, c_mult)` of the commitment
`(h, iv)` is accepted (well formed, reconstructing `h`, with a full-size `decom`), and its
response is not the extracted response, read from the `H1` inputs of the commitment's time. -/
def ParamSet.BindingBreak (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables) (h iv :
    ByteArray)
    (o : ByteArray × ByteArray × ByteArray × ByteArray)
    (s₁ s₂ : BindingAdversary.State p) : Prop :=
  ∃ r, p.voleReconstructWith (p.cacheHash0 s₂.1) (p.cacheHash1 s₂.1) hash5 t iv o.1 o.2.1 o.2.2.1
      o.2.2.2 = some r ∧ r.h = h ∧ p.tau * p.comBytes ≤ o.2.1.size ∧
    p.extractedResponse hash5 t (p.knownInputs s₁.2) (p.cacheHash1 s₁.1) h iv (p.cacheHash0 s₁.1 iv)
      o.2.2.1 o.2.2.2 o.1 ≠ some (r.qRows, r.qBar)

/-! ## The extractor reads only the known inputs -/

/-- The extracted seed depends on `H1` only at the known inputs. -/
theorem ParamSet.extractedSeed_congr (p : ParamSet) {known : Set ByteArray}
    {hash1 hash1' : ByteArray → ByteArray} (hk : ∀ x ∈ known, hash1 x = hash1' x)
    (h iv uhash : ByteArray) (i j : ℕ) :
    p.extractedSeed known hash1 h iv uhash i j = p.extractedSeed known hash1' h iv uhash i j := by
  have e : ∀ c : ByteArray, (fun x => x ∈ known ∧ hash1 x = c) =
      fun x => x ∈ known ∧ hash1' x = c := fun c =>
    funext fun x => propext (and_congr_right fun hx => by rw [hk x hx])
  simp only [ParamSet.extractedSeed, e]

/-- The extracted response depends on `H1` only at the known inputs. -/
theorem ParamSet.extractedResponse_congr (p : ParamSet) (hash5 : ByteArray → ByteArray) (t :
    Crt.Tables) {known : Set ByteArray}
    {hash1 hash1' : ByteArray → ByteArray} (hk : ∀ x ∈ known, hash1 x = hash1' x)
    (h iv uhash c cMult chall3 : ByteArray) :
    p.extractedResponse hash5 t known hash1 h iv uhash c cMult chall3 =
      p.extractedResponse hash5 t known hash1' h iv uhash c cMult chall3 := by
  have e : p.extractedSeed known hash1 h iv uhash = p.extractedSeed known hash1' h iv uhash :=
    funext fun i => funext fun j => p.extractedSeed_congr hk h iv uhash i j
  simp only [ParamSet.extractedResponse, ParamSet.extractedSeeds, e]

/-! ## Runs of the experiment's queries -/

section Runs

variable {p : ParamSet}

/-- **A run of `H1` queries over a list**: it continues from a state that caches each query's
answer and extends the starting state. -/
theorem exists_of_mem_support_mapM_query {α : Type} (g : ℕ → ByteArray) :
    ∀ (l : List ℕ) (k : List p.H1Value → OracleComp (unifSpec + p.bavcSpec) α)
      (s : BindingAdversary.State p) {z : α × BindingAdversary.State p},
      z ∈ support ((simulateQ (tracedOracleImpl p.bavcSpec)
        ((l.mapM fun i => p.bavcQuery (.inr (g i))) >>= k)).run s) →
      ∃ (ys : List p.H1Value) (s' : BindingAdversary.State p),
        List.Forall₂ (fun i y => s'.1 (.inr (g i)) = some y) l ys ∧
        (∃ l', s'.2 = l' ++ s.2) ∧
        (∀ t (y : p.bavcSpec.Range t), s.1 t = some y → s'.1 t = some y) ∧
        z ∈ support ((simulateQ (tracedOracleImpl p.bavcSpec) (k ys)).run s')
  | [], k, s, z, hz => by
    simp only [List.mapM_nil, pure_bind] at hz
    exact ⟨[], s, List.Forall₂.nil, ⟨[], rfl⟩, fun _ _ h => h, hz⟩
  | a :: l, k, s, z, hz => by
    simp only [List.mapM_cons, bind_assoc, pure_bind] at hz
    obtain ⟨y, s₁, hy, -, ⟨l₁, hl₁⟩, hc₁, hz⟩ :=
      exists_of_mem_support_tracedOracleImpl_query_bind (.inr (g a)) _ s hz
    obtain ⟨ys, s₂, h₂, ⟨l₂, hl₂⟩, hc₂, hz⟩ :=
      exists_of_mem_support_mapM_query g l (fun ys => k (y :: ys)) s₁ hz
    exact ⟨y :: ys, s₂, List.Forall₂.cons (hc₂ _ _ hy) h₂, ⟨l₂ ++ l₁, by simp [hl₂, hl₁]⟩,
      fun t y' h => hc₂ t y' (hc₁ t y' h), hz⟩

end Runs

/-- `H1` read from a cache at a cached input is the cached answer. -/
theorem ParamSet.cacheHash1_of_eq (p : ParamSet) {c : p.bavcSpec.QueryCache} {x : ByteArray}
    {y : p.H1Value} (h : c (.inr x) = some y) : p.cacheHash1 c x = y.1 := by
  simp [ParamSet.cacheHash1, h]

/-- `H0` read from a cache at a cached input is the cached answer. -/
theorem ParamSet.cacheHash0_of_eq (p : ParamSet) {c : p.bavcSpec.QueryCache} {x : ByteArray}
    {u : p.UhashValue} (h : c (.inl x) = some u) : p.cacheHash0 c x = u.1 := by
  simp [ParamSet.cacheHash0, h]

/-- `H1` read from a cache has `2λ` bits. -/
theorem ParamSet.size_cacheHash1 (p : ParamSet) (c : p.bavcSpec.QueryCache) (x : ByteArray) :
    (p.cacheHash1 c x).size = p.h1Bytes := by
  unfold ParamSet.cacheHash1
  split
  · next y _ => exact y.2
  · show (Array.replicate p.h1Bytes (0 : UInt8)).size = p.h1Bytes
    simp

/-- **The verifier's queries cover the reconstruction**: after the verifier's queries, every
input that the reconstruction with the cached hashes feeds to `H1` is cached. -/
theorem verifierQueries_cached {p : ParamSet} {α : Type}
    {iv decom : ByteArray} {hidden : Array ℕ} {o : α} {u : p.UhashValue}
    (s : BindingAdversary.State p) (hu : s.1 (.inl iv) = some u) {z : α × BindingAdversary.State p}
    (hz : z ∈ support ((simulateQ (tracedOracleImpl p.bavcSpec)
      (p.verifierQueries iv decom hidden >>= fun _ => pure o)).run s)) :
    z.1 = o ∧ (∃ l, z.2.2 = l ++ s.2) ∧
      (∀ t (y : p.bavcSpec.Range t), s.1 t = some y → z.2.1 t = some y) ∧
      ∀ qs, p.bavcQueries (p.cacheHash0 z.2.1) (p.cacheHash1 z.2.1) decom hidden iv = some qs →
        ∀ x ∈ qs, (z.2.1 (.inr x)).isSome := by
  -- `H0(iv)` is already cached; then the trees' commitments are hashed, then the outer input.
  simp only [ParamSet.verifierQueries, bind_assoc] at hz
  obtain ⟨y, s₁, -, hyu, ⟨l₁, hl₁⟩, hc₁, hz⟩ :=
    exists_of_mem_support_tracedOracleImpl_query_bind (.inl iv) _ s hz
  have hyu := hyu u hu
  subst hyu
  rcases hk : p.bavcKeys decom hidden iv with _ | keys
  · simp only [hk, pure_bind, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨rfl, ⟨l₁, hl₁⟩, hc₁, fun qs hqs => ?_⟩
    simp [ParamSet.bavcQueries, hk] at hqs
  · simp only [hk, bind_assoc] at hz
    obtain ⟨ys, s₂, h₂, ⟨l₂, hl₂⟩, hc₂, hz⟩ := exists_of_mem_support_mapM_query
      (fun i => p.treeComs decom hidden keys iv u.1 i) (List.range p.tau) _ s₁ hz
    obtain ⟨w, s₃, hw, -, ⟨l₃, hl₃⟩, hc₃, hz⟩ :=
      exists_of_mem_support_tracedOracleImpl_query_bind _ _ s₂ hz
    simp only [pure_bind, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    have h0 : p.cacheHash0 s₃.1 iv = u.1 := p.cacheHash0_of_eq (hc₃ _ _ (hc₂ _ _ (hc₁ _ _ hu)))
    have hys : ys.map Subtype.val = (List.range p.tau).map fun i =>
        p.cacheHash1 s₃.1 (p.treeComs decom hidden keys iv u.1 i) := by
      -- Entry by entry, through Mathlib's `Forall₂` on mapped lists.
      have h : List.Forall₂ (fun a b => a = b) ((List.range p.tau).map fun i =>
          p.cacheHash1 s₃.1 (p.treeComs decom hidden keys iv u.1 i)) (ys.map Subtype.val) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact h₂.imp fun i y' h => p.cacheHash1_of_eq (hc₃ _ _ h)
      rw [List.forall₂_eq_eq_eq] at h
      exact h.symm
    refine ⟨rfl, ⟨l₃ ++ l₂ ++ l₁, by simp [hl₃, hl₂, hl₁]⟩,
      fun t y' h => hc₃ t y' (hc₂ t y' (hc₁ t y' h)), fun qs hqs x hx => ?_⟩
    simp only [ParamSet.bavcQueries_eq_hash0, hk, h0, Option.map_some,
      Option.some.injEq] at hqs
    subst hqs
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [← hys]
      simp [hw]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      -- Each `H1` input of the run is cached: `Forall₂` gives every entry a partner.
      obtain ⟨y', hy'⟩ := ((List.forall₂_and_left
        (p := fun i => ∃ y, s₂.1 (.inr (p.treeComs decom hidden keys iv u.1 i)) = some y) _ _).1
        (h₂.imp fun _ _ hr => ⟨⟨_, hr⟩, hr⟩)).1 _ hi
      simpa using congrArg Option.isSome (hc₃ _ _ hy')

/-! ## No bad event, no break -/

/-- **Without the bad events, no break, at two states, in every parameter set.** At the
commitment's state `s₁`, whose trace is its cache, `H0(iv)` and `H1(h)` are cached; the end state
`s₂` extends it, its trace is its cache, and it caches every `H1` input of the reconstruction. If
the `H1` queries of `s₂` do not win the graph game and no leaf commitment among the inputs known
at `s₁` is ambiguous, every accepted opening is the extracted response of `s₁`. -/
theorem not_bindingBreak_of_states_of_not_leafAmbiguous {p : ParamSet} (hp : p ∈ allParamSets)
    (hash5 : ByteArray → ByteArray) (t : Crt.Tables) {h iv : ByteArray} (o : ByteArray × ByteArray
        × ByteArray × ByteArray)
    {s₁ s₂ : BindingAdversary.State p}
    (htr₁ : ∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₁.2 ↔ s₁.1 t = some y)
    {u : p.UhashValue} (hu₁ : s₁.1 (.inl iv) = some u) {yh : p.H1Value}
    (hyh : s₁.1 (.inr h) = some yh) {l : List ((t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t)}
    (hl : s₂.2 = l ++ s₁.2)
    (hc₂ : ∀ t (y : p.bavcSpec.Range t), s₁.1 t = some y → s₂.1 t = some y)
    (htr₂ : ∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₂.2 ↔ s₂.1 t = some y)
    (hcov : ∀ qs, p.bavcQueries (p.cacheHash0 s₂.1) (p.cacheHash1 s₂.1) o.2.1
      (p.decodeChallenge o.1) iv = some qs → ∀ x ∈ qs, (s₂.1 (.inr x)).isSome)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut s₂.2)
    (hamb : ¬ p.LeafAmbiguous (p.knownInputs s₁.2) iv u.1) :
    ¬ p.BindingBreak hash5 t h iv o s₁ s₂ := by
  classical
  obtain ⟨chall3, decom, c, cMult⟩ := o
  simp only at hcov
  set hash0 := p.cacheHash0 s₂.1
  set hash1 := p.cacheHash1 s₂.1
  set K := p.knownInputs s₁.2
  rintro ⟨r, hr, hrh, hdecom, hne⟩
  simp only at hr hne hdecom
  subst hrh
  obtain ⟨seeds, hb, -, -⟩ := voleReconstructWith_eq_some hr
  have hu₂ : s₂.1 (.inl iv) = some u := hc₂ _ _ hu₁
  have h0 : hash0 iv = u.1 := p.cacheHash0_of_eq hu₂
  -- Every known input is cached at both times, with one answer.
  have hK : ∀ x ∈ K, ∃ y : p.H1Value, s₁.1 (.inr x) = some y ∧ s₂.1 (.inr x) = some y ∧
      (⟨.inr x, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₂.2 := by
    rintro x ⟨y, hy⟩
    have h1 := (htr₁ _ _).1 hy
    exact ⟨y, h1, hc₂ _ _ h1, by rw [hl]; exact List.mem_append_right _ hy⟩
  -- The nodes of the commitment's time: `h`, and the blocks of every known input.
  set M : Set ByteArray := ↑(graphNodes bavcGraph p.bavcNodeIn p.bavcNodeOut s₁.2)
  have hin : ∀ x (y : p.H1Value),
      (⟨.inr x, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₁.2 →
      ∀ b ∈ p.bavcNodeIn (.inr x), b ∈ M := fun x y he b hb =>
    Finset.mem_coe.2 (nodeIn_subset_graphNodes bavcGraph p.bavcNodeIn p.bavcNodeOut he rfl hb)
  have hmark : r.h ∈ M ∧ ∀ x ∈ K, hash1 x = r.h → ∀ i < p.tau,
      x.extract (p.h1Bytes * i) (p.h1Bytes * (i + 1)) ∈ M := by
    refine ⟨hin r.h yh ((htr₁ _ _).2 hyh) r.h (Finset.mem_insert_self _ _), ?_⟩
    rintro x ⟨y, hy⟩ - i hi
    exact hin x y hy _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩))
  -- A later input's answer misses those nodes.
  have hlate : ∀ x ∈ {x : ByteArray | (s₂.1 (.inr x)).isSome}, x ∉ K → hash1 x ∉ M := by
    intro x hx hxK
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
    have he : (⟨.inr x, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ l := by
      have := (htr₂ _ _).2 hy
      rw [hl] at this
      exact (List.mem_append.1 this).resolve_right fun h' => hxK ⟨y, h'⟩
    rw [show hash1 x = y.1 from p.cacheHash1_of_eq hy]
    exact nodeOut_not_mem_of_not_graphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut l s₁.2
      (hl ▸ hflag) _ he rfl
  have hq := bavcQueries_subset_of_late hb (fun qs hqs x hx => hcov qs hqs x hx)
    (p.size_cacheHash1 _) hmark hlate
  -- No collision among the known inputs.
  have hinj : Set.InjOn hash1 K := by
    intro x hx x' hx' heq
    obtain ⟨y, -, hy, hey⟩ := hK x hx
    obtain ⟨y', -, hy', hey'⟩ := hK x' hx'
    by_contra hne
    have hsymm : Std.Symm fun e e' : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t =>
        bavcGraph e.1 = true → bavcGraph e'.1 = true →
          p.bavcNodeOut e.1 e.2 ≠ p.bavcNodeOut e'.1 e'.2 :=
      ⟨fun _ _ h hg hg' => (h hg' hg).symm⟩
    have := (pairwise_nodeOut_ne_of_not_graphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut
      hflag).forall hey hey'
      (fun h' => hne (Sum.inr.inj (congrArg Sigma.fst h'))) rfl rfl
    rw [show hash1 x = y.1 from p.cacheHash1_of_eq hy,
      show hash1 x' = y'.1 from p.cacheHash1_of_eq hy'] at heq
    exact this heq
  have hext := extractedResponse_eq_of_not_leafAmbiguous hp hr hq (p.size_cacheHash1 _) hinj hdecom
    (by change ¬ p.LeafAmbiguous K iv (hash0 iv); rw [h0]; exact hamb)
  apply hne
  rw [p.cacheHash0_of_eq hu₁, ← h0, ← hext]
  refine p.extractedResponse_congr hash5 t (fun x hx => ?_) _ _ _ _ _ _
  obtain ⟨y, hy₁, hy₂, -⟩ := hK x hx
  rw [p.cacheHash1_of_eq hy₁, p.cacheHash1_of_eq hy₂]

/-- **Without the bad events, no break, at two states.** At the commitment's state `s₁`, whose
trace is its cache, `H0(iv)` and `H1(h)` are cached; the end state `s₂` extends it, its trace is
its cache, and it caches every `H1` input of the reconstruction. If the `H1` queries of `s₂` do
not win the graph game and no cached `H0` answer makes a leaf commitment ambiguous, every
accepted opening is the extracted response of `s₁`. -/
theorem not_bindingBreak_of_states {p : ParamSet} (hp : p ∈ allParamSets)
    (hash5 : ByteArray → ByteArray) (t : Crt.Tables) {h iv : ByteArray} (o : ByteArray × ByteArray
        × ByteArray × ByteArray)
    {s₁ s₂ : BindingAdversary.State p}
    (htr₁ : ∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₁.2 ↔ s₁.1 t = some y)
    {u : p.UhashValue} (hu₁ : s₁.1 (.inl iv) = some u) {yh : p.H1Value}
    (hyh : s₁.1 (.inr h) = some yh) {l : List ((t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t)}
    (hl : s₂.2 = l ++ s₁.2)
    (hc₂ : ∀ t (y : p.bavcSpec.Range t), s₁.1 t = some y → s₂.1 t = some y)
    (htr₂ : ∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₂.2 ↔ s₂.1 t = some y)
    (hcov : ∀ qs, p.bavcQueries (p.cacheHash0 s₂.1) (p.cacheHash1 s₂.1) o.2.1
      (p.decodeChallenge o.1) iv = some qs → ∀ x ∈ qs, (s₂.1 (.inr x)).isSome)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut s₂.2)
    (hbad : ¬ s₂.1.HasBadAnswer p.uhashBad) :
    ¬ p.BindingBreak hash5 t h iv o s₁ s₂ :=
  -- An ambiguous commitment among the known inputs makes the cached `H0(iv)` bad.
  not_bindingBreak_of_states_of_not_leafAmbiguous hp hash5 t o htr₁ hu₁ hyh hl hc₂ htr₂ hcov hflag
    fun ⟨i, hi, _, _, _, _, r, r', hr, hr', hc, hc', hne⟩ =>
      hbad ⟨.inl iv, u, hc₂ _ _ hu₁, i, hi, ⟨r, hr⟩, ⟨r', hr'⟩, hne, hc.trans hc'.symm⟩

/-- **The experiment's two states**: at the commitment's state `s₁` the trace is the cache and
`H0(iv)`, `H1(h)` are cached; the end state extends it, its trace is its cache, and it caches every
`H1` input that the reconstruction of the opening hashes. -/
theorem states_of_mem_support_experiment {p : ParamSet} {σ : Type} (adv : BindingAdversary p σ)
    {z : (ByteArray × ByteArray × σ) × (ByteArray × ByteArray × ByteArray × ByteArray) ×
      BindingAdversary.State p × BindingAdversary.State p}
    (hz : z ∈ support adv.experiment) :
    (∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ z.2.2.1.2 ↔
        z.2.2.1.1 t = some y) ∧
    (∃ u : p.UhashValue, z.2.2.1.1 (.inl z.1.2.1) = some u) ∧
    (∃ yh : p.H1Value, z.2.2.1.1 (.inr z.1.1) = some yh) ∧
    (∃ l, z.2.2.2.2 = l ++ z.2.2.1.2) ∧
    (∀ t (y : p.bavcSpec.Range t), z.2.2.1.1 t = some y → z.2.2.2.1 t = some y) ∧
    (∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ z.2.2.2.2 ↔
        z.2.2.2.1 t = some y) ∧
    ∀ qs, p.bavcQueries (p.cacheHash0 z.2.2.2.1) (p.cacheHash1 z.2.2.2.1) z.2.1.2.1
      (p.decodeChallenge z.2.1.1) z.1.2.1 = some qs → ∀ x ∈ qs, (z.2.2.2.1 (.inr x)).isSome := by
  classical
  simp only [BindingAdversary.experiment, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨⟨c, s₁⟩, h₁, ⟨o, s₂⟩, h₂, rfl⟩ := hz
  -- The commitment's time: the trace is the cache, and `H0(iv)`, `H1(h)` are cached.
  have htr₁ : ∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₁.2 ↔ s₁.1 t = some y :=
    fun t y => mem_trace_iff_of_mem_support_tracedOracleImpl _ h₁ y
  simp only [BindingAdversary.commitStage] at h₁
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h₁
  obtain ⟨⟨c', s₀⟩, -, h₁⟩ := h₁
  obtain ⟨u, sa, hua, -, -, hca, h₁⟩ :=
    exists_of_mem_support_tracedOracleImpl_query_bind (.inl c'.2.1) _ s₀ h₁
  obtain ⟨yh, sb, hyh, -, -, hcb, h₁⟩ :=
    exists_of_mem_support_tracedOracleImpl_query_bind (.inr c'.1) _ sa h₁
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h₁
  obtain ⟨hc, hs⟩ := h₁
  subst hc hs
  obtain ⟨h, iv, st⟩ := c
  have hu₁ : s₁.1 (.inl iv) = some u := hcb _ _ hua
  -- The opening: the end state extends the commitment's, and the verifier's queries cover the
  -- reconstruction.
  have hext₂ := extends_of_mem_support_tracedOracleImpl _ s₁ h₂
  have htr₂ : ∀ t (y : p.bavcSpec.Range t),
      (⟨t, y⟩ : (t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) ∈ s₂.2 ↔ s₂.1 t = some y :=
    fun t y => mem_trace_iff_of_mem_support_tracedOracleImpl_of _ s₁ htr₁ h₂ y
  simp only [BindingAdversary.openStage] at h₂
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h₂
  obtain ⟨⟨o', s₃⟩, h₃, h₂⟩ := h₂
  have hext₃ := extends_of_mem_support_tracedOracleImpl _ s₁ h₃
  obtain ⟨ho, -, -, hcov⟩ := verifierQueries_cached s₃ (hext₃.2 _ _ hu₁) h₂
  simp only at ho
  subst ho
  exact ⟨htr₁, ⟨u, hu₁⟩, ⟨yh, hyh⟩, hext₂.1, hext₂.2, htr₂, hcov⟩

/-- **Without the bad events, no break, in every parameter set** (deterministic half on the
experiment's support): if the `H1` queries do not win the graph game and no leaf commitment
among the `H1` inputs known at the commitment's time is ambiguous, every accepted opening is the
extracted response. -/
theorem not_bindingBreak_of_mem_support_of_not_leafAmbiguous {p : ParamSet}
    (hp : p ∈ allParamSets) {σ : Type} (adv : BindingAdversary p σ)
    (hash5 : ByteArray → ByteArray) (t : Crt.Tables)
    {z : (ByteArray × ByteArray × σ) × (ByteArray × ByteArray × ByteArray × ByteArray) ×
      BindingAdversary.State p × BindingAdversary.State p}
    (hz : z ∈ support adv.experiment)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut z.2.2.2.2)
    (hamb : ¬ p.LeafAmbiguous (p.knownInputs z.2.2.1.2) z.1.2.1
      (p.cacheHash0 z.2.2.1.1 z.1.2.1)) :
    ¬ p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 := by
  obtain ⟨htr₁, ⟨u, hu₁⟩, ⟨yh, hyh⟩, ⟨l, hl⟩, hc₂, htr₂, hcov⟩ :=
    states_of_mem_support_experiment adv hz
  rw [p.cacheHash0_of_eq hu₁] at hamb
  exact not_bindingBreak_of_states_of_not_leafAmbiguous hp hash5 t _ htr₁ hu₁ hyh hl hc₂ htr₂
    hcov hflag hamb

/-- **Without the bad events, no break** (deterministic half on the experiment's support): if
the `H1` queries do not win the graph game and no cached `H0` answer makes a leaf commitment
ambiguous, every accepted opening is the extracted response. -/
theorem not_bindingBreak_of_mem_support {p : ParamSet} (hp : p ∈ allParamSets)
    {σ : Type} (adv : BindingAdversary p σ) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)
    {z : (ByteArray × ByteArray × σ) × (ByteArray × ByteArray × ByteArray × ByteArray) ×
      BindingAdversary.State p × BindingAdversary.State p}
    (hz : z ∈ support adv.experiment)
    (hflag : ¬ GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut z.2.2.2.2)
    (hbad : ¬ z.2.2.2.1.HasBadAnswer p.uhashBad) :
    ¬ p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 := by
  obtain ⟨htr₁, ⟨u, hu₁⟩, ⟨yh, hyh⟩, ⟨l, hl⟩, hc₂, htr₂, hcov⟩ :=
    states_of_mem_support_experiment adv hz
  exact not_bindingBreak_of_states hp hash5 t _ htr₁ hu₁ hyh hl hc₂ htr₂ hcov hflag hbad

/-! ## The probability of the bad events -/

section Probability

variable {p : ParamSet}

/-- The `H1` queries over a list make one hash query per entry. -/
theorem isQueryBoundP_mapM_query (g : ℕ → ByteArray) : ∀ l : List ℕ,
    IsQueryBoundP (l.mapM fun i => p.bavcQuery (.inr (g i))) (fun t => t.isRight = true)
      l.length
  | [] => by simp
  | a :: l => by
    rw [List.mapM_cons, List.length_cons, Nat.add_comm]
    refine isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      (fun y _ => isQueryBoundP_bind_le (isQueryBoundP_mapM_query g l)
        (fun _ _ => isQueryBoundP_pure _ _ 0) le_rfl) le_rfl

/-- The verifier makes at most `τ + 2` hash queries. -/
theorem isQueryBoundP_verifierQueries (iv decom : ByteArray) (hidden : Array ℕ) :
    IsQueryBoundP (p.verifierQueries iv decom hidden) (fun t => t.isRight = true) (p.tau + 2) := by
  unfold ParamSet.verifierQueries
  refine isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    (m := p.tau + 1) (fun u _ => ?_) (by omega)
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind_le (n := p.tau) (m := 1) ?_ (fun ys _ => ?_) le_rfl
    · simpa using isQueryBoundP_mapM_query (p := p) _ (List.range p.tau)
    · exact isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
        (fun _ _ => isQueryBoundP_pure _ _ 0) le_rfl

namespace BindingAdversary

variable {σ : Type}

/-- The two stages as one computation. -/
def stages (adv : BindingAdversary p σ) :
    OracleComp (unifSpec + p.bavcSpec) (ByteArray × ByteArray × ByteArray × ByteArray) :=
  adv.commitStage >>= fun c => adv.openStage c.2.1 c.2.2

/-- The end state of the experiment is the end state of one run of both stages. -/
theorem map_experiment_eq (adv : BindingAdversary p σ) :
    (fun z => z.2.2.2) <$> adv.experiment =
      Prod.snd <$> (simulateQ (tracedOracleImpl p.bavcSpec) adv.stages).run (∅, []) := by
  simp [experiment, stages, simulateQ_bind, StateT.run_bind, map_bind]

/-- With `qc` hash queries to commit and `qo` to open, the stages make at most
`qc + qo + τ + 4`. -/
theorem isQueryBoundP_stages (adv : BindingAdversary p σ) {qc qo : ℕ}
    (hc : IsQueryBoundP adv.commit (fun t => t.isRight = true) qc)
    (ho : ∀ st, IsQueryBoundP (adv.opening st) (fun t => t.isRight = true) qo) :
    IsQueryBoundP adv.stages (fun t => t.isRight = true) (qc + qo + p.tau + 4) := by
  unfold stages commitStage openStage
  simp only [bind_assoc, pure_bind]
  refine isQueryBoundP_bind_le hc (m := 2 + (qo + (p.tau + 2))) (fun c _ => ?_) (by omega)
  refine isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    (m := 1 + (qo + (p.tau + 2))) (fun _ _ => ?_) (by omega)
  refine isQueryBoundP_bind_le ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    (m := qo + (p.tau + 2)) (fun _ _ => ?_) le_rfl
  refine isQueryBoundP_bind_le (ho _) (fun o _ => ?_) le_rfl
  exact isQueryBoundP_bind_le (isQueryBoundP_verifierQueries _ _ _)
    (fun _ _ => isQueryBoundP_pure _ _ 0) le_rfl

end BindingAdversary

open Classical in
/-- At most `τ · 2^(2λ)` values of `uhash` make a leaf commitment ambiguous in some tree. -/
theorem card_uhashBad_le (hp : p ∈ allParamSets) (hem : p.em = false) (iv : ByteArray) :
    (Finset.univ.filter fun u : p.UhashValue => p.uhashBad (.inl iv) u).card ≤
      p.tau * 2 ^ (2 * p.lambda) := by
  -- A union over the trees of `card_ambiguousUhash_le`.
  calc _ ≤ ((Finset.range p.tau).biUnion fun i => Finset.univ.filter fun u : p.UhashValue =>
          ∃ r r' : {b : ByteArray // b.size = p.lambda / 8},
            (p.leafCommit r.1 iv u.1 i).1 ≠ (p.leafCommit r'.1 iv u.1 i).1 ∧
              (p.leafCommit r.1 iv u.1 i).2 = (p.leafCommit r'.1 iv u.1 i).2).card := by
        refine Finset.card_le_card fun u hu => ?_
        obtain ⟨i, hi, hr⟩ := (Finset.mem_filter.1 hu).2
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, by simpa using hr⟩
    _ ≤ ∑ i ∈ Finset.range p.tau, (Finset.univ.filter fun u : p.UhashValue =>
          ∃ r r' : {b : ByteArray // b.size = p.lambda / 8},
            (p.leafCommit r.1 iv u.1 i).1 ≠ (p.leafCommit r'.1 iv u.1 i).1 ∧
              (p.leafCommit r.1 iv u.1 i).2 = (p.leafCommit r'.1 iv u.1 i).2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range p.tau, 2 ^ (2 * p.lambda) :=
        Finset.sum_le_sum fun i _ => card_ambiguousUhash_le hp hem iv i
    _ = p.tau * 2 ^ (2 * p.lambda) := by simp

/-- **A fresh `H0` answer is bad with probability at most `τ / 2^λ`.** -/
theorem prEvent_uhashBad_le (hp : p ∈ allParamSets) (hem : p.em = false)
    (t : ByteArray ⊕ ByteArray) :
    Pr{let u ← ($ᵗ p.bavcSpec.Range t : ProbComp (p.bavcSpec.Range t))}[p.uhashBad t u] ≤
      p.tau * (2 ^ p.lambda : ℝ≥0∞)⁻¹ := by
  classical
  rcases t with iv | x
  · let := SampleableType.ofFintype p.UhashValue
    change Pr{let u ← ($ᵗ p.UhashValue : ProbComp p.UhashValue)}[p.uhashBad (.inl iv) u] ≤ _
    rw [SampleableType.prEvent_uniformSample, Assay.card_byteString]
    have h3 : 8 * (3 * (p.lambda / 8)) = p.lambda + 2 * p.lambda := by
      have := eight_mul_lambda_div hp
      omega
    have hc : ((Finset.univ.filter fun u : p.UhashValue => p.uhashBad (.inl iv) u).card :
        ℝ≥0∞) ≤ ((p.tau * 2 ^ (2 * p.lambda) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast card_uhashBad_le hp hem iv
    refine (ENNReal.div_le_div_right hc _).trans (le_of_eq ?_)
    rw [h3, pow_add]
    push_cast
    rw [ENNReal.mul_div_mul_right _ _ (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_comm]
  · let := SampleableType.ofFintype p.H1Value
    change Pr{let u ← ($ᵗ p.H1Value : ProbComp p.H1Value)}[False] ≤ _
    simp

/-- **A fresh `H1` answer lands in a set `W` with probability at most `|W| / 2^(2λ)`.** -/
theorem prEvent_bavcNodeOut_mem_le (hp : p ∈ allParamSets) (t : ByteArray ⊕ ByteArray)
    (ht : bavcGraph t = true) (W : Finset ByteArray) :
    Pr{let y ← ($ᵗ p.bavcSpec.Range t : ProbComp (p.bavcSpec.Range t))}[
      p.bavcNodeOut t y ∈ W] ≤ W.card * (2 ^ (2 * p.lambda) : ℝ≥0∞)⁻¹ := by
  classical
  rcases t with iv | x
  · simp [bavcGraph] at ht
  · let := SampleableType.ofFintype p.H1Value
    change Pr{let y ← ($ᵗ p.H1Value : ProbComp p.H1Value)}[y.1 ∈ W] ≤ _
    rw [SampleableType.prEvent_uniformSample, Assay.card_byteString]
    have h2 : 8 * p.h1Bytes = 2 * p.lambda := by
      have := eight_mul_lambda_div hp
      simp only [ParamSet.h1Bytes]
      omega
    have hc : (Finset.univ.filter fun y : p.H1Value => y.1 ∈ W).card ≤ W.card :=
      Finset.card_le_card_of_injOn Subtype.val (fun y hy => by simpa using hy)
        (fun _ _ _ _ h => Subtype.ext h)
    rw [h2, ENNReal.div_eq_inv_mul, mul_comm]
    push_cast
    gcongr

/-- **Extractable binding of the VOLE commitment in the random-oracle model** (the
specification's Lemma 10.19): if the adversary makes at most `qc` hash queries to commit and
`qo` to open, so `Q = qc + qo + τ + 4` with the experiment's own, it opens to a response other
than the extracted one with probability at most `(τ + 1) Q² / 2^(2λ) + Q τ / 2^λ`. -/
theorem prEvent_bindingBreak_le (hp : p ∈ allParamSets) (hem : p.em = false) {σ : Type}
    (adv : BindingAdversary p σ) (hash5 : ByteArray → ByteArray) (t : Crt.Tables) {qc qo : ℕ}
    (hc : IsQueryBoundP adv.commit (fun t => t.isRight = true) qc)
    (ho : ∀ st, IsQueryBoundP (adv.opening st) (fun t => t.isRight = true) qo) :
    Pr{let z ← adv.experiment}[p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      (p.tau + 1) * ((qc + qo + p.tau + 4 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
        ((qc + qo + p.tau + 4 : ℕ) : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹) := by
  -- A break needs a graph-game win or a bad `H0` answer at the end; bound each on one run of
  -- both stages.
  set Q := qc + qo + p.tau + 4
  have hQ := adv.isQueryBoundP_stages hc ho
  set run := (simulateQ (tracedOracleImpl p.bavcSpec) adv.stages).run (∅, [])
  let GF : BindingAdversary.State p → Prop := fun s =>
    GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut s.2 ∧ graphCount bavcGraph s.2 ≤ Q
  let Bad : BindingAdversary.State p → Prop := fun s => s.1.HasBadAnswer p.uhashBad
  have hsupp : ∀ z ∈ support adv.experiment,
      p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 → GF z.2.2.2 ∨ Bad z.2.2.2 := by
    intro z hz hbr
    have hmem : z.2.2.2 ∈ support (Prod.snd <$> run) := by
      rw [← adv.map_experiment_eq, support_map]
      exact ⟨z, hz, rfl⟩
    rw [support_map] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    have hcnt := graphCount_le_of_mem_support_tracedOracleImpl bavcGraph
      (hQ.of_imp fun t ht => by rcases t with _ | _ <;> simp_all [bavcGraph]) (∅, []) hw
    simp only [graphCount, zero_add, hwz] at hcnt
    by_contra hn
    simp only [not_or, GF, not_and] at hn
    exact not_bindingBreak_of_mem_support hp adv hash5 t hz (fun h => hn.1 h hcnt) hn.2 hbr
  have hgf : Pr{let w ← run}[GF w.2] ≤
      (p.tau + 1) * (Q : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ := by
    have hk : ∀ t, bavcGraph t = true → (p.bavcNodeIn t).card ≤ p.tau + 1 := by
      rintro (_ | x) ht
      · simp [bavcGraph] at ht
      · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact Finset.card_image_le.trans (Finset.card_range _).le
    have := prEvent_graphFlag_le bavcGraph p.bavcNodeIn p.bavcNodeOut (Nat.le_add_left 1 _) hk
      _ (by simp) (prEvent_bavcNodeOut_mem_le hp) adv.stages Q
    simpa using this
  have hbad : Pr{let w ← run}[Bad w.2] ≤ (Q : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹) := by
    have e : Pr{let w ← run}[Bad w.2] =
        Pr{let w ← (simulateQ (unifFwdImpl p.bavcSpec + p.bavcSpec.randomOracle)
          adv.stages).run ∅}[w.2.HasBadAnswer p.uhashBad] := by
      rw [← tracedOracleImpl_run_proj_eq, prEvent_map]
      rfl
    rw [e]
    refine (prEvent_run_hasBadAnswer_le p.uhashBad (fun _ => p.tau * (2 ^ p.lambda)⁻¹)
      (prEvent_uhashBad_le hp hem) adv.stages hQ).trans ?_
    rw [ciSup_const]
  calc Pr{let z ← adv.experiment}[p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2]
      ≤ Pr{let z ← adv.experiment}[GF z.2.2.2 ∨ Bad z.2.2.2] :=
        prEvent_mono_of_support _ _ _ hsupp
    _ = Pr{let w ← run}[GF w.2 ∨ Bad w.2] := by
        rw [← prEvent_map adv.experiment (fun z => z.2.2.2) (fun s => GF s ∨ Bad s),
          adv.map_experiment_eq, prEvent_map]
    _ ≤ Pr{let w ← run}[GF w.2] + Pr{let w ← run}[Bad w.2] := prEvent_or_le _ _ _
    _ ≤ _ := add_le_add hgf hbad

end Probability

/-! ## FAEST-EM: an almost-injective PRG -/

section EvenMansour

variable {p : ParamSet}

/-- **A PRG output with two preimages** (the event of the specification's Definition 10.13): two
different keys of `λ/8` bytes whose `2λ` bits of output at `iv` and `tweak` are `y`. -/
def ParamSet.PrgCollides (p : ParamSet) (iv : ByteArray) (tweak : ℕ) (y : ByteArray) : Prop :=
  ∃ k k' : ByteArray, k.size = p.lambda / 8 ∧ k'.size = p.lambda / 8 ∧ k ≠ k' ∧
    p.prg k iv tweak (2 * (p.lambda / 8)) = y ∧ p.prg k' iv tweak (2 * (p.lambda / 8)) = y

/-- **A win in the almost-injectivity game** (the specification's Definition 10.13): the
adversary names an IV and tuples `(tweak_j, y_j)`, and wins if some `y_j` is a PRG output with
two preimages at that IV and tweak. The adversary need not know the preimages. -/
def ParamSet.InjectivityWin (p : ParamSet) (z : ByteArray × List (ℕ × ByteArray)) : Prop :=
  ∃ e ∈ z.2, p.PrgCollides z.1 e.1 e.2

/-- The tuples of a trace: for each `H1` input of the trace, each tree `i` and each leaf `j`,
the tweak `i + L - 1` of tree `i`'s leaf commitments and the input's block `j` of `comBytes`
bytes. -/
def ParamSet.leafTuples (p : ParamSet)
    (tr : List ((t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t)) : List (ℕ × ByteArray) :=
  (tr.filterMap fun e => e.1.getRight?).flatMap fun x =>
    (List.range p.tau).flatMap fun i => (List.range (p.width i)).map fun j =>
      (i + p.leaves - 1, x.extract (p.comBytes * j) (p.comBytes * (j + 1)))

/-- **In FAEST-EM, an ambiguous leaf commitment among the known inputs wins the
almost-injectivity game** with the trace's tuples: the seed is the key, so two seeds with one
commitment are two preimages of one PRG output. -/
theorem injectivityWin_leafTuples (hem : p.em = true)
    {tr : List ((t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t)} {iv uhash : ByteArray}
    (h : p.LeafAmbiguous (p.knownInputs tr) iv uhash) :
    p.InjectivityWin (iv, p.leafTuples tr) := by
  obtain ⟨i, hi, y, ⟨yv, hy⟩, j, hj, r, r', hr, hr', hc, hc', hne⟩ := h
  simp only [p.leafCommit_em hem] at hc hc' hne
  refine ⟨(i + p.leaves - 1, y.extract (p.comBytes * j) (p.comBytes * (j + 1))), ?_,
    r, r', hr, hr', hne, hc, hc'⟩
  simp only [ParamSet.leafTuples, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    List.mem_map]
  exact ⟨y, ⟨_, hy, rfl⟩, i, hi, j, hj, rfl⟩

namespace BindingAdversary

variable {σ : Type}

/-- **The almost-injectivity adversary of a binding adversary** (the specification's `B_t` in
the proof of Lemma 10.19 for FAEST-EM): it runs the commitment stage on the traced random oracle
and names the committed IV with the tuples of every `H1` input known then. It never inverts the
PRG. -/
noncomputable def injectivityAdversary (adv : BindingAdversary p σ) :
    ProbComp (ByteArray × List (ℕ × ByteArray)) :=
  (fun z => (z.1.2.1, p.leafTuples z.2.2)) <$>
    (simulateQ (tracedOracleImpl p.bavcSpec) adv.commitStage).run (∅, [])

end BindingAdversary

/-- **Extractable binding of the FAEST-EM VOLE commitment** (the specification's Lemma 10.19
for FAEST-EM): with `Q = qc + qo + τ + 4` hash queries as in `prEvent_bindingBreak_le`, an
opening other than the extracted response has probability at most `(τ + 1) Q² / 2^(2λ)` plus the
success of the named adversary `injectivityAdversary adv` in the almost-injectivity game of the
PRG (Definition 10.13). -/
theorem prEvent_bindingBreak_le_em (hp : p ∈ allParamSets) (hem : p.em = true) {σ : Type}
    (adv : BindingAdversary p σ) (hash5 : ByteArray → ByteArray) (t : Crt.Tables) {qc qo : ℕ}
    (hc : IsQueryBoundP adv.commit (fun t => t.isRight = true) qc)
    (ho : ∀ st, IsQueryBoundP (adv.opening st) (fun t => t.isRight = true) qo) :
    Pr{let z ← adv.experiment}[p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      (p.tau + 1) * ((qc + qo + p.tau + 4 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
        Pr{let z ← adv.injectivityAdversary}[p.InjectivityWin z] := by
  -- A break needs a graph-game win at the end or an ambiguous commitment at the commitment's
  -- time; the first as in `prEvent_bindingBreak_le`, the second is the adversary's win.
  set Q := qc + qo + p.tau + 4
  have hQ := adv.isQueryBoundP_stages hc ho
  set run := (simulateQ (tracedOracleImpl p.bavcSpec) adv.stages).run (∅, [])
  let GF : BindingAdversary.State p → Prop := fun s =>
    GraphFlag bavcGraph p.bavcNodeIn p.bavcNodeOut s.2 ∧ graphCount bavcGraph s.2 ≤ Q
  let LA : ByteArray → BindingAdversary.State p → Prop := fun iv s =>
    p.LeafAmbiguous (p.knownInputs s.2) iv (p.cacheHash0 s.1 iv)
  have hsupp : ∀ z ∈ support adv.experiment,
      p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 →
        GF z.2.2.2 ∨ LA z.1.2.1 z.2.2.1 := by
    intro z hz hbr
    have hmem : z.2.2.2 ∈ support (Prod.snd <$> run) := by
      rw [← adv.map_experiment_eq, support_map]
      exact ⟨z, hz, rfl⟩
    rw [support_map] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    have hcnt := graphCount_le_of_mem_support_tracedOracleImpl bavcGraph
      (hQ.of_imp fun t ht => by rcases t with _ | _ <;> simp_all [bavcGraph]) (∅, []) hw
    simp only [graphCount, zero_add, hwz] at hcnt
    by_contra hn
    simp only [not_or, GF, not_and] at hn
    exact not_bindingBreak_of_mem_support_of_not_leafAmbiguous hp adv hash5 t hz
      (fun h => hn.1 h hcnt) hn.2 hbr
  have hgf : Pr{let z ← adv.experiment}[GF z.2.2.2] ≤
      (p.tau + 1) * (Q : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ := by
    have hk : ∀ t, bavcGraph t = true → (p.bavcNodeIn t).card ≤ p.tau + 1 := by
      rintro (_ | x) ht
      · simp [bavcGraph] at ht
      · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact Finset.card_image_le.trans (Finset.card_range _).le
    have := prEvent_graphFlag_le bavcGraph p.bavcNodeIn p.bavcNodeOut (Nat.le_add_left 1 _) hk
      _ (by simp) (prEvent_bavcNodeOut_mem_le hp) adv.stages Q
    rw [← prEvent_map adv.experiment (fun z => z.2.2.2) GF, adv.map_experiment_eq, prEvent_map]
    simpa using this
  have hla : Pr{let z ← adv.experiment}[LA z.1.2.1 z.2.2.1] ≤
      Pr{let z ← adv.injectivityAdversary}[p.InjectivityWin z] := by
    -- The event reads only the commitment stage's output.
    unfold BindingAdversary.experiment
    refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _ (fun a => LA a.1.2.1 a.2) _
      fun a ha => prEvent_eq_zero_of_forall_mem_support _ _ fun y hy => ?_).trans ?_
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact ha
    · unfold BindingAdversary.injectivityAdversary
      rw [prEvent_map]
      exact prEvent_mono_of_support _ _ _ fun a _ h => injectivityWin_leafTuples hem h
  calc Pr{let z ← adv.experiment}[p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2]
      ≤ Pr{let z ← adv.experiment}[GF z.2.2.2 ∨ LA z.1.2.1 z.2.2.1] :=
        prEvent_mono_of_support _ _ _ hsupp
    _ ≤ Pr{let z ← adv.experiment}[GF z.2.2.2] +
        Pr{let z ← adv.experiment}[LA z.1.2.1 z.2.2.1] := prEvent_or_le _ _ _
    _ ≤ _ := add_le_add hgf hla

end EvenMansour

end FAEST
