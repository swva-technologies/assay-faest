/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.VerifierTranscript
public import FAEST.VoleBinding

/-!
# The verifier against random oracles

FAEST's verifier calls seven hash functions: `H0` and `H1` in the vector commitment, `H4` for
the initial vector, `H8` for `μ`, and `H9`, `H10`, `H11` for the challenges. This file models
them as random oracles on byte strings with outputs of the verifier's lengths
(`FAEST.ParamSet.byteSpec`): `H0`, `H1` as in `VoleBinding.lean` (`bavcSpec`), the others
indexed by a tag (`FAEST.HashTag`).

`FAEST.ParamSet.verifyQ` is the verifier making its hash calls as oracle queries: `μ`, `iv`,
the opening's `H0` and `H1` inputs, then the three challenges, each computed from the answers
before it. Against oracles that answer by fixed functions it is `verifyWith`
(`verifyQ_answerFn`). `FAEST.byteNmaExperiment` is the EUF-NMA experiment of the byte-level
signatures: draw a key pair, run a forger with the random oracles, and run the verifier on its
message and signature against the same oracles.

## Main definitions

* `FAEST.ParamSet.byteSpec` — the verifier's hash functions as random oracles.
* `FAEST.ParamSet.verifyQ` — the verifier with oracle queries.
* `FAEST.byteNmaExperiment` — the EUF-NMA experiment of the byte-level signatures.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp

/-- The hash functions other than `H0` and `H1`: `H4` (`iv`), `H8` (`μ`), `H9`, `H10`, `H11`
(`chall_1`, `chall_2`, `chall_3`). -/
inductive HashTag
  | iv
  | mu
  | chall1
  | chall2
  | chall3
  deriving DecidableEq

/-- The outputs of the tagged hash functions, at the verifier's lengths. -/
abbrev ParamSet.HashOut (p : ParamSet) : HashTag → Type
  | .iv => {b : ByteArray // b.size = ivBytes}
  | .mu => {b : ByteArray // b.size = 2 * (p.lambda / 8)}
  | .chall1 => p.Challenge
  | .chall2 => p.ChallengeRest
  | .chall3 => p.RawChallenge

/-- Each tagged hash has an output: the zero string. -/
instance (p : ParamSet) (tag : HashTag) : Nonempty (p.HashOut tag) := by
  cases tag <;> exact ⟨⟨⟨Array.replicate _ 0⟩, Array.size_replicate⟩⟩

instance (p : ParamSet) (tag : HashTag) : Fintype (p.HashOut tag) := by
  cases tag <;> exact inferInstance

/-- The tagged hash functions as oracles on byte strings. -/
abbrev ParamSet.restSpec (p : ParamSet) : OracleSpec (HashTag × ByteArray) :=
  fun q => p.HashOut q.1

/-- **The verifier's hash functions as random oracles**: `H0`, `H1`, then the tagged ones. -/
abbrev ParamSet.byteSpec (p : ParamSet) :
    OracleSpec ((ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) :=
  p.bavcSpec + p.restSpec

/-- Uniform answers of every oracle. -/
noncomputable instance ParamSet.sampleableByte (p : ParamSet) :
    ∀ t, SampleableType (p.byteSpec.Range t)
  | .inl t => p.sampleableBavc t
  | .inr q => SampleableType.ofFintype (p.HashOut q.1)

/-- A query to one of the verifier's hash functions. -/
abbrev ParamSet.byteQuery (p : ParamSet) (t : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) :
    OracleComp (unifSpec + p.byteSpec) (p.byteSpec.Range t) :=
  liftM ((unifSpec + p.byteSpec).query (.inr t))

/-! ## The verifier with oracle queries -/

/-- The verifier's view of the VOLE from the opening's commitment `h` and leaf seeds: `Δ`, `h`,
and the rows and masks the seeds commit to at `chall_3`. -/
def ParamSet.voleFromBavc (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)
    (iv chall3 c cMult h : ByteArray) (seeds : Array ByteArray) : VoleReconstruction :=
  let response := p.voleResponse hash5 t iv chall3 seeds c cMult
  ⟨matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda, h, response.1,
    response.2⟩

/-- **The reconstruction reads `H0` at `iv` and `H1` at the trees' commitments and at their
hashes' concatenation**, outside the Even–Mansour sets. -/
theorem voleReconstructWith_eq_voleFromBavc {p : ParamSet} (hem : p.em = false)
    (hash0 hash1 hash5 : ByteArray → ByteArray) (t : Crt.Tables)
    (iv chall3 decom c cMult : ByteArray) :
    p.voleReconstructWith hash0 hash1 hash5 t iv chall3 decom c cMult =
      (p.bavcKeys decom (p.decodeChallenge chall3) iv).map fun keys =>
        p.voleFromBavc hash5 t iv chall3 c cMult
          (hash1 (((List.range p.tau).map fun i =>
            hash1 (p.treeComs decom (p.decodeChallenge chall3) keys iv (hash0 iv) i)).foldl
              (· ++ ·) ByteArray.empty))
          (p.treeSeeds (p.decodeChallenge chall3) keys iv (hash0 iv)) := by
  -- `bavcReconstructWith_eq`, with `uhash = H0(iv)`.
  unfold ParamSet.voleReconstructWith
  rw [p.bavcReconstructWith_eq]
  simp only [hem, Bool.false_eq_true, ↓reduceIte, Option.map_map]
  rfl

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- **The verifier with oracle queries.** After the size and grinding checks: `μ = H8(pk ‖ msg)`,
`iv = H4(iv_pre ‖ μ)`, `H0(iv)`, `H1` of each tree's commitments and of their hashes, which give
the VOLE, then `chall_1`, `chall_2` and the hash compared with `chall_3`, each query computed
from the answers before it. -/
def ParamSet.verifyQ (pk msg sig : ByteArray) : OracleComp (unifSpec + p.byteSpec) Bool := do
  let s := p.sigFields sig
  if pk.size ≠ p.pkBytes ∨ sig.size ≠ p.sigBytes ∨ p.grindOk s.chall3 = false then
    return false
  let hidden := p.decodeChallenge s.chall3
  let mu ← p.byteQuery (.inr (.mu, p.pkIn pk ++ p.pkOut pk ++ msg))
  let iv ← p.byteQuery (.inr (.iv, s.ivPre ++ mu.1))
  let uhash ← p.byteQuery (.inl (.inl iv.1))
  match p.bavcKeys s.decom hidden iv.1 with
  | none => return false
  | some keys =>
    let ys ← (List.range p.tau).mapM fun i =>
      p.byteQuery (.inl (.inr (p.treeComs s.decom hidden keys iv.1 uhash.1 i)))
    let h ← p.byteQuery (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
    let vr := p.voleFromBavc hash5 t iv.1 s.chall3 s.c s.cMult h.1
      (p.treeSeeds hidden keys iv.1 uhash.1)
    let ch1 ← p.byteQuery (.inr (.chall1, mu.1 ++ vr.h ++ s.c ++ s.cMult ++ s.ivPre))
    let ch2 ← p.byteQuery (.inr (.chall2, ch1.1 ++ s.uTilde ++
      p.verifierDHash ch1.1 vr s.uTilde ++ s.d))
    let ch3 ← p.byteQuery (.inr (.chall3, ch2.1 ++
      bytesOf (p.verifierA0 pk ch2.1 vr s) (p.lambda / 8) ++ s.a1toi ++ s.ctr))
    return ch3.1 == s.chall3

/-- **The EUF-NMA experiment of the byte-level signatures**: draw a key pair, run the forger on
the public key with the random oracles, then the verifier on its message and signature against
the same oracles, and return the verdict. -/
noncomputable def byteNmaExperiment {W : Type} (gen : ProbComp (ByteArray × W))
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) :
    ProbComp Bool := do
  let (pk, _) ← gen
  (simulateQ p.byteSpec.romImpl (do
    let out ← forger pk
    p.verifyQ hash5 t pk out.1 out.2)).run' ∅

/-! ## The verifier's hash functions read from a cache -/

/-- The bytes of a tagged hash's output. -/
def ParamSet.outBytes (p : ParamSet) : (tag : HashTag) → p.HashOut tag → ByteArray
  | .iv, y => y.1
  | .mu, y => y.1
  | .chall1, y => y.1
  | .chall2, y => y.1
  | .chall3, y => y.1

/-- The length of a tagged hash's output. -/
def ParamSet.outLength (p : ParamSet) : HashTag → ℕ
  | .iv => ivBytes
  | .mu => 2 * (p.lambda / 8)
  | .chall1 => 8 * (p.lambda / 8) + 8
  | .chall2 => 3 * (p.lambda / 8) + 8
  | .chall3 => p.lambda / 8

/-- The `H0` and `H1` part of a cache. -/
def ParamSet.bavcCache (p : ParamSet) (c : p.byteSpec.QueryCache) : p.bavcSpec.QueryCache :=
  ⟨fun t => c (.inl t)⟩

/-- A tagged hash read from a cache (zero where not cached). -/
def ParamSet.cacheTagged (p : ParamSet) (c : p.byteSpec.QueryCache) (tag : HashTag)
    (x : ByteArray) : ByteArray :=
  match c (.inr (tag, x)) with
  | some y => p.outBytes tag y
  | none => ⟨Array.replicate (p.outLength tag) 0⟩

/-- **The verifier's hash functions read from a cache**, indexed as in `verifyWith`: `H0`, `H1`,
`H4` (`iv`), `H5` (given), `H8` (`μ`), `H9`, `H10` and `H11` (the challenges). -/
def ParamSet.cacheHashes (p : ParamSet) (hash5 : ByteArray → ByteArray) (c : p.byteSpec.QueryCache)
    :
    ℕ → ByteArray → ByteArray
  | 0 => p.cacheHash0 (p.bavcCache c)
  | 1 => p.cacheHash1 (p.bavcCache c)
  | 4 => p.cacheTagged c .iv
  | 5 => hash5
  | 8 => p.cacheTagged c .mu
  | 9 => p.cacheTagged c .chall1
  | 10 => p.cacheTagged c .chall2
  | _ => p.cacheTagged c .chall3

/-- A tagged hash read from a cache at a cached input is the cached answer. -/
theorem ParamSet.cacheTagged_of_eq (p : ParamSet) {c : p.byteSpec.QueryCache} {tag : HashTag}
    {x : ByteArray} {y : p.HashOut tag} (h : c (.inr (tag, x)) = some y) :
    p.cacheTagged c tag x = p.outBytes tag y := by
  unfold ParamSet.cacheTagged
  rw [h]

/-- Every output of `H10` read from a cache has the length of `chall_2`. -/
theorem ParamSet.size_cacheHashes_ten (p : ParamSet) (c : p.byteSpec.QueryCache) (x : ByteArray) :
    (p.cacheHashes hash5 c 10 x).size = 3 * (p.lambda / 8) + 8 := by
  show (p.cacheTagged c .chall2 x).size = _
  unfold ParamSet.cacheTagged
  split
  · next y _ => exact y.2
  · show (Array.replicate (p.outLength .chall2) (0 : UInt8)).size = _
    simp [ParamSet.outLength]

/-! ## Runs against a caching handler -/

section Caching

variable {p} {σ : Type} (impl : QueryImpl (unifSpec + p.byteSpec) (StateT σ ProbComp))
  (cacheOf : σ → p.byteSpec.QueryCache)

/-- A handler **caches** its answers in a cache it reads from its state: after a query, the
answer is cached at the query, and nothing cached before changes. -/
def Caches : Prop :=
  ∀ (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) (s : σ) z,
    z ∈ support ((impl (.inr q)).run s) →
      cacheOf z.2 q = some z.1 ∧ ∀ q' y, cacheOf s q' = some y → cacheOf z.2 q' = some y

variable {impl cacheOf}

/-- One query of a run against a caching handler. -/
theorem exists_of_mem_support_query_bind (himpl : Caches impl cacheOf) {α : Type}
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray))
    (k : p.byteSpec.Range q → OracleComp (unifSpec + p.byteSpec) α) (s : σ) {z : α × σ}
    (hz : z ∈ support ((simulateQ impl (p.byteQuery q >>= k)).run s)) :
    ∃ y s₁, cacheOf s₁ q = some y ∧
      (∀ q' y', cacheOf s q' = some y' → cacheOf s₁ q' = some y') ∧
      z ∈ support ((simulateQ impl (k y)).run s₁) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨y, s₁⟩, h₁, hz⟩ := hz
  have h₁' : (y, s₁) ∈ support ((impl (.inr q)).run s) := by
    simpa [ParamSet.byteQuery] using h₁
  exact ⟨y, s₁, (himpl q s _ h₁').1, (himpl q s _ h₁').2, hz⟩

/-- The `H1` queries over a list, against a caching handler. -/
theorem exists_of_mem_support_mapM_byteQuery (himpl : Caches impl cacheOf) {α : Type}
    (g : ℕ → ByteArray) : ∀ (l : List ℕ)
      (k : List p.H1Value → OracleComp (unifSpec + p.byteSpec) α) (s : σ) {z : α × σ},
      z ∈ support ((simulateQ impl
        ((l.mapM fun i => p.byteQuery (.inl (.inr (g i)))) >>= k)).run s) →
      ∃ (ys : List p.H1Value) (s' : σ),
        List.Forall₂ (fun i y => cacheOf s' (.inl (.inr (g i))) = some y) l ys ∧
        (∀ q' y', cacheOf s q' = some y' → cacheOf s' q' = some y') ∧
        z ∈ support ((simulateQ impl (k ys)).run s')
  | [], k, s, z, hz => by
    simp only [List.mapM_nil, pure_bind] at hz
    exact ⟨[], s, List.Forall₂.nil, fun _ _ h => h, hz⟩
  | a :: l, k, s, z, hz => by
    simp only [List.mapM_cons, bind_assoc, pure_bind] at hz
    obtain ⟨y, s₁, hy, hc₁, hz⟩ :=
      exists_of_mem_support_query_bind himpl (.inl (.inr (g a))) _ s hz
    obtain ⟨ys, s₂, h₂, hc₂, hz⟩ :=
      exists_of_mem_support_mapM_byteQuery himpl g l (fun ys => k (y :: ys)) s₁ hz
    exact ⟨y :: ys, s₂, List.Forall₂.cons (hc₂ _ _ hy) h₂, fun q' y' h => hc₂ q' y' (hc₁ q' y' h),
      hz⟩

end Caching


/-- **The verifier's queries are cached** in `c`: `μ`, `iv`, the `H1` inputs of the
reconstruction, and, for the reconstruction, the three challenges' inputs. -/
def ParamSet.VerifierCached (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)
    (c : p.byteSpec.QueryCache)
    (pk msg sig : ByteArray) : Prop :=
  let hash := p.cacheHashes hash5 c
  let s := p.sigFields sig
  let mu := p.verifierMu hash pk msg
  let iv := p.verifierIv hash mu s
  (c (.inr (.mu, p.pkIn pk ++ p.pkOut pk ++ msg))).isSome ∧
    (c (.inr (.iv, s.ivPre ++ mu))).isSome ∧ (c (.inl (.inl iv))).isSome ∧
    (∀ qs, p.bavcQueries (hash 0) (hash 1) s.decom (p.decodeChallenge s.chall3) iv = some qs →
      ∀ x ∈ qs, (c (.inl (.inr x))).isSome) ∧
    ∀ vr, p.voleReconstructWith (hash 0) (hash 1) (hash 5) t iv s.chall3 s.decom s.c s.cMult = some
        vr →
      let chall1 := p.verifierChall1 hash mu vr.h s
      let chall2 := p.verifierChall2 hash chall1 vr s
      (c (.inr (.chall1, mu ++ vr.h ++ s.c ++ s.cMult ++ s.ivPre))).isSome ∧
      (c (.inr (.chall2, chall1 ++ s.uTilde ++ p.verifierDHash chall1 vr s.uTilde ++ s.d))).isSome ∧
      (c (.inr (.chall3, chall2 ++ bytesOf (p.verifierA0 pk chall2 vr s) (p.lambda / 8) ++
        s.a1toi ++ s.ctr))).isSome

/-- **An accepting run of `verifyQ` against a caching handler** is an accepting run of `verifyWith`
on the hash functions read from the end cache, which caches every query of the verifier. -/
theorem verifyWith_of_mem_support_verifyQ (hem : p.em = false) {σ : Type}
    {impl : QueryImpl (unifSpec + p.byteSpec) (StateT σ ProbComp)}
    {cacheOf : σ → p.byteSpec.QueryCache} (himpl : Caches impl cacheOf) (pk msg sig : ByteArray)
    (s₀ : σ) {z : Bool × σ} (hz : z ∈ support ((simulateQ impl (p.verifyQ hash5 t pk msg sig)).run
        s₀))
    (htrue : z.1 = true) :
    p.verifyWith t (p.cacheHashes hash5 (cacheOf z.2)) pk msg sig = true ∧
      p.VerifierCached hash5 t (cacheOf z.2) pk msg sig := by
  -- Walk the queries: each answer is cached at the end, so the cached hashes are the answers.
  classical
  unfold ParamSet.verifyQ at hz
  by_cases hchk : pk.size ≠ p.pkBytes ∨ sig.size ≠ p.sigBytes ∨
      p.grindOk (p.sigFields sig).chall3 = false
  · simp only [hchk, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz] at htrue
  simp only [hchk, ↓reduceIte] at hz
  obtain ⟨mu, s₁, hmu, hc₁, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨iv, s₂, hiv, hc₂, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨uh, s₃, huh, hc₃, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  rcases hk : p.bavcKeys (p.sigFields sig).decom (p.decodeChallenge (p.sigFields sig).chall3)
    iv.1 with _ | keys
  · simp only [hk, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz] at htrue
  simp only [hk] at hz
  obtain ⟨ys, s₄, hys, hc₄, hz⟩ := exists_of_mem_support_mapM_byteQuery himpl _ _ _ _ hz
  obtain ⟨h, s₅, hh, hc₅, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  generalize hvrdef : p.voleFromBavc hash5 t iv.1 (p.sigFields sig).chall3 (p.sigFields sig).c
    (p.sigFields sig).cMult h.1 (p.treeSeeds (p.decodeChallenge (p.sigFields sig).chall3) keys
      iv.1 uh.1) = vr at hz
  obtain ⟨ch1, s₆, hch1, hc₆, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨ch2, s₇, hch2, hc₇, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  obtain ⟨ch3, s₈, hch3, hc₈, hz⟩ := exists_of_mem_support_query_bind himpl _ _ _ hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have m₇ : ∀ q y, cacheOf s₇ q = some y → cacheOf s₈ q = some y := hc₈
  have m₆ : ∀ q y, cacheOf s₆ q = some y → cacheOf s₈ q = some y := fun q y h => m₇ _ _ (hc₇ _ _ h)
  have m₅ : ∀ q y, cacheOf s₅ q = some y → cacheOf s₈ q = some y := fun q y h => m₆ _ _ (hc₆ _ _ h)
  have m₄ : ∀ q y, cacheOf s₄ q = some y → cacheOf s₈ q = some y := fun q y h => m₅ _ _ (hc₅ _ _ h)
  have m₃ : ∀ q y, cacheOf s₃ q = some y → cacheOf s₈ q = some y := fun q y h => m₄ _ _ (hc₄ _ _ h)
  have m₂ : ∀ q y, cacheOf s₂ q = some y → cacheOf s₈ q = some y := fun q y h => m₃ _ _ (hc₃ _ _ h)
  have m₁ : ∀ q y, cacheOf s₁ q = some y → cacheOf s₈ q = some y := fun q y h => m₂ _ _ (hc₂ _ _ h)
  have e8 : p.verifierMu (p.cacheHashes hash5 (cacheOf s₈)) pk msg = mu.1 :=
    p.cacheTagged_of_eq (m₁ _ _ hmu)
  have e4 : p.verifierIv (p.cacheHashes hash5 (cacheOf s₈)) mu.1 (p.sigFields sig) = iv.1 :=
    p.cacheTagged_of_eq (m₂ _ _ hiv)
  have e0 : p.cacheHashes hash5 (cacheOf s₈) 0 iv.1 = uh.1 := p.cacheHash0_of_eq (m₃ _ _ huh)
  have hysv : ys.map Subtype.val = (List.range p.tau).map fun i =>
      p.cacheHashes hash5 (cacheOf s₈) 1 (p.treeComs (p.sigFields sig).decom
        (p.decodeChallenge (p.sigFields sig).chall3) keys iv.1 uh.1 i) := by
    have h' : List.Forall₂ (fun a b => a = b) ((List.range p.tau).map fun i =>
        p.cacheHashes hash5 (cacheOf s₈) 1 (p.treeComs (p.sigFields sig).decom
          (p.decodeChallenge (p.sigFields sig).chall3) keys iv.1 uh.1 i))
        (ys.map Subtype.val) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hys.imp fun i y' h => p.cacheHash1_of_eq (m₄ _ _ h)
    rw [List.forall₂_eq_eq_eq] at h'
    exact h'.symm
  have e1 :
      p.cacheHashes hash5 (cacheOf s₈) 1 ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty) =
          h.1 :=
    p.cacheHash1_of_eq (m₅ _ _ hh)
  have hvr : p.voleReconstructWith (p.cacheHashes hash5 (cacheOf s₈) 0) (p.cacheHashes hash5
      (cacheOf s₈) 1)
      (p.cacheHashes hash5 (cacheOf s₈) 5) t
      iv.1 (p.sigFields sig).chall3 (p.sigFields sig).decom (p.sigFields sig).c
      (p.sigFields sig).cMult = some vr := by
    have e5 : p.cacheHashes hash5 (cacheOf s₈) 5 = hash5 := rfl
    rw [voleReconstructWith_eq_voleFromBavc hem, hk, e0, e5]
    simp only [Option.map_some, ← hysv, e1, hvrdef]
  have e9 : p.verifierChall1 (p.cacheHashes hash5 (cacheOf s₈)) mu.1 vr.h (p.sigFields sig) = ch1.1
      := by
    show p.cacheTagged (cacheOf s₈) .chall1 _ = _
    exact p.cacheTagged_of_eq (m₆ _ _ hch1)
  have e10 : p.verifierChall2 (p.cacheHashes hash5 (cacheOf s₈)) ch1.1 vr (p.sigFields sig) = ch2.1
      := by
    show p.cacheTagged (cacheOf s₈) .chall2 _ = _
    exact p.cacheTagged_of_eq (m₇ _ _ hch2)
  have e11 : p.cacheHashes hash5 (cacheOf s₈) 11 (ch2.1 ++
      bytesOf (p.verifierA0 pk ch2.1 vr (p.sigFields sig)) (p.lambda / 8) ++
      (p.sigFields sig).a1toi ++ (p.sigFields sig).ctr) = ch3.1 := by
    show p.cacheTagged (cacheOf s₈) .chall3 _ = _
    exact p.cacheTagged_of_eq hch3
  simp only [not_or, ne_eq, not_not, Bool.not_eq_false] at hchk
  obtain ⟨hpk, hsig, hgrind⟩ := hchk
  have h3 : ch3.1 = (p.sigFields sig).chall3 := by simpa using htrue
  refine ⟨(verifyWith_eq_true_iff p t _ pk msg sig).2
    ⟨hpk, hsig, hgrind, vr, by rw [e8, e4]; exact hvr, by rw [e8, e9, e10, e11, h3]⟩, ?_⟩
  refine ⟨by simp [m₁ _ _ hmu], by rw [e8]; simp [m₂ _ _ hiv], by rw [e8, e4]; simp [m₃ _ _ huh],
    fun qs hqs x hx => ?_, fun vr' hvr' => ?_⟩
  · rw [e8, e4] at hqs
    simp only [ParamSet.bavcQueries, hk, hem, Bool.false_eq_true, ↓reduceIte, e0,
      Option.map_some, Option.some.injEq] at hqs
    subst hqs
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [← hysv]
      simp [m₅ _ _ hh]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y', hy'⟩ := ((List.forall₂_and_left
        (p := fun i => ∃ y, cacheOf s₄ (.inl (.inr (p.treeComs (p.sigFields sig).decom
          (p.decodeChallenge (p.sigFields sig).chall3) keys iv.1 uh.1 i))) = some y) _ _).1
        (hys.imp fun _ _ hr => ⟨⟨_, hr⟩, hr⟩)).1 _ hi
      simpa using congrArg Option.isSome (m₄ _ _ hy')
  · rw [e8, e4, hvr, Option.some.injEq] at hvr'
    subst hvr'
    dsimp only
    rw [e8, e9, e10]
    exact ⟨by simp [m₆ _ _ hch1], by simp [m₇ _ _ hch2], by simp [hch3]⟩


end FAEST
