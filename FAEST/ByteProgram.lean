/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteSalt
public import Assay.RandomOracle.SignerHop
public import Assay.BinaryField.Bytes

/-!
# Programming the challenges

Once `H3` is a private random oracle for each signature (`FAEST.ByteSalt`), the signer's queries to
the challenge hashes `H2_1`, `H2_2` and `H2_3` are at points the adversary cannot predict: the
`H2_1` query ends with the fresh `iv_pre`, the `H2_2` query begins with the fresh `chall_1`, and
the grinding queries to `H2_3` begin with the fresh `chall_2`. So the signer may sample these
answers itself and write them over the cache.

## Main definitions

* `FAEST.ParamSet.realSignImpl` — the signer's oracles: the shared random oracle, `H3` uniform.
* `FAEST.ParamSet.progSignImpl` — the same, but the challenge hashes sampled and written over the
  cache.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Assay.RandomOracle

variable (p : ParamSet) (t : Crt.Tables)

/-- A query to a challenge hash `H2_1`, `H2_2` or `H2_3`. -/
def isChallQuery : ((ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) → Bool
  | .inr (.chall1, _) | .inr (.chall2, _) | .inr (.chall3, _) => true
  | _ => false

/-- **The signer's oracles** once `H3` is private: uniform sampling, the shared random oracle
on the cache, and `H3` uniform. -/
noncomputable def ParamSet.realSignImpl :
    QueryImpl (unifSpec + p.cmaSpec) (StateT p.byteSpec.QueryCache ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun c => (fun u => (u, c)) <$> (unifSpec.query n : ProbComp _)
    | .inr (.inl q) => p.byteSpec.randomOracle q
    | .inr (.inr _) => StateT.mk fun c => (fun u => (u, c)) <$> ($ᵗ p.RandValue)⟩

/-- A hash query of the programming signer: a challenge hash sampled and written over the cache,
any other hash from the random oracle. -/
noncomputable def ParamSet.progQuery (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) :
    StateT p.byteSpec.QueryCache ProbComp (p.byteSpec.Range q) :=
  if isChallQuery q then
    StateT.mk fun c => (fun u => (u, c.cacheQuery q u)) <$> ($ᵗ p.byteSpec.Range q)
  else p.byteSpec.randomOracle q

/-- **The programming signer's oracles**: `realSignImpl`, except that each challenge hash is
sampled and written over the cache, whatever the cache held there. -/
noncomputable def ParamSet.progSignImpl :
    QueryImpl (unifSpec + p.cmaSpec) (StateT p.byteSpec.QueryCache ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun c => (fun u => (u, c)) <$> (unifSpec.query n : ProbComp _)
    | .inr (.inl q) => p.progQuery q
    | .inr (.inr _) => StateT.mk fun c => (fun u => (u, c)) <$> ($ᵗ p.RandValue)⟩

section generic

variable {m : Type → Type} [Monad m]

/-- The batch vector commitment asks no challenge hash. -/
theorem ParamSet.bavcCommitBy_congr {byteQ byteQ' : (q : _) → m (p.byteSpec.Range q)}
    (h : ∀ q, isChallQuery q = false → byteQ q = byteQ' q) (rootKey iv : ByteArray) :
    p.bavcCommitBy byteQ rootKey iv = p.bavcCommitBy byteQ' rootKey iv := by
  have hl : ∀ x, byteQ (.inl x) = byteQ' (.inl x) := fun x => h _ rfl
  unfold ParamSet.bavcCommitBy
  simp only [hl]

/-- The commitment phase asks no challenge hash. -/
theorem ParamSet.commitBy_congr {byteQ byteQ' : (q : _) → m (p.byteSpec.Range q)}
    (h : ∀ q, isChallQuery q = false → byteQ q = byteQ' q) (h3 : ByteArray → m p.RandValue)
    (sk msg : ByteArray) :
    p.commitBy byteQ h3 sk msg = p.commitBy byteQ' h3 sk msg := by
  have hmu : ∀ x, byteQ (.inr (.mu, x)) = byteQ' (.inr (.mu, x)) := fun x => h _ rfl
  have hiv : ∀ x, byteQ (.inr (.iv, x)) = byteQ' (.inr (.iv, x)) := fun x => h _ rfl
  unfold ParamSet.commitBy
  simp only [hmu, hiv, p.bavcCommitBy_congr h]

end generic

section simulate

variable {n : Type → Type} [Monad n] [LawfulMonad n] (impl : QueryImpl (unifSpec + p.cmaSpec) n)

/-- The commitment phase commutes with simulating its queries. -/
theorem ParamSet.simulateQ_commitBy (sk msg : ByteArray) :
    simulateQ impl (p.commitBy p.cmaQuery p.randQuery sk msg) =
      p.commitBy (fun q => simulateQ impl (p.cmaQuery q))
        (fun x => simulateQ impl (p.randQuery x)) sk msg := by
  unfold ParamSet.commitBy ParamSet.bavcCommitBy
  cases p.em <;> simp [List.mapM_map, Function.comp_def]

/-- Grinding commutes with simulating its queries. -/
theorem ParamSet.simulateQ_grindBy' (bavc : Bavc) (pre3 : ByteArray) : ∀ fuel ctr,
    simulateQ impl (p.grindBy p.cmaQuery bavc pre3 fuel ctr) =
      p.grindBy (fun q => simulateQ impl (p.cmaQuery q)) bavc pre3 fuel ctr
  | 0, _ => by simp [ParamSet.grindBy]
  | fuel + 1, ctr => by
    simp only [ParamSet.grindBy, simulateQ_bind]
    refine bind_congr fun chall3 => ?_
    split <;> simp [ParamSet.simulateQ_grindBy' bavc pre3 fuel (ctr + 1)]

/-- The challenge phase commutes with simulating its queries. -/
theorem ParamSet.simulateQ_respondBy (sk : ByteArray)
    (cm : ByteArray × ByteArray × ByteArray × Bavc) :
    simulateQ impl (p.respondBy t p.cmaQuery sk cm) =
      p.respondBy t (fun q => simulateQ impl (p.cmaQuery q)) sk cm := by
  unfold ParamSet.respondBy
  simp [p.simulateQ_grindBy' impl]

end simulate

/-- The programming signer runs the commitment phase as the real one does. -/
theorem ParamSet.simulateQ_progSignImpl_commitBy (sk msg : ByteArray) :
    simulateQ p.progSignImpl (p.commitBy p.cmaQuery p.randQuery sk msg) =
      simulateQ p.realSignImpl (p.commitBy p.cmaQuery p.randQuery sk msg) := by
  rw [p.simulateQ_commitBy, p.simulateQ_commitBy]
  refine (p.commitBy_congr (byteQ' := fun q => simulateQ p.realSignImpl (p.cmaQuery q))
    (fun q hq => ?_) _ sk msg).trans rfl
  simp [ParamSet.progSignImpl, ParamSet.realSignImpl, ParamSet.progQuery, hq]

/-- `realSignImpl` with every challenge hash answered by a default value, the cache untouched:
the commitment phase cannot tell them apart, and it never changes the challenge entries. -/
noncomputable def ParamSet.commitSignImpl :
    QueryImpl (unifSpec + p.cmaSpec) (StateT p.byteSpec.QueryCache ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun c => (fun u => (u, c)) <$> (unifSpec.query n : ProbComp _)
    | .inr (.inl q) => if isChallQuery q then pure (Classical.arbitrary _)
      else p.byteSpec.randomOracle q
    | .inr (.inr _) => StateT.mk fun c => (fun u => (u, c)) <$> ($ᵗ p.RandValue)⟩

/-- **The commitment phase leaves the challenge entries of the cache alone.** -/
theorem ParamSet.challEntries_of_mem_support_commitBy (sk msg : ByteArray)
    (c : p.byteSpec.QueryCache) (z)
    (hz : z ∈ support ((simulateQ p.realSignImpl (p.commitBy p.cmaQuery p.randQuery sk msg)).run c))
    (q) (hq : isChallQuery q = true) : z.2 q = c q := by
  have heq : simulateQ p.realSignImpl (p.commitBy p.cmaQuery p.randQuery sk msg) =
      simulateQ p.commitSignImpl (p.commitBy p.cmaQuery p.randQuery sk msg) := by
    rw [p.simulateQ_commitBy, p.simulateQ_commitBy]
    refine (p.commitBy_congr (byteQ' := fun q => simulateQ p.commitSignImpl (p.cmaQuery q))
      (fun q hq => ?_) _ sk msg).trans rfl
    simp [ParamSet.commitSignImpl, ParamSet.realSignImpl, hq]
  rw [heq] at hz
  refine OracleComp.simulateQ_run_preserves_inv_of_query p.commitSignImpl
    (fun s => ∀ q, isChallQuery q = true → s q = c q) ?_ _ c (fun _ _ => rfl) z hz q hq
  rintro (n | q' | x) s hs y hy q hq
  · simp only [ParamSet.commitSignImpl, StateT.run_mk, support_map] at hy
    obtain ⟨_, -, rfl⟩ := hy
    exact hs q hq
  · by_cases hc : isChallQuery q' = true
    · simp only [ParamSet.commitSignImpl, hc, ite_true, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hy
      subst hy
      exact hs q hq
    · simp only [ParamSet.commitSignImpl, hc, ite_false, Bool.false_eq_true,
        randomOracle.run_eq] at hy
      have hne : q ≠ q' := fun h => hc (h ▸ hq)
      rcases hs' : s q' with _ | u
      · rw [hs'] at hy
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨u, -, rfl⟩ := hy
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hs q hq
      · rw [hs'] at hy
        simp only [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact hs q hq
  · simp only [ParamSet.commitSignImpl, StateT.run_mk, support_map] at hy
    obtain ⟨_, -, rfl⟩ := hy
    exact hs q hq

/-! ## Grinding -/

open MeasureTheory

/-- A uniform bound on the continuations over the support of a common prefix bounds the total
variation after it. -/
theorem measureETVDist_bind_le_of_mem_support {α β : Type} [MeasurableSpace β] (oa : ProbComp α)
    (f g : α → ProbComp β) {δ : ENNReal}
    (h : ∀ a ∈ support oa, measureETVDist (f a) (g a) ≤ δ) :
    measureETVDist (oa >>= f) (oa >>= g) ≤ δ :=
  calc measureETVDist (oa >>= f) (oa >>= g)
      ≤ ∑' x, Pr{let y ← oa}[y = x] * measureETVDist (f x) (g x) :=
        OracleComp.measureETVDist_bind_left_le_tsum oa f g
    _ ≤ ∑' x, Pr{let y ← oa}[y = x] * δ := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support oa
        · exact mul_le_mul' le_rfl (h x hx)
        · rw [prEvent_eq_zero_of_not_mem_support _ hx]
          simp
    _ = δ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

open Classical in
/-- The total variation after a common prefix is at most the probability of an event of the
prefix plus a bound on the continuations off that event. -/
theorem measureETVDist_bind_le_prEvent_add {α β : Type} [MeasurableSpace β] (oa : ProbComp α)
    (f g : α → ProbComp β) (E : α → Prop) {δ : ENNReal}
    (h : ∀ a ∈ support oa, ¬ E a → measureETVDist (f a) (g a) ≤ δ) :
    measureETVDist (oa >>= f) (oa >>= g) ≤ Pr{let a ← oa}[E a] + δ :=
  calc measureETVDist (oa >>= f) (oa >>= g)
      ≤ ∑' x, Pr{let y ← oa}[y = x] * measureETVDist (f x) (g x) :=
        OracleComp.measureETVDist_bind_left_le_tsum oa f g
    _ ≤ ∑' x, ((if E x then Pr{let y ← oa}[y = x] else 0) + Pr{let y ← oa}[y = x] * δ) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support oa
        · by_cases hE : E x
          · simp only [hE, ↓reduceIte]
            exact (mul_le_of_le_one_right' (measureETVDist_le_one _ _)).trans le_self_add
          · simp only [hE, ↓reduceIte, zero_add]
            exact mul_le_mul' le_rfl (h x hx hE)
        · rw [prEvent_eq_zero_of_not_mem_support _ hx]
          simp
    _ = Pr{let a ← oa}[E a] + δ := by
        rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul,
          prEvent_eq_tsum_ite]

/-- The keys under `tag` that the cache holds, read through `proj`. -/
def cachedUnder (s : p.byteSpec.QueryCache) (tag : HashTag) (proj : ByteArray → ByteArray) :
    Set ByteArray :=
  {v | ∃ x, (s (.inr (tag, x))).isSome ∧ proj x = v}

/-- The inputs cached under a tag are at most the cache's entries. -/
theorem encard_cachedUnder_le (s : p.byteSpec.QueryCache) (tag : HashTag)
    (proj : ByteArray → ByteArray) : (cachedUnder p s tag proj).encard ≤ s.toSet.encard := by
  have hsub : cachedUnder p s tag proj ⊆
      (fun z : (q : _) × p.byteSpec.Range q => match z.1 with
        | .inr (_, x) => proj x
        | .inl _ => ByteArray.empty) '' s.toSet := by
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
    exact ⟨⟨.inr (tag, x), u⟩, hu, rfl⟩
  exact (Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)

/-- A uniform value, read injectively as a byte string, lies in a set of byte strings with
probability at most the set's size over the number of values. -/
theorem prEvent_uniform_mem_le {V : Type} [Fintype V] [SampleableType V] (f : V → ByteArray)
    (hf : Function.Injective f) (B : Set ByteArray) :
    Pr{let v ← ($ᵗ V)}[f v ∈ B] ≤ (B.encard : ENNReal) / Fintype.card V := by
  let : MeasurableSpace V := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have hpre : ({x | f x ∈ B} : Set V).encard ≤ B.encard := by
    rw [← hf.encard_image]
    exact Set.encard_le_encard (Set.image_subset_iff.2 fun x hx => hx)
  cases hn : B.encard using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top]
    rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
    exact le_top
  | coe n =>
    refine (SampleableType.evalDist_uniformSample_le_of_encard_le _ n (hpre.trans hn.le)).trans ?_
    simp

/-- The last `n` bytes of a uniform byte string of length `m + n` lie in a set `B` with probability
at most `|B| / 2^(8n)`. -/
theorem prEvent_uniform_suffix_mem_le (m n : ℕ) [SampleableType {b : ByteArray // b.size = m + n}]
    (B : Set ByteArray) :
    Pr{let v ← ($ᵗ {b : ByteArray // b.size = m + n})}[v.1.extract m (m + n) ∈ B] ≤
      (B.encard : ENNReal) / 2 ^ (8 * n) := by
  let : MeasurableSpace {b : ByteArray // b.size = m + n} := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  set e := Assay.byteStringAppendEquiv m n
  set T : Set {b : ByteArray // b.size = n} := Subtype.val ⁻¹' B
  have hT : T.encard ≤ B.encard := by
    rw [← Subtype.val_injective.encard_image]
    exact Set.encard_le_encard (Set.image_subset_iff.2 fun x hx => hx)
  have hS : ({v | v.1.extract m (m + n) ∈ B} : Set {b : ByteArray // b.size = m + n}).encard =
      ((Set.univ : Set {b : ByteArray // b.size = m}) ×ˢ T).encard := by
    have hpre : ({v | v.1.extract m (m + n) ∈ B} : Set {b : ByteArray // b.size = m + n}) =
        e ⁻¹' ((Set.univ : Set {b : ByteArray // b.size = m}) ×ˢ T) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, T]
      rfl
    rw [hpre, Set.encard_preimage_of_injective_subset_range e.injective (by simp)]
  rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card, Assay.card_byteString] at hS
  cases hn : B.encard using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top]
    rw [ENNReal.top_div_of_ne_top (by simp)]
    exact le_top
  | coe k =>
    refine (SampleableType.evalDist_uniformSample_le_of_encard_le _ (2 ^ (8 * m) * k)
      (hS.le.trans ?_)).trans ?_
    · rw [Nat.cast_mul]
      gcongr
      exact hT.trans hn.le
    · rw [Assay.card_byteString, mul_add, pow_add]
      push_cast
      rw [ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

/-- A grinding counter as four bytes. -/
theorem size_u32le (j : ℕ) : (u32le j).size = 4 := Assay.size_toLE _ _

/-- Counters below `2^32` have distinct 32-bit little-endian encodings. -/
theorem u32le_injective {i j : ℕ} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (h : u32le i = u32le j) :
    i = j := by
  have hi' := Assay.ofLE_toLE (x := i % 2 ^ 32) (len := 4) (by omega)
  have hj' := Assay.ofLE_toLE (x := j % 2 ^ 32) (len := 4) (by omega)
  simp only [u32le, bytesOf] at h
  rw [h] at hi'
  omega

/-- The grinding query at counter `j`. -/
abbrev grindPoint (pre3 : ByteArray) (j : ℕ) : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) :=
  .inr (.chall3, pre3 ++ u32le j)

open Classical in
/-- **Grinding with the challenges programmed.** From counter `ctr`, the real and the programming
grinding differ only if a grinding query of the run was already in the cache. -/
theorem ParamSet.measureETVDist_grindBy_le (bavc : Bavc) (pre3 : ByteArray) :
    ∀ fuel ctr, ctr + fuel ≤ 2 ^ 32 → ∀ s : p.byteSpec.QueryCache,
      letI : MeasurableSpace (Option (ByteArray × ByteArray × ℕ) × p.byteSpec.QueryCache) := ⊤
      measureETVDist ((p.grindBy (fun q => p.byteSpec.randomOracle q) bavc pre3 fuel ctr).run s)
        ((p.grindBy p.progQuery bavc pre3 fuel ctr).run s) ≤
        if ∃ j, ctr ≤ j ∧ j < ctr + fuel ∧ (s (grindPoint pre3 j)).isSome then 1 else 0
  | 0, ctr, _, s => by simp [ParamSet.grindBy]
  | fuel + 1, ctr, hfuel, s => by
    let : MeasurableSpace (Option (ByteArray × ByteArray × ℕ) × p.byteSpec.QueryCache) := ⊤
    by_cases hhit : (s (grindPoint pre3 ctr)).isSome
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨ctr, le_rfl, by omega, hhit⟩ :
        ∃ j, ctr ≤ j ∧ j < ctr + (fuel + 1) ∧ (s (grindPoint pre3 j)).isSome))]
      exact measureETVDist_le_one _ _
    · have hnone : s (grindPoint pre3 ctr) = none := by simpa using hhit
      simp only [ParamSet.grindBy, StateT.run_bind]
      have hstep : (p.progQuery (grindPoint pre3 ctr)).run s =
          (p.byteSpec.randomOracle (grindPoint pre3 ctr)).run s := by
        have hc : isChallQuery (grindPoint pre3 ctr) = true := rfl
        rw [randomOracle.run_eq, hnone, ParamSet.progQuery,
          ite_eq_left_of_eq_true _ _ (eq_true hc), StateT.run_mk,
          map_eq_bind_pure_comp]
        rfl
      rw [hstep]
      refine measureETVDist_bind_le_of_mem_support _ _ _ fun z hz => ?_
      rw [randomOracle.run_eq, hnone] at hz
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      dsimp only
      split
      · simp
      · refine (ParamSet.measureETVDist_grindBy_le bavc pre3 fuel (ctr + 1) (by omega) _).trans ?_
        split_ifs with h₁ h₂ <;> simp
        obtain ⟨j, hj₁, hj₂, hj⟩ := h₁
        refine absurd ⟨j, by omega, by omega, ?_⟩ h₂
        have hne : grindPoint pre3 j ≠ grindPoint pre3 ctr := by
          intro h
          simp only [grindPoint, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
          have := (Assay.Kat.Bytes.append_inj_of_size_eq_right h (by simp [size_u32le])).2
          exact absurd (u32le_injective (by omega) (by omega) this) (by omega)
        rwa [QueryCache.cacheQuery_of_ne _ _ hne] at hj

/-! ## The challenge phase -/

section generic

variable {m : Type → Type} [Monad m] (byteQ : (q : _) → m (p.byteSpec.Range q))

/-- **The shape of the challenge phase**: `H2_1` at `P1`, `H2_2` at `P2 chall_1`, grinding from
`pre3 chall_1 chall_2`, and the signature from the answers. -/
def ParamSet.challengePhase (P1 : ByteArray) (P2 : p.Challenge → ByteArray) (bavc : Bavc)
    (pre3 : p.Challenge → p.ChallengeRest → ByteArray)
    (fin : p.Challenge → p.ChallengeRest → Option (ByteArray × ByteArray × ℕ) → ByteArray) :
    m ByteArray := do
  let c1 ← byteQ (.inr (.chall1, P1))
  let c2 ← byteQ (.inr (.chall2, P2 c1))
  let out ← p.grindBy byteQ bavc (pre3 c1 c2) grindFuel 0
  return fin c1 c2 out

end generic

/-- The signer's `H2_1` query, from the commitment phase's output. -/
def ParamSet.chall1Point (cm : ByteArray × ByteArray × ByteArray × Bavc) :
    (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) :=
  let vc := p.voleCommitOf (p.shakeHash 5) t (cm.2.1.extract 0 (p.lambda / 8)) cm.2.2.1 cm.2.2.2
  .inr (.chall1, cm.1 ++ vc.bavc.h ++ vc.c ++ vc.cMult ++
    cm.2.1.extract (p.lambda / 8) (p.lambda / 8 + ivBytes))

/-- The challenge phase of signing has the shape `challengePhase`. -/
theorem ParamSet.respondBy_eq_challengePhase {m : Type → Type} [Monad m]
    (byteQ : (q : _) → m (p.byteSpec.Range q)) (sk : ByteArray)
    (cm : ByteArray × ByteArray × ByteArray × Bavc) :
    p.respondBy t byteQ sk cm =
      let lb := p.lambda / 8
      let owfIn := sk.extract 0 p.owfInputBytes
      let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
      let owfOut := owf p owfKey owfIn
      let witness := p.extendWitness owfKey owfIn
      let vc := p.voleCommitOf (p.shakeHash 5) t (cm.2.1.extract 0 lb) cm.2.2.1 cm.2.2.2
      let ivPre := cm.2.1.extract lb (lb + ivBytes)
      let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
      let uTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (uBits ++ vc.uBar))
      let vTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (vc.vRows ++ vc.vBar))
      let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
      let a := fun c2 : p.ChallengeRest =>
        p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut c2.1
      let a1toi := fun c2 : p.ChallengeRest => p.elemsBytes ((a c2).extract 1 7)
      p.challengePhase byteQ
        (cm.1 ++ vc.bavc.h ++ vc.c ++ vc.cMult ++ ivPre)
        (fun c1 => c1.1 ++ uTilde c1 ++ vTilde c1 ++ d) vc.bavc
        (fun _ c2 => c2.1 ++ bytesOf (a c2)[0]! lb ++ a1toi c2)
        (fun c1 c2 out => match out with
          | some (decom, chall3, ctr) =>
            vc.c ++ vc.cMult ++ uTilde c1 ++ d ++ a1toi c2 ++ decom ++ chall3 ++ ivPre ++ u32le ctr
          | none => ByteArray.empty) :=
  rfl

/-- A challenge hash not yet in the cache: the programming signer answers it as the random
oracle does. -/
theorem ParamSet.progQuery_run_of_none {q} (hq : isChallQuery q = true)
    {s : p.byteSpec.QueryCache} (hs : s q = none) :
    (p.progQuery q).run s = (p.byteSpec.randomOracle q).run s := by
  rw [randomOracle.run_eq, hs, ParamSet.progQuery, ite_eq_left_of_eq_true _ _ (eq_true hq),
    StateT.run_mk, map_eq_bind_pure_comp]
  rfl

/-- A fresh query's answer, under `romImpl`'s step, lies in `B` with probability at most
`|B|` over the number of answers. -/
theorem ParamSet.prEvent_randomOracle_chall1_le (x : ByteArray) {s : p.byteSpec.QueryCache}
    (hs : s (.inr (.chall1, x)) = none) (B : Set ByteArray) :
    Pr{let z ← (p.byteSpec.randomOracle (.inr (.chall1, x))).run s}[
      (z.1 : p.Challenge).1 ∈ B] ≤ (B.encard : ENNReal) / Fintype.card (p.byteSpec.Range (.inr (.chall1, x))) := by
  rw [randomOracle.run_eq, hs]
  simp only [bind_pure_comp, prEvent_map]
  exact prEvent_uniform_mem_le (V := p.byteSpec.Range (.inr (.chall1, x))) _
    Subtype.val_injective B

/-- A fresh `chall_2` answer lands in a set `B` with probability at most `|B|` over the
answers' count. -/
theorem ParamSet.prEvent_randomOracle_chall2_le (x : ByteArray) {s : p.byteSpec.QueryCache}
    (hs : s (.inr (.chall2, x)) = none) (B : Set ByteArray) :
    Pr{let z ← (p.byteSpec.randomOracle (.inr (.chall2, x))).run s}[
      (z.1 : p.ChallengeRest).1 ∈ B] ≤ (B.encard : ENNReal) / Fintype.card (p.byteSpec.Range (.inr (.chall2, x))) := by
  rw [randomOracle.run_eq, hs]
  simp only [bind_pure_comp, prEvent_map]
  exact prEvent_uniform_mem_le (V := p.byteSpec.Range (.inr (.chall2, x))) _
    Subtype.val_injective B

open Classical in
/-- **The challenge phase with its challenges programmed.** The real and the programming
challenge phases differ only if the `H2_1` query was cached, if the fresh `chall_1` begins a cached
`H2_2` query, or if the fresh `chall_2` begins a cached `H2_3` query. -/
theorem ParamSet.measureETVDist_challengePhase_le (P1 : ByteArray) (P2 : p.Challenge → ByteArray)
    (bavc : Bavc) (pre3 : p.Challenge → p.ChallengeRest → ByteArray)
    (fin : p.Challenge → p.ChallengeRest → Option (ByteArray × ByteArray × ℕ) → ByteArray)
    (hP2 : ∀ c1, (P2 c1).extract 0 (8 * (p.lambda / 8) + 8) = c1.1)
    (hpre3 : ∀ c1 c2, (pre3 c1 c2).extract 0 (3 * (p.lambda / 8) + 8) = c2.1)
    (s : p.byteSpec.QueryCache) :
    letI : MeasurableSpace (ByteArray × p.byteSpec.QueryCache) := ⊤
    measureETVDist
      ((p.challengePhase (fun q => p.byteSpec.randomOracle q) P1 P2 bavc pre3 fin).run s)
      ((p.challengePhase p.progQuery P1 P2 bavc pre3 fin).run s) ≤
      (if (s (.inr (.chall1, P1))).isSome then 1 else 0) +
        ((cachedUnder p s .chall2 fun x => x.extract 0 (8 * (p.lambda / 8) + 8)).encard :
          ENNReal) / Fintype.card (p.byteSpec.Range (.inr (.chall1, P1))) +
        ((cachedUnder p s .chall3 fun x => x.extract 0 (3 * (p.lambda / 8) + 8)).encard :
          ENNReal) / Fintype.card (p.byteSpec.Range (.inr (.chall2, ByteArray.empty))) := by
  let : MeasurableSpace (ByteArray × p.byteSpec.QueryCache) := ⊤
  set B2 := cachedUnder p s .chall2 fun x => x.extract 0 (8 * (p.lambda / 8) + 8)
  set B3 := cachedUnder p s .chall3 fun x => x.extract 0 (3 * (p.lambda / 8) + 8)
  by_cases h1 : (s (.inr (.chall1, P1))).isSome
  · simp only [h1, ↓reduceIte, add_assoc]
    exact (measureETVDist_le_one _ _).trans le_self_add
  simp only [h1, Bool.false_eq_true, ↓reduceIte, zero_add]
  have h1' : s (.inr (.chall1, P1)) = none := by simpa using h1
  rw [ParamSet.challengePhase, StateT.run_bind]
  rw [ParamSet.challengePhase, StateT.run_bind]
  rw [p.progQuery_run_of_none rfl h1']
  refine (measureETVDist_bind_le_prEvent_add _ _ _ (fun z => (z.1 : p.Challenge).1 ∈ B2)
    (δ := (B3.encard : ENNReal) /
      Fintype.card (p.byteSpec.Range (.inr (.chall2, ByteArray.empty))))
    fun z hz hzB => ?_).trans
    (add_le_add (p.prEvent_randomOracle_chall1_le P1 h1' B2) le_rfl)
  rw [randomOracle.run_eq, h1'] at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨c1, -, rfl⟩ := hz
  dsimp only at hzB ⊢
  have hP2q : (s.cacheQuery (.inr (.chall1, P1)) c1) (.inr (.chall2, P2 c1)) = none := by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    by_contra hc
    exact hzB ⟨P2 c1, by simpa [Option.isSome_iff_ne_none] using hc, hP2 c1⟩
  rw [StateT.run_bind, StateT.run_bind, p.progQuery_run_of_none rfl hP2q]
  refine (measureETVDist_bind_le_prEvent_add _ _ _
    (fun z => (z.1 : p.ChallengeRest).1 ∈ B3) (δ := 0) fun z hz hzB3 => ?_).trans
    (by rw [add_zero]; exact p.prEvent_randomOracle_chall2_le _ hP2q B3)
  rw [randomOracle.run_eq, hP2q] at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨c2, -, rfl⟩ := hz
  dsimp only at hzB3 ⊢
  rw [StateT.run_bind, StateT.run_bind]
  let : MeasurableSpace (Option (ByteArray × ByteArray × ℕ) × p.byteSpec.QueryCache) := ⊤
  refine (OracleComp.measureETVDist_bind_right_le _ _ _).trans
    ((p.measureETVDist_grindBy_le bavc (pre3 c1 c2) grindFuel 0 (by simp [grindFuel]) _).trans ?_)
  split_ifs with hex
  · exfalso
    obtain ⟨j, -, -, hj⟩ := hex
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)] at hj
    refine hzB3 ⟨pre3 c1 c2 ++ u32le j, hj, ?_⟩
    have hsize : 3 * (p.lambda / 8) + 8 ≤ (pre3 c1 c2).size := by
      have h := congrArg ByteArray.size (hpre3 c1 c2)
      rw [ByteArray.size_extract, c2.2] at h
      omega
    exact (Assay.Kat.Bytes.extract_append_of_le _ _ hsize).trans (hpre3 c1 c2)
  · exact le_rfl

/-- The last `n` bytes of `A ++ b`, for `b` of length `n`, are `b`. -/
theorem extract_suffix (A b : ByteArray) {n : ℕ} (hb : b.size = n) :
    (A ++ b).extract ((A ++ b).size - n) (A ++ b).size = b := by
  have : (A ++ b).size - n = A.size := by
    rw [ByteArray.size_append, hb]
    omega
  rw [this]
  exact Assay.Kat.Bytes.extract_append_size_size A b

/-- An event after a step implies an event of the step's input: its probability is at most the
input event's. -/
theorem prEvent_bind_le_prEvent_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (q : β → Prop) (r : α → Prop) (h : ∀ a, ∀ b ∈ support (f a), q b → r a) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[r a] := by
  calc Pr{let y ← mx >>= f}[q y] ≤ Pr{let y ← mx >>= pure}[r y] := by
        refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun a => ?_
        by_cases ha : r a
        · simp [ha]
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hq => ha (h a b hb hq)]
          exact zero_le
    _ = _ := by rw [bind_pure]

/-- The real signer's oracles: a hash query is the random oracle's step. -/
@[simp] theorem ParamSet.simulateQ_realSignImpl_cmaQuery (q) :
    simulateQ p.realSignImpl (p.cmaQuery q) = p.byteSpec.randomOracle q := by
  simp [ParamSet.cmaQuery, ParamSet.realSignImpl]

/-- The programming signer's oracles: a hash query is `progQuery`. -/
@[simp] theorem ParamSet.simulateQ_progSignImpl_cmaQuery (q) :
    simulateQ p.progSignImpl (p.cmaQuery q) = p.progQuery q := by
  simp [ParamSet.cmaQuery, ParamSet.progSignImpl]

/-- `H3` is uniform under the signer's oracles. -/
@[simp] theorem ParamSet.simulateQ_realSignImpl_randQuery (x) :
    simulateQ p.realSignImpl (p.randQuery x) =
      StateT.mk fun c => (fun u => (u, c)) <$> ($ᵗ p.RandValue) := by
  simp [ParamSet.randQuery, ParamSet.realSignImpl]

/-- **`iv_pre` is fresh**: the signer's `H2_1` query is cached at the start with probability at most
the number of cached `H2_1` queries over `2^128`, since it ends with the fresh `iv_pre`. -/
theorem ParamSet.prEvent_chall1Point_cached_le (sk msg : ByteArray) (c : p.byteSpec.QueryCache) :
    Pr{let z ← (simulateQ p.realSignImpl (p.commitBy p.cmaQuery p.randQuery sk msg)).run c}[
      (c (p.chall1Point t z.1)).isSome] ≤
      ((cachedUnder p c .chall1 fun x => x.extract (x.size - ivBytes) x.size).encard : ENNReal) /
        2 ^ (8 * ivBytes) := by
  rw [p.simulateQ_commitBy, ParamSet.commitBy]
  simp only [p.simulateQ_realSignImpl_cmaQuery, p.simulateQ_realSignImpl_randQuery]
  rw [StateT.run_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun z1 => ?_
  rw [StateT.run_bind, StateT.run_mk, bind_map_left]
  refine (prEvent_bind_le_prEvent_of_support _ _ _
    (fun u : p.RandValue => u.1.extract (p.lambda / 8) (p.lambda / 8 + ivBytes) ∈
      cachedUnder p c .chall1 fun x => x.extract (x.size - ivBytes) x.size) fun u z hz hc => ?_).trans
    (prEvent_uniform_suffix_mem_le (p.lambda / 8) ivBytes _)
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨iv, -, hz⟩ := hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨bv, -, rfl⟩ := hz
  refine ⟨_, hc, ?_⟩
  have hsz : ((u : ByteArray).extract (p.lambda / 8) (p.lambda / 8 + ivBytes)).size = ivBytes := by
    rw [ByteArray.size_extract, u.2]
    omega
  dsimp only [ParamSet.chall1Point]
  generalize (u : ByteArray).extract (p.lambda / 8) (p.lambda / 8 + ivBytes) = ivPre at hsz ⊢
  exact extract_suffix _ _ hsz

/-- The first `L` bytes of `a ++ b`, for `a` of length `L`, are `a`. -/
theorem extract_prefix (a b : ByteArray) {L : ℕ} (ha : a.size = L) : (a ++ b).extract 0 L = a := by
  subst ha
  rw [Assay.Kat.Bytes.extract_append_of_le _ _ le_rfl, ByteArray.extract_zero_size]

/-- The challenge entries of a cache. -/
noncomputable def challCount (s : p.byteSpec.QueryCache) : ENNReal :=
  (({q | isChallQuery q = true ∧ (s q).isSome} : Set _).encard : ENNReal)

/-- The inputs cached under a challenge tag are at most the challenge entries. -/
theorem encard_cachedUnder_le_challCount (s : p.byteSpec.QueryCache) (tag : HashTag)
    (htag : isChallQuery (.inr (tag, ByteArray.empty)) = true) (proj : ByteArray → ByteArray) :
    ((cachedUnder p s tag proj).encard : ENNReal) ≤ challCount p s := by
  have hsub : cachedUnder p s tag proj ⊆
      (fun q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray) => match q with
        | .inr (_, x) => proj x
        | .inl _ => ByteArray.empty) '' {q | isChallQuery q = true ∧ (s q).isSome} := by
    rintro v ⟨x, hx, rfl⟩
    refine ⟨.inr (tag, x), ⟨?_, hx⟩, rfl⟩
    cases tag <;> first | rfl | exact absurd htag (by decide)
  exact ENat.toENNReal_le.2 ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))

/-- Caches agreeing on the challenge queries cache the same inputs under a challenge tag. -/
theorem cachedUnder_congr {s s' : p.byteSpec.QueryCache} (tag : HashTag)
    (htag : isChallQuery (.inr (tag, ByteArray.empty)) = true)
    (h : ∀ q, isChallQuery q = true → s q = s' q) (proj : ByteArray → ByteArray) :
    cachedUnder p s tag proj = cachedUnder p s' tag proj := by
  have hq : ∀ x, isChallQuery (.inr (tag, x)) = true := by
    intro x; cases tag <;> first | rfl | exact absurd htag (by decide)
  ext v
  simp only [cachedUnder, Set.mem_ofPred_eq, h _ (hq _)]

/-- **Programming the challenges costs little per signature.** From a cache with `n` challenge
entries, the real and the programming signer are within `n · (2^-128 + |chall_1|^-1 +
|chall_2|^-1)` in total variation. -/
theorem ParamSet.measureETVDist_signBy_le (sk msg : ByteArray) (c : p.byteSpec.QueryCache) :
    letI : MeasurableSpace (ByteArray × p.byteSpec.QueryCache) := ⊤
    measureETVDist ((simulateQ p.realSignImpl (p.signBy t p.cmaQuery p.randQuery sk msg)).run c)
      ((simulateQ p.progSignImpl (p.signBy t p.cmaQuery p.randQuery sk msg)).run c) ≤
      challCount p c * ((2 ^ (8 * ivBytes) : ENNReal)⁻¹ +
        (Fintype.card (p.byteSpec.Range (.inr (.chall1, ByteArray.empty))) : ENNReal)⁻¹ +
        (Fintype.card (p.byteSpec.Range (.inr (.chall2, ByteArray.empty))) : ENNReal)⁻¹) := by
  let : MeasurableSpace (ByteArray × p.byteSpec.QueryCache) := ⊤
  rw [p.signBy_eq_commitBy_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    StateT.run_bind, p.simulateQ_progSignImpl_commitBy]
  refine (measureETVDist_bind_le_prEvent_add _ _ _ (fun z => (c (p.chall1Point t z.1)).isSome)
    (δ := ((cachedUnder p c .chall2 fun x => x.extract 0 (8 * (p.lambda / 8) + 8)).encard :
          ENNReal) / Fintype.card (p.byteSpec.Range (.inr (.chall1, ByteArray.empty))) +
        ((cachedUnder p c .chall3 fun x => x.extract 0 (3 * (p.lambda / 8) + 8)).encard :
          ENNReal) / Fintype.card (p.byteSpec.Range (.inr (.chall2, ByteArray.empty))))
    fun z hz hE => ?_).trans ?_
  · have hinv := p.challEntries_of_mem_support_commitBy sk msg c z hz
    rw [p.simulateQ_respondBy, p.simulateQ_respondBy, p.respondBy_eq_challengePhase,
      p.respondBy_eq_challengePhase]
    simp only [p.simulateQ_realSignImpl_cmaQuery, p.simulateQ_progSignImpl_cmaQuery]
    refine (p.measureETVDist_challengePhase_le _ _ _ _ _ (fun c1 => ?_) (fun c1 c2 => ?_)
      z.2).trans ?_
    · simp only [ByteArray.append_assoc]
      exact extract_prefix _ _ c1.2
    · simp only [ByteArray.append_assoc]
      exact extract_prefix _ _ c2.2
    · have h1 : (z.2 (p.chall1Point t z.1)).isSome = false := by
        rw [hinv _ rfl]
        simpa using hE
      rw [cachedUnder_congr p .chall2 rfl hinv, cachedUnder_congr p .chall3 rfl hinv]
      simp only [ParamSet.chall1Point] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact le_rfl
  · rw [mul_add, mul_add, ← add_assoc]
    refine add_le_add (add_le_add ((p.prEvent_chall1Point_cached_le t sk msg c).trans ?_) ?_) ?_
    all_goals rw [div_eq_mul_inv]
    all_goals refine mul_le_mul' (encard_cachedUnder_le_challCount p c _ rfl _) le_rfl

/-! ## Growth of the challenge entries -/

/-- Caching one answer adds at most one challenge entry. -/
theorem challCount_cacheQuery_le (s : p.byteSpec.QueryCache) (q) (u : p.byteSpec.Range q) :
    challCount p (s.cacheQuery q u) ≤ challCount p s + 1 := by
  have hsub : ({q' | isChallQuery q' = true ∧ ((s.cacheQuery q u) q').isSome} : Set _) ⊆
      insert q {q' | isChallQuery q' = true ∧ (s q').isSome} := by
    rintro q' ⟨hc, hs⟩
    by_cases h : q' = q
    · exact Or.inl h
    · rw [QueryCache.cacheQuery_of_ne _ _ h] at hs
      exact Or.inr ⟨hc, hs⟩
  unfold challCount
  refine (ENat.toENNReal_le.2 ((Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _))).trans ?_
  simp

/-- A programming query adds at most one challenge entry. -/
theorem ParamSet.challCount_le_of_mem_support_progQuery (q) (s : p.byteSpec.QueryCache) (z)
    (hz : z ∈ support ((p.progQuery q).run s)) : challCount p z.2 ≤ challCount p s + 1 := by
  unfold ParamSet.progQuery at hz
  split at hz
  · simp only [StateT.run_mk, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact challCount_cacheQuery_le p s q u
  · rw [randomOracle.run_eq] at hz
    rcases hs : s q with _ | v
    · rw [hs] at hz
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact challCount_cacheQuery_le p s q u
    · rw [hs] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact le_self_add

/-- Grinding with `fuel` counters adds at most `fuel` challenge entries. -/
theorem ParamSet.challCount_le_of_mem_support_grindBy (bavc : Bavc) (pre3 : ByteArray) :
    ∀ fuel ctr (s : p.byteSpec.QueryCache) z,
      z ∈ support ((p.grindBy p.progQuery bavc pre3 fuel ctr).run s) →
      challCount p z.2 ≤ challCount p s + fuel
  | 0, ctr, s, z, hz => by
    simp only [ParamSet.grindBy, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | fuel + 1, ctr, s, z, hz => by
    rw [ParamSet.grindBy, StateT.run_bind] at hz
    simp only [support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h1 := p.challCount_le_of_mem_support_progQuery _ s y hy
    split at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h1.trans (by push_cast; gcongr; simp)
    · refine (ParamSet.challCount_le_of_mem_support_grindBy bavc pre3 fuel (ctr + 1) _ z hz).trans ?_
      calc challCount p y.2 + fuel ≤ challCount p s + 1 + fuel := by gcongr
        _ = challCount p s + ↑(fuel + 1) := by push_cast; ring

/-- The challenge phase adds at most `2 + grindFuel` challenge entries. -/
theorem ParamSet.challCount_le_of_mem_support_challengePhase (P1 : ByteArray)
    (P2 : p.Challenge → ByteArray) (bavc : Bavc) (pre3 : p.Challenge → p.ChallengeRest → ByteArray)
    (fin : p.Challenge → p.ChallengeRest → Option (ByteArray × ByteArray × ℕ) → ByteArray)
    (s : p.byteSpec.QueryCache) (z)
    (hz : z ∈ support ((p.challengePhase p.progQuery P1 P2 bavc pre3 fin).run s)) :
    challCount p z.2 ≤ challCount p s + (2 + grindFuel : ℕ) := by
  rw [ParamSet.challengePhase, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y1, hy1, hz⟩ := hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y2, hy2, hz⟩ := hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y3, hy3, rfl⟩ := hz
  have h1 := p.challCount_le_of_mem_support_progQuery _ s y1 hy1
  have h2 := p.challCount_le_of_mem_support_progQuery _ _ y2 hy2
  have h3 := p.challCount_le_of_mem_support_grindBy bavc _ grindFuel 0 _ y3 hy3
  calc challCount p y3.2 ≤ challCount p s + 1 + 1 + grindFuel := by
        refine h3.trans ?_
        gcongr
        exact h2.trans (by gcongr)
    _ = challCount p s + ↑(2 + grindFuel) := by push_cast; ring

/-- **The programming signer writes at most `2 + 2^24` challenge entries.** -/
theorem ParamSet.challCount_le_of_mem_support_signBy (sk msg : ByteArray)
    (c : p.byteSpec.QueryCache) (z)
    (hz : z ∈ support ((simulateQ p.progSignImpl (p.signBy t p.cmaQuery p.randQuery sk msg)).run c)) :
    challCount p z.2 ≤ challCount p c + (2 + grindFuel : ℕ) := by
  rw [p.signBy_eq_commitBy_bind, simulateQ_bind, StateT.run_bind,
    p.simulateQ_progSignImpl_commitBy] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hinv := p.challEntries_of_mem_support_commitBy sk msg c y hy
  have hcount : challCount p y.2 = challCount p c := by
    unfold challCount
    congr 2
    ext q
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hq => by rw [hinv q hq]
  rw [p.simulateQ_respondBy, p.respondBy_eq_challengePhase] at hz
  simp only [p.simulateQ_progSignImpl_cmaQuery] at hz
  rw [← hcount]
  exact p.challCount_le_of_mem_support_challengePhase _ _ _ _ _ _ z hz

end FAEST
