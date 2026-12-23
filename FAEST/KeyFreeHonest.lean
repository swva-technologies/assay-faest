/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.KeyFreeTable

/-!
# The key-free signer with honest challenge queries

The key-free signer programs `chall_1` and `chall_2`: it draws them and writes them over the
cache. Replacing both by random-oracle queries changes its output by at most the share of
challenge inputs already cached, so by `challCount · programCost` per signature, and the honest
signer adds at most `2 + grindFuel` challenge entries.

* `ParamSet.keyFreeSignerWith`: the key-free signer, generic in how it answers the challenge
  hashes; `keyFreeSigner` is its programming instance (`keyFreeSigner_eq_with`).
* `ParamSet.measureETVDist_keyFreeSignerWith_le`: per signature, the programming and the honest
  signers are within `challCount · programCost` in total variation.
* `ParamSet.challCount_le_of_mem_support_keyFreeSignerWith`: the honest signer adds at most
  `2 + grindFuel` challenge entries.
* `ParamSet.cmaExperiment_keyFreeSigner_le_honest`: **the chosen-message experiment** with the
  programming signer is won at most `(qS · qH + C(qS,2) · (2 + grindFuel)) · programCost` more
  often than with the honest one.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec SecretEncoding
open scoped ENNReal

namespace FAEST
open Crt VCVio.Algorithms.Rijndael Assay.BinaryField
variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- Two caches with the same challenge entries. -/
def ParamSet.SameChall (s s' : p.byteSpec.QueryCache) : Prop :=
  ∀ q, isChallQuery q = true → s' q = s q

/-- A step of the programming signer off the challenge hashes keeps the challenge entries. -/
theorem ParamSet.sameChall_of_mem_support_progQuery (b : p.byteSpec.QueryCache) {q}
    (hq : isChallQuery q = false) (z) (hz : z ∈ support ((p.progQuery q).run b)) :
    p.SameChall b z.2 := by
  intro q' hq'
  have hne : q' ≠ q := fun h => by rw [h] at hq'; simp [hq] at hq'
  simp only [ParamSet.progQuery, hq, Bool.false_eq_true, ↓reduceIte] at hz
  rcases hb : b q with _ | v
  · simp only [randomOracle.run_eq, hb, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_of_ne _ _ hne
  · simp only [randomOracle.run_eq, hb, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

/-- Steps of the programming signer at commitment hashes keep the challenge entries. -/
theorem ParamSet.sameChall_of_mem_support_mapM_progQuery {α : Type} (f : α → ByteArray) :
    ∀ (l : List α) (b : p.byteSpec.QueryCache) (z),
      z ∈ support ((l.mapM fun a => p.progQuery (.inl (.inr (f a)))).run b) →
        p.SameChall b z.2
  | [], b, z, hz => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact fun _ _ => rfl
  | a :: l, b, z, hz => by
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    intro q hq
    rw [ParamSet.sameChall_of_mem_support_mapM_progQuery f l y.2 w hw q hq]
    exact p.sameChall_of_mem_support_progQuery b (q := .inl (.inr (f a))) rfl y hy q hq

/-- The batch vector commitment keeps the challenge entries. -/
theorem ParamSet.sameChall_of_mem_support_bavcRun (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (z) (hz : z ∈ support (p.bavcRun s V)) :
    p.SameChall s.2.2.2.2.2.2 z.2 := by
  unfold ParamSet.bavcRun ParamSet.bavcViewBy at hz
  simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hz
  obtain ⟨ys, hys, h, hh, rfl⟩ := hz
  intro q hq
  rw [p.sameChall_of_mem_support_progQuery ys.2 (q := .inl (.inr _)) rfl h hh q hq]
  exact p.sameChall_of_mem_support_mapM_progQuery _ _ _ ys hys q hq

/-- The leaf hash's key keeps the challenge entries. -/
theorem ParamSet.sameChall_of_mem_support_uhashBy (b : p.byteSpec.QueryCache) (iv : ByteArray) (z)
    (hz : z ∈ support ((p.uhashBy p.progQuery iv).run b)) : p.SameChall b z.2 := by
  unfold ParamSet.uhashBy at hz
  split_ifs at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]; exact fun _ _ => rfl
  · simp only [StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact p.sameChall_of_mem_support_progQuery b (q := .inl (.inl _)) rfl u hu

/-- The key-free start keeps the challenge entries, and passes on the cache it was given. -/
theorem ParamSet.sameChall_of_mem_support_pkStart (owfIn owfOut msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (a) (ha : a ∈ support (p.pkStart owfIn owfOut msg c)) :
    a.2.2.2.2.2.2.1 = c ∧ p.SameChall c.fst a.2.2.2.2.2.2.2 := by
  unfold ParamSet.pkStart at ha
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ha
  obtain ⟨g, -, mu, hmu, ivPre, -, iv, hiv, u, hu, rfl⟩ := ha
  refine ⟨rfl, fun q hq => ?_⟩
  rw [p.sameChall_of_mem_support_uhashBy iv.2 _ u hu q hq,
    p.sameChall_of_mem_support_progQuery mu.2 (q := .inr (.iv, _)) rfl iv hiv q hq,
    p.sameChall_of_mem_support_progQuery c.fst (q := .inr (.mu, _)) rfl mu hmu q hq]

/-- **The challenge step**: `chall_1` at `X.1`, `chall_2` at `X.2.1 chall_1` through the hash step
`Q`, then the signature and the cache with the grinding draws written. -/
noncomputable def ParamSet.twoChall
    (Q : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) →
      StateT p.byteSpec.QueryCache ProbComp (p.byteSpec.Range q))
    (s : p.TreeSignerState)
    (X : ByteArray × (p.Challenge → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray))
    (cc : p.byteSpec.QueryCache) : ProbComp (ByteArray × p.cmaSpec.QueryCache) := do
  let r1 ← (Q (.inr (.chall1, X.1))).run cc
  let r2 ← (Q (.inr (.chall2, X.2.1 r1.1))).run r1.2
  pure (X.2.2.2 r1.1 r2.1, p.withByte s.2.2.2.2.2.1 (p.writeGrind (X.2.2.1 r1.1 r2.1) 0 s.1.2 r2.2))

/-- Drawing both challenges and writing them is the challenge step with the programming hash. -/
theorem ParamSet.draws_signOut_eq_twoChall (s : p.TreeSignerState)
    (X : ByteArray × (p.Challenge → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray))
    (cc : p.byteSpec.QueryCache) :
    (do
      let c1 ← $ᵗ p.Challenge
      let c2 ← $ᵗ p.ChallengeRest
      pure (p.signOut s X cc c1 c2)) = p.twoChall p.progQuery s X cc := by
  simp [ParamSet.twoChall, ParamSet.progQuery, isChallQuery, ParamSet.signOut]

open Classical in
/-- **The challenge step, honest against programmed**: the two differ only if `X.1` is cached or
the fresh `chall_1` begins a cached `chall_2` input. -/
theorem ParamSet.measureETVDist_twoChall_le (s : p.TreeSignerState)
    (X : ByteArray × (p.Challenge → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray))
    (hP2 : ∀ c1, (X.2.1 c1).extract 0 (8 * (p.lambda / 8) + 8) = c1.1)
    (cc : p.byteSpec.QueryCache) :
    letI : MeasurableSpace (ByteArray × p.cmaSpec.QueryCache) := ⊤
    measureETVDist (p.twoChall (fun q => p.byteSpec.randomOracle q) s X cc)
      (p.twoChall p.progQuery s X cc) ≤
      (if (cc (.inr (.chall1, X.1))).isSome then 1 else 0) +
        ((cachedUnder p cc .chall2 fun x => x.extract 0 (8 * (p.lambda / 8) + 8)).encard :
          ENNReal) / Fintype.card (p.byteSpec.Range (.inr (.chall1, X.1))) := by
  let : MeasurableSpace (ByteArray × p.cmaSpec.QueryCache) := ⊤
  set B2 := cachedUnder p cc .chall2 fun x => x.extract 0 (8 * (p.lambda / 8) + 8)
  by_cases h1 : (cc (.inr (.chall1, X.1))).isSome
  · simp only [h1, ↓reduceIte]
    exact (measureETVDist_le_one _ _).trans le_self_add
  simp only [h1, Bool.false_eq_true, ↓reduceIte, zero_add]
  have h1' : cc (.inr (.chall1, X.1)) = none := by simpa using h1
  unfold ParamSet.twoChall
  rw [p.progQuery_run_of_none rfl h1']
  refine (measureETVDist_bind_le_prEvent_add _ _ _ (fun z => (z.1 : p.Challenge).1 ∈ B2)
    (δ := 0) fun z hz hzB => ?_).trans
    (by rw [add_zero]; exact p.prEvent_randomOracle_chall1_le X.1 h1' B2)
  rw [randomOracle.run_eq, h1'] at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨c1, -, rfl⟩ := hz
  dsimp only at hzB ⊢
  have hP2q : (cc.cacheQuery (.inr (.chall1, X.1)) c1) (.inr (.chall2, X.2.1 c1)) = none := by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    by_contra hc
    exact hzB ⟨X.2.1 c1, by simpa [Option.isSome_iff_ne_none] using hc, hP2 c1⟩
  rw [p.progQuery_run_of_none rfl hP2q]
  exact le_of_eq (by rw [measureETVDist_self])

/-- The key-free signer's pieces of the signature, from its start, view, gate hashes and batch
vector commitment. -/
def ParamSet.keyFreePieces (w0 owfIn owfOut : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (gv : Array (ℕ × ℕ)) (bavc : Bavc) :
    ByteArray × (p.Challenge → ByteArray) × (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray) :=
  p.a0Phase t w0 owfIn owfOut s.2.1 s.2.2.1 (p.viewHi V) bavc
    (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) gv
    (p.kSides t ((s.1.1.map Prod.fst).getD ByteArray.empty) gv) s.1.1

/-- The key-free signer through its first commitments, with the challenge step through `Q`. -/
noncomputable def ParamSet.keyFreeSignerWith
    (Q : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) →
      StateT p.byteSpec.QueryCache ProbComp (p.byteSpec.Range q))
    (D : ℕ) (key0 pk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    ProbComp (ByteArray × p.cmaSpec.QueryCache) := do
  let owfIn := pk.extract 0 p.owfInputBytes
  let owfOut := pk.extract p.owfInputBytes pk.size
  let a ← p.pkStart owfIn owfOut msg c
  let V ← p.treeViewHybrid D a.1
  let gv ← p.freshGates hash5 t a.2.2.2.2.1 ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
    (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V))
  let b ← p.bavcRun a.2 V
  p.twoChall Q a.2 (p.keyFreePieces t (p.extendWitness key0 owfIn) owfIn owfOut a.2 V gv b.1) b.2

/-- The key-free signer is the one whose challenge step programs. -/
theorem ParamSet.keyFreeSigner_eq_with (D : ℕ) (key0 pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) :
    p.keyFreeSigner hash5 t D key0 pk msg c =
      p.keyFreeSignerWith hash5 t p.progQuery D key0 pk msg c := by
  unfold ParamSet.keyFreeSigner ParamSet.keyFreeSignerWith ParamSet.dummyFinish
  simp only [← p.draws_signOut_eq_twoChall]
  rfl

/-- The key-free start's `iv_pre` has `16` bytes. -/
theorem ParamSet.size_ivPre_of_mem_support_pkStart (owfIn owfOut msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (a) (ha : a ∈ support (p.pkStart owfIn owfOut msg c)) :
    a.2.2.2.1.size = ivBytes := by
  unfold ParamSet.pkStart at ha
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ha
  obtain ⟨g, -, mu, -, ivPre, -, iv, -, u, -, rfl⟩ := ha
  exact ivPre.2

/-- **The key-free start's `iv_pre` is fresh**: it lies in a set `S` with probability at most
`|S| / 2^128`. -/
theorem ParamSet.prEvent_pkStart_ivPre_mem_le (owfIn owfOut msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (S : Set ByteArray) :
    Pr{let a ← p.pkStart owfIn owfOut msg c}[a.2.2.2.1 ∈ S] ≤
      (S.encard : ENNReal) / 2 ^ (8 * ivBytes) := by
  unfold ParamSet.pkStart
  refine prEvent_bind_le_of_forall_le _ _ _ fun g => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun mu => ?_
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun x : {b : ByteArray // b.size = ivBytes} =>
    x.1 ∈ S) _ fun x _ hx =>
      prEvent_eq_zero_of_forall_mem_support _ _ fun a ha haS => hx ?_).trans ?_
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ha
    obtain ⟨iv, -, u, -, rfl⟩ := ha
    exact haS
  · refine (prEvent_uniform_mem_le Subtype.val Subtype.val_injective S).trans (le_of_eq ?_)
    rw [Assay.card_byteString]
    push_cast
    rfl

/-- The `chall_1` input of the key-free signer ends with `iv_pre`. -/
theorem ParamSet.keyFreePieces_fst_suffix (w0 owfIn owfOut : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (gv : Array (ℕ × ℕ)) (bavc : Bavc)
    (hiv : s.2.2.1.size = ivBytes) :
    (p.keyFreePieces t w0 owfIn owfOut s V gv bavc).1.extract
      ((p.keyFreePieces t w0 owfIn owfOut s V gv bavc).1.size - ivBytes)
      (p.keyFreePieces t w0 owfIn owfOut s V gv bavc).1.size = s.2.2.1 := by
  simp only [ParamSet.keyFreePieces, ParamSet.a0Phase]
  exact Assay.Kat.Bytes.extract_suffix_of_size _ _ hiv

/-- The `chall_2` input of the key-free signer begins with `chall_1`. -/
theorem ParamSet.keyFreePieces_chall2 (w0 owfIn owfOut : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (gv : Array (ℕ × ℕ)) (bavc : Bavc) (c1 : p.Challenge) :
    ((p.keyFreePieces t w0 owfIn owfOut s V gv bavc).2.1 c1).extract 0
      (8 * (p.lambda / 8) + 8) = c1.1 := by
  simp only [ParamSet.keyFreePieces, ParamSet.a0Phase, ByteArray.append_assoc]
  exact Assay.Kat.Bytes.extract_prefix_of_size _ _ c1.2

/-- The key-free signer before its challenge step: its start, view, gate hashes and batch vector
commitment. -/
noncomputable def ParamSet.keyFreePrefix (D : ℕ) (pk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    ProbComp (((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState) ×
      TreeView p.TreeKey ByteArray × Array (ℕ × ℕ) × (Bavc × p.byteSpec.QueryCache)) := do
  let a ← p.pkStart (pk.extract 0 p.owfInputBytes) (pk.extract p.owfInputBytes pk.size) msg c
  let V ← p.treeViewHybrid D a.1
  let gv ← p.freshGates hash5 t a.2.2.2.2.1 ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
    (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V))
  let b ← p.bavcRun a.2 V
  pure (a, V, gv, b)

/-- The key-free signer is its prefix, then its challenge step. -/
theorem ParamSet.keyFreeSignerWith_eq_prefix
    (Q : (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) →
      StateT p.byteSpec.QueryCache ProbComp (p.byteSpec.Range q))
    (D : ℕ) (key0 pk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    p.keyFreeSignerWith hash5 t Q D key0 pk msg c = p.keyFreePrefix hash5 t D pk msg c >>= fun z =>
      p.twoChall Q z.1.2 (p.keyFreePieces t (p.extendWitness key0 (pk.extract 0 p.owfInputBytes))
        (pk.extract 0 p.owfInputBytes) (pk.extract p.owfInputBytes pk.size) z.1.2 z.2.1 z.2.2.1
        z.2.2.2.1) z.2.2.2.2 := by
  simp only [ParamSet.keyFreePrefix, ParamSet.keyFreeSignerWith, bind_assoc, pure_bind]

/-- The prefix keeps the challenge entries of the cache. -/
theorem ParamSet.sameChall_of_mem_support_keyFreePrefix (D : ℕ) (pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (z) (hz : z ∈ support (p.keyFreePrefix hash5 t D pk msg c)) :
    p.SameChall c.fst z.2.2.2.2 ∧ z.1.2.2.2.1.size = ivBytes := by
  unfold ParamSet.keyFreePrefix at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨a, ha, V, -, gv, -, b, hb, rfl⟩ := hz
  obtain ⟨-, hsa⟩ := p.sameChall_of_mem_support_pkStart _ _ msg c a ha
  have hsb := p.sameChall_of_mem_support_bavcRun a.2 V b hb
  exact ⟨fun q hq => by rw [hsb q hq, hsa q hq],
    p.size_ivPre_of_mem_support_pkStart _ _ msg c a ha⟩

/-- The prefix's `iv_pre` lies in a set `S` with probability at most `|S| / 2^128`. -/
theorem ParamSet.prEvent_keyFreePrefix_ivPre_le (D : ℕ) (pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (S : Set ByteArray) :
    Pr{let z ← p.keyFreePrefix hash5 t D pk msg c}[z.1.2.2.2.1 ∈ S] ≤
      (S.encard : ENNReal) / 2 ^ (8 * ivBytes) := by
  unfold ParamSet.keyFreePrefix
  refine (prEvent_bind_le_prEvent_of_support
    (p.pkStart (pk.extract 0 p.owfInputBytes) (pk.extract p.owfInputBytes pk.size) msg c) _
    (fun a => a.2.2.2.1 ∈ S)
    (fun z : ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState) ×
      TreeView p.TreeKey ByteArray × Array (ℕ × ℕ) × (Bavc × p.byteSpec.QueryCache) =>
        z.1.2.2.2.1 ∈ S) fun a _ hnot =>
      prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hzS => hnot ?_).trans ?_
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨V, -, gv, -, b, -, rfl⟩ := hz
    exact hzS
  · exact p.prEvent_pkStart_ivPre_mem_le _ _ msg c S

/-- **The key-free signer's `chall_1` input is fresh**: it is cached after the prefix with
probability at most the number of cached `chall_1` inputs over `2^128`. -/
theorem ParamSet.prEvent_keyFreePrefix_chall1_le (D : ℕ) (w0 pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) :
    Pr{let z ← p.keyFreePrefix hash5 t D pk msg c}[(z.2.2.2.2 (.inr (.chall1,
      (p.keyFreePieces t w0 (pk.extract 0 p.owfInputBytes) (pk.extract p.owfInputBytes pk.size)
        z.1.2 z.2.1 z.2.2.1 z.2.2.2.1).1))).isSome] ≤
      ((cachedUnder p c.fst .chall1 fun x => x.extract (x.size - ivBytes) x.size).encard :
        ENNReal) / 2 ^ (8 * ivBytes) := by
  refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hE => ?_)
    (p.prEvent_keyFreePrefix_ivPre_le hash5 t D pk msg c _)
  obtain ⟨hs, hiv⟩ := p.sameChall_of_mem_support_keyFreePrefix hash5 t D pk msg c z hz
  rw [hs _ rfl] at hE
  exact ⟨_, hE, p.keyFreePieces_fst_suffix t _ _ _ _ _ _ _ hiv⟩

open Classical in
/-- **Programming the key-free signer's challenges costs little per signature**: from a cache
with `n` challenge entries, the honest and the programming key-free signers are within
`n · programCost` in total variation. -/
theorem ParamSet.measureETVDist_keyFreeSignerWith_le (D : ℕ) (key0 pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) :
    letI : MeasurableSpace (ByteArray × p.cmaSpec.QueryCache) := ⊤
    measureETVDist
      (p.keyFreeSignerWith hash5 t (fun q => p.byteSpec.randomOracle q) D key0 pk msg c)
      (p.keyFreeSignerWith hash5 t p.progQuery D key0 pk msg c) ≤
      challCount p c.fst * p.programCost := by
  let : MeasurableSpace (ByteArray × p.cmaSpec.QueryCache) := ⊤
  rw [p.keyFreeSignerWith_eq_prefix, p.keyFreeSignerWith_eq_prefix]
  refine (measureETVDist_bind_le_prEvent_add _ _ _ (fun z => (z.2.2.2.2 (.inr (.chall1,
    (p.keyFreePieces t (p.extendWitness key0 (pk.extract 0 p.owfInputBytes))
      (pk.extract 0 p.owfInputBytes) (pk.extract p.owfInputBytes pk.size) z.1.2 z.2.1 z.2.2.1
      z.2.2.2.1).1))).isSome)
    (δ := ((cachedUnder p c.fst .chall2 fun x => x.extract 0 (8 * (p.lambda / 8) + 8)).encard :
      ENNReal) / Fintype.card p.Challenge) fun z hz hE => ?_).trans ?_
  · obtain ⟨hs, -⟩ := p.sameChall_of_mem_support_keyFreePrefix hash5 t D pk msg c z hz
    refine (p.measureETVDist_twoChall_le z.1.2 _ (p.keyFreePieces_chall2 t _ _ _ _ _ _ _)
      z.2.2.2.2).trans (le_of_eq ?_)
    simp only [hE, ↓reduceIte, zero_add]
    rw [← cachedUnder_congr p .chall2 rfl fun q hq => (hs q hq).symm]
    rfl
  · refine (add_le_add (p.prEvent_keyFreePrefix_chall1_le hash5 t D _ pk msg c) le_rfl).trans ?_
    rw [ParamSet.programCost, mul_add, mul_add]
    refine le_trans ?_ le_self_add
    refine add_le_add ?_ ?_
    · rw [div_eq_mul_inv]
      exact mul_le_mul' (encard_cachedUnder_le_challCount p _ _ rfl _) le_rfl
    · rw [div_eq_mul_inv]
      exact mul_le_mul' (encard_cachedUnder_le_challCount p _ _ rfl _) le_rfl

/-- A random-oracle step adds at most one challenge entry. -/
theorem ParamSet.challCount_le_of_mem_support_randomOracle (q) (s : p.byteSpec.QueryCache) (z)
    (hz : z ∈ support ((p.byteSpec.randomOracle q).run s)) :
    challCount p z.2 ≤ challCount p s + 1 := by
  rw [randomOracle.run_eq] at hz
  rcases hs : s q with _ | v
  · rw [hs] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact challCount_cacheQuery_le p s q u
  · rw [hs] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_self_add

/-- Writing grinding draws adds at most one challenge entry per draw. -/
theorem ParamSet.challCount_writeGrind_le (pre3 : ByteArray) :
    ∀ (ctr : ℕ) (us : List p.RawChallenge) (s : p.byteSpec.QueryCache),
      challCount p (p.writeGrind pre3 ctr us s) ≤ challCount p s + us.length
  | _, [], s => by simp [ParamSet.writeGrind]
  | ctr, u :: us, s => by
    rw [ParamSet.writeGrind]
    have h := challCount_cacheQuery_le p s (.inr (.chall3, pre3 ++ u32le ctr)) u
    refine (ParamSet.challCount_writeGrind_le pre3 (ctr + 1) us _).trans
      ((add_le_add_left h _).trans (le_of_eq ?_))
    simp only [List.length_cons]
    push_cast
    ring

/-- Grinding with `fuel` counters draws at most `fuel` challenges. -/
theorem ParamSet.length_of_mem_support_grindDraw :
    ∀ (fuel ctr : ℕ) (z), z ∈ support (p.grindDraw fuel ctr) → z.2.length ≤ fuel
  | 0, ctr, z, hz => by
    simp only [ParamSet.grindDraw, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | fuel + 1, ctr, z, hz => by
    simp only [ParamSet.grindDraw, support_bind, Set.mem_iUnion] at hz
    obtain ⟨u, -, hz⟩ := hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      have := ParamSet.length_of_mem_support_grindDraw fuel (ctr + 1) r hr
      simp only [List.length_cons]
      omega

/-- Caches with the same challenge entries count the same challenge entries. -/
theorem ParamSet.challCount_eq_of_sameChall {s s' : p.byteSpec.QueryCache}
    (h : p.SameChall s s') : challCount p s' = challCount p s := by
  unfold challCount
  congr 3
  ext q
  constructor
  · rintro ⟨hq, hs⟩; exact ⟨hq, by rwa [← h q hq]⟩
  · rintro ⟨hq, hs⟩; exact ⟨hq, by rwa [h q hq]⟩

/-- The key-free start's grinding draws come from `grindDraw`. -/
theorem ParamSet.grind_of_mem_support_pkStart (owfIn owfOut msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (a) (ha : a ∈ support (p.pkStart owfIn owfOut msg c)) :
    a.2.1 ∈ support (p.grindDraw grindFuel 0) := by
  unfold ParamSet.pkStart at ha
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ha
  obtain ⟨g, hg, mu, -, ivPre, -, iv, -, u, -, rfl⟩ := ha
  exact hg

/-- **The honest key-free signer adds at most `2 + grindFuel` challenge entries.** -/
theorem ParamSet.challCount_le_of_mem_support_keyFreeSignerWith (D : ℕ) (key0 pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (z)
    (hz : z ∈ support (p.keyFreeSignerWith hash5 t (fun q => p.byteSpec.randomOracle q) D key0
      pk msg c)) :
    challCount p z.2.fst ≤ challCount p c.fst + (2 + grindFuel : ℕ) := by
  rw [p.keyFreeSignerWith_eq_prefix] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨hs, -⟩ := p.sameChall_of_mem_support_keyFreePrefix hash5 t D pk msg c y hy
  have hg : y.1.2.1 ∈ support (p.grindDraw grindFuel 0) := by
    unfold ParamSet.keyFreePrefix at hy
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨a, ha, V, -, gv, -, b, -, rfl⟩ := hy
    exact p.grind_of_mem_support_pkStart _ _ msg c a ha
  have hlen := p.length_of_mem_support_grindDraw grindFuel 0 _ hg
  unfold ParamSet.twoChall at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨r1, hr1, r2, hr2, rfl⟩ := hz
  simp only [ParamSet.fst_withByte]
  have h1 := p.challCount_le_of_mem_support_randomOracle _ _ r1 hr1
  have h2 := p.challCount_le_of_mem_support_randomOracle _ _ r2 hr2
  rw [p.challCount_eq_of_sameChall hs] at h1
  refine (p.challCount_writeGrind_le _ 0 _ _).trans ?_
  calc challCount p r2.2 + (y.1.2.1.2.length : ℕ) ≤ challCount p c.fst + 1 + 1 + grindFuel :=
        add_le_add (h2.trans (add_le_add_left h1 1)) (by exact_mod_cast hlen)
    _ = challCount p c.fst + ((2 + grindFuel : ℕ) : ENNReal) := by push_cast; ring

open MeasureTheory in
/-- **Programming the key-free signer's challenges in the chosen-message game.** For an adversary
making at most `qS` signing and `qH` hash queries, the experiment with the key-free signer is
won at most `(qS · qH + C(qS, 2) · (2 + grindFuel)) · programCost` more often than with the
key-free signer whose `chall_1` and `chall_2` are random-oracle queries. -/
theorem ParamSet.cmaExperiment_keyFreeSigner_le_honest (D : ℕ) (key0 : ByteArray)
    (gen : ProbComp (ByteArray × ByteArray))
    (verify : ByteArray → ByteArray → ByteArray → OracleComp (unifSpec + p.cmaSpec) Bool)
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaSignQuery p.cmaSpec ByteArray ByteArray q = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH) :
    𝒟[cmaExperiment gen verify (fun pk _ m c => p.keyFreeSigner hash5 t D key0 pk m c) main]
        {true} ≤
      𝒟[cmaExperiment gen verify (fun pk _ m c => p.keyFreeSignerWith hash5 t
          (fun q => p.byteSpec.randomOracle q) D key0 pk m c) main] {true} +
        (qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost := by
  have h := cmaExperiment_le_of_signer_close gen verify
    (fun pk _ m c => p.keyFreeSignerWith hash5 t (fun q => p.byteSpec.randomOracle q) D key0 pk m c)
    (fun pk _ m c => p.keyFreeSigner hash5 t D key0 pk m c) (ζ := 0) (β := p.programCost)
    (g := ((2 + grindFuel : ℕ) : ENNReal)) (fun c => challCount p c.fst) ?_ ?_ ?_ ?_ main hS hH
  · simpa using h.1
  · simp [challCount]
  · rintro c (q | x) u
    · rw [p.fst_cacheQuery_inl]
      exact challCount_cacheQuery_le p _ q u
    · rw [p.fst_cacheQuery_inr]
      exact le_self_add
  · intro pk sk _ msg c
    rw [zero_add, p.keyFreeSigner_eq_with]
    exact p.measureETVDist_keyFreeSignerWith_le hash5 t D key0 pk msg c
  · intro pk sk _ msg c z hz
    exact p.challCount_le_of_mem_support_keyFreeSignerWith hash5 t D key0 pk msg c z hz

end FAEST
