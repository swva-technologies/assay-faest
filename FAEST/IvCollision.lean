/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.DummyWorld
public import Assay.RandomOracle.RepeatFlag

/-!
# Repeated derivations: IV collisions

In the ideal game of the tree-sampling signer, a signing derives its gate inputs at points that
begin with its IV and its gate index, so it repeats a derivation only if its IV begins an input
derived before. Its IV is a hash of a fresh 16-byte `iv_pre`, so that happens with probability at
most the number of IV hashes in the cache plus the number of IVs used, over `2^128`. Assay's
repeat-flag bound (`Assay.RandomOracle.prEvent_worldRun_repeat_le`) then sums these.

* `ParamSet.mem_support_gateQueries_idealRepeat`: the gate queries add only inputs beginning with
  the IV, and raise no flag at a fresh IV.
* `ParamSet.prEvent_treeSignerStart_iv_mem_le`: the IV lands on a used IV with probability at most
  `(|IV hashes| + |used IVs|) / 2^128`.
* `ParamSet.encard_of_mem_support_treeWorldSigner`: a signing adds at most one IV hash and one used
  IV.
* `ParamSet.prEvent_treeWorldSigner_repeat_le`: **the repeat flag** is raised with probability at
  most `(qS · qH + 2 · C(qS, 2)) / 2^128`.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec SecretEncoding
open scoped ENNReal
open OracleComp.ProgramLogic

namespace FAEST
open Crt VCVio.Algorithms.Rijndael Assay.BinaryField
variable (p : ParamSet) (t : Crt.Tables)

/-- **A world signer in the ideal game with the repeat flag**: its start, the view, the gate
queries, its finish. -/
theorem ParamSet.run_worldSignerWith_idealRepeat (D : ℕ)
    (start : ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState)) (sec : ℕ)
    (finish : p.TreeSignerState → TreeView p.TreeKey ByteArray → Array (ℕ × ℕ) →
      ProbComp (ByteArray × p.cmaSpec.QueryCache))
    (st : SplitCache p.h5Spec p.H5In H5Out × Bool) :
    (simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
      (p.worldSignerWith t D start sec finish)).run st =
      (do
        let a ← start
        let V ← p.treeViewHybrid D a.1
        let z ← (simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out) (p.gateQueries t sec
          a.2.2.2.2.1 ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
          (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V)))).run st
        let r ← finish a.2 V z.1
        pure (r, z.2)) := by
  simp only [ParamSet.worldSignerWith, simulateQ_bind, StateT.run_bind,
    run_simulateQ_idealRepeatImpl_liftM, bind_map_left]
  refine bind_congr fun a => bind_congr fun V => bind_congr fun z => ?_
  simp

/-- **Derivations at distinct inputs raise no flag**: a list of steps, the step at `e` deriving
the input `O e` only, from a state whose table holds `st₀`'s inputs and inputs `O e` for `e` done,
adds only inputs `O e`; under `new` (every `O e` new to `st₀`), with distinct indices not done, it
raises no flag. -/
theorem mem_support_mapM_derive {β : Type} (body : ℕ → OracleComp p.h5World β)
    (O : ℕ → p.H5In) (N : ℕ) (hO : ∀ e e', e < N → e' < N → O e = O e' → e = e')
    (hbody : ∀ e s, ∀ z ∈ support ((simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
      (body e)).run s), z.2.2 = (s.2 || (s.1.2 (O e)).isSome) ∧
        ∀ y, (z.2.1.2 y).isSome → (s.1.2 y).isSome ∨ y = O e)
    (st₀ : SplitCache p.h5Spec p.H5In H5Out) (new : Prop)
    (hnew : new → ∀ e, (st₀.2 (O e)).isSome = false) :
    ∀ (l : List ℕ) (done : Set ℕ) (s : SplitCache p.h5Spec p.H5In H5Out × Bool),
      l.Nodup → (∀ e ∈ l, e ∉ done) → (∀ e ∈ l, e < N) → (∀ e ∈ done, e < N) →
      (new → s.2 = false) →
      (∀ y, (s.1.2 y).isSome → (st₀.2 y).isSome ∨ ∃ e ∈ done, y = O e) →
      ∀ z ∈ support ((l.mapM fun e => simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
        (body e)).run s), (new → z.2.2 = false) ∧
        ∀ y, (z.2.1.2 y).isSome →
          (st₀.2 y).isSome ∨ ∃ e ∈ done ∪ {e | e ∈ l}, y = O e
  | [], done, s, _, _, _, _, hf, hinv => by
    intro z hz
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hf, fun y hy => (hinv y hy).imp_right fun ⟨e, he, h⟩ => ⟨e, .inl he, h⟩⟩
  | a :: l, done, s, hnd, hdone, hlt, hdlt, hf, hinv => by
    intro z hz
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    obtain ⟨hyf, hyt⟩ := hbody a s y hy
    have hyf' : new → y.2.2 = false := fun hn => by
      have hnot : (s.1.2 (O a)).isSome = false := by
        rcases h : (s.1.2 (O a)).isSome
        · rfl
        · rcases hinv _ h with h0 | ⟨e, he, heq⟩
          · rw [hnew hn] at h0; exact absurd h0 (by simp)
          · exact absurd (hO _ _ (hlt a (by simp)) (hdlt e he) heq ▸ he) (hdone a (by simp))
      rw [hyf, hf hn, hnot]; rfl
    have hinv' : ∀ u, (y.2.1.2 u).isSome →
        (st₀.2 u).isSome ∨ ∃ e ∈ insert a done, u = O e :=
      fun u hu => (hyt u hu).elim (fun h => (hinv u h).imp_right fun ⟨e, he, h⟩ =>
        ⟨e, Set.mem_insert_of_mem _ he, h⟩) fun h => .inr ⟨a, Set.mem_insert _ _, h⟩
    have hrest := mem_support_mapM_derive body O N hO hbody st₀ new hnew l (insert a done) y.2
      (List.nodup_cons.1 hnd).2 (fun e he h => (Set.mem_insert_iff.1 h).elim
        (fun h' => (List.nodup_cons.1 hnd).1 (h' ▸ he)) (hdone e (by simp [he])))
      (fun e he => hlt e (by simp [he])) (fun e he => (Set.mem_insert_iff.1 he).elim
        (fun h => h ▸ hlt a (by simp)) (hdlt e)) hyf' hinv'
      w hw
    refine ⟨hrest.1, fun u hu => (hrest.2 u hu).imp_right fun ⟨e, he, h⟩ => ⟨e, ?_, h⟩⟩
    rcases he with he | he
    · rcases Set.mem_insert_iff.1 he with rfl | he
      · exact .inr (by simp)
      · exact .inl he
    · exact .inr (by simp at he ⊢; exact .inr he)

/-- Every parameter set has fewer than `2^32` multiplication gates. -/
theorem ParamSet.nMult_lt (hp : p ∈ allParamSets) : p.nMult < 2 ^ 32 := by
  simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A gate's derivation input begins with the IV and the gate's index. -/
theorem ParamSet.extract_otherInput (sec : ℕ) {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (e : ℕ) :
    (p.otherInput t sec hiv chall3 sv e).1.extract 0 (ivBytes + 4) = iv ++ u32le e := by
  have hb := p.size_h5Point hiv e (p.gateKey t chall3 sv e ^^^ p.uLam sv)
  have hpre : ((p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv)).extract 0
      (ivBytes + 4)).size = ivBytes + 4 := by simp only [ByteArray.size_extract, hb]; omega
  simp only [ParamSet.otherInput, ParamSet.maskTail]
  rw [Assay.Kat.Bytes.extract_prefix_of_size _ _ hpre]
  simp only [ParamSet.h5Point]
  exact Assay.Kat.Bytes.extract_prefix_of_size _ _
    (by simp [ByteArray.size_append, hiv, size_u32le])

/-- The IV of a byte string that begins with it and four more bytes. -/
theorem extract_ivBytes_of_extract {x iv w : ByteArray} (hiv : iv.size = ivBytes)
    (h : x.extract 0 (ivBytes + 4) = iv ++ w) : x.extract 0 ivBytes = iv := by
  have h1 : (x.extract 0 (ivBytes + 4)).extract 0 ivBytes = x.extract 0 ivBytes := by
    rw [ByteArray.extract_extract]; simp
  rw [← h1, h, Assay.Kat.Bytes.extract_prefix_of_size _ _ hiv]

/-- **The gate queries in the ideal game** add only inputs beginning with the IV, and raise no
flag if no derived input of the start begins with it. -/
theorem ParamSet.mem_support_gateQueries_idealRepeat (hp : p ∈ allParamSets) (sec : ℕ)
    (iv chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (st₀ : SplitCache p.h5Spec p.H5In H5Out)
    (f : Bool) (z)
    (hz : z ∈ support ((simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
      (p.gateQueries t sec iv chall3 sv)).run (st₀, f))) :
    ((f = false ∧ ∀ x, (st₀.2 x).isSome → x.1.extract 0 ivBytes ≠ iv) →
      z.2.2 = false) ∧
      ∀ x, (z.2.1.2 x).isSome → (st₀.2 x).isSome ∨ x.1.extract 0 ivBytes = iv := by
  unfold ParamSet.gateQueries at hz
  by_cases hiv : iv.size = ivBytes
  · simp only [hiv, ↓reduceDIte, simulateQ_map, simulateQ_list_mapM, StateT.run_map,
      support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hO : ∀ e e', e < 2 ^ 32 → e' < 2 ^ 32 → p.otherInput t sec hiv chall3 sv e =
        p.otherInput t sec hiv chall3 sv e' → e = e' := fun e e' he he' h => by
      have h1 := p.extract_otherInput t sec hiv chall3 sv e
      rw [h, p.extract_otherInput t sec hiv chall3 sv e'] at h1
      have h2 := congrArg (fun b : ByteArray => b.extract iv.size b.size) h1
      simp only [Assay.Kat.Bytes.extract_append_size_size] at h2
      exact u32le_injective he he' h2.symm
    have hlt := p.nMult_lt hp
    have := mem_support_mapM_derive p _ (p.otherInput t sec hiv chall3 sv) (2 ^ 32) hO
      ?_ st₀ (f = false ∧ ∀ x, (st₀.2 x).isSome → x.1.extract 0 ivBytes ≠ iv) ?_
      (List.range p.nMult) ∅ (st₀, f) List.nodup_range (by simp)
      (fun e he => (List.mem_range.1 he).trans hlt) (by simp) (fun h => h.1) (by simp) w hw
    · exact ⟨this.1, fun x hx => (this.2 x hx).imp_right fun ⟨e, _, h⟩ =>
        h ▸ extract_ivBytes_of_extract hiv (p.extract_otherInput t sec hiv chall3 sv e)⟩
    · intro e s z hz
      simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind,
        StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hz
      obtain ⟨h1, h2⟩ := mem_support_idealRepeatImpl_pub _ s.1 s.2 y1 hy1
      obtain ⟨h3, h4⟩ := mem_support_idealRepeatImpl_derive _ y1.2.1 y1.2.2 y2 hy2
      refine ⟨by rw [h3, h2, h1]; rfl, fun u hu => ?_⟩
      rw [← h1]
      exact h4 u hu
    · intro h e
      rcases hx : (st₀.2 (p.otherInput t sec hiv chall3 sv e)).isSome
      · rfl
      · exact absurd (extract_ivBytes_of_extract hiv (p.extract_otherInput t sec hiv chall3 sv e))
          (h.2 _ hx)
  · simp only [hiv, ↓reduceDIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun h => h.1, fun x hx => .inl hx⟩

/-- The inputs at which the game's cache holds an IV hash. -/
def ParamSet.ivEntries (c : p.cmaSpec.QueryCache) : Set ByteArray :=
  {b | (c (.inl (.inr (.iv, b)))).isSome}

/-- The IVs that begin a derived input of a table. -/
def ivPrefixes (d : (p.H5In →ₒ H5Out).QueryCache) : Set ByteArray :=
  {v | ∃ x, (d x).isSome ∧ x.1.extract 0 ivBytes = v}

/-- **A world signer repeats a derivation only at a used IV**: the repeat flag is raised with
probability at most that of the start's IV beginning a derived input. -/
theorem ParamSet.prEvent_worldSignerWith_repeat_le (hp : p ∈ allParamSets) (D : ℕ)
    (start : ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState)) (sec : ℕ)
    (finish : p.TreeSignerState → TreeView p.TreeKey ByteArray → Array (ℕ × ℕ) →
      ProbComp (ByteArray × p.cmaSpec.QueryCache)) (st : SplitCache p.h5Spec p.H5In H5Out) :
    Pr{let z ← (simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
        (p.worldSignerWith t D start sec finish)).run (st, false)}[z.2.2 = true] ≤
      Pr{let a ← start}[a.2.2.2.2.1 ∈ ivPrefixes p st.2] := by
  classical
  rw [p.run_worldSignerWith_idealRepeat, prEvent_eq_wp_indicator, wp_bind,
    prEvent_eq_wp_indicator]
  refine wp_mono _ fun a => ?_
  split_ifs with ha
  · exact wp_le_const_of_support _ fun _ _ => by split_ifs <;> simp
  · rw [← prEvent_eq_wp_indicator]
    refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy h => ?_)
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨V, -, z, hz, r, -, rfl⟩ := hy
    have := (p.mem_support_gateQueries_idealRepeat t hp sec _ _ _ st false z hz).1
      ⟨rfl, fun x hx h => ha ⟨x, hx, h⟩⟩
    simp_all

open Classical in
/-- An IV hash lands in a set `P` with probability at most `1` if its input is cached, and
`|P| / 2^128` otherwise. -/
theorem ParamSet.wp_progQuery_iv_le (c' : p.byteSpec.QueryCache) (i : ByteArray)
    (P : Set ByteArray) :
    (wp ((p.progQuery (.inr (.iv, i))).run c') fun y =>
      if (y.1 : {b : ByteArray // b.size = ivBytes}).1 ∈ P then 1 else 0) ≤
      (if (c' (.inr (.iv, i))).isSome then 1 else 0) +
        P.encard * (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹ := by
  simp only [ParamSet.progQuery, isChallQuery, Bool.false_eq_true, ↓reduceIte]
  rcases hc : c' (.inr (.iv, i)) with _ | v
  · simp only [randomOracle.run_eq, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      zero_add, wp_bind, wp_pure]
    rw [← prEvent_eq_wp_indicator]
    have h := prEvent_uniformSample_apply_mem_set_le
      (α := {b : ByteArray // b.size = ivBytes}) Subtype.val_injective P
    rw [Nat.card_eq_fintype_card, Assay.card_byteString] at h
    exact_mod_cast h
  · simp only [randomOracle.run_eq, hc, Option.isSome_some, ↓reduceIte, wp_pure]
    split_ifs <;> simp

/-- **The tree-sampling signer's IV is fresh**: it begins a derived input of `d` with probability at
most the number of IV hashes in the cache plus the number of IVs of `d`, over `2^128`. -/
theorem ParamSet.prEvent_treeSignerStart_iv_mem_le (sk msg : ByteArray) (c : p.cmaSpec.QueryCache)
    (d : (p.H5In →ₒ H5Out).QueryCache) :
    Pr{let a ← p.treeSignerStart sk msg c}[a.2.2.2.2.1 ∈ ivPrefixes p d] ≤
      ((p.ivEntries c).encard + (ivPrefixes p d).encard) *
        (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹ := by
  classical
  unfold ParamSet.treeSignerStart
  rw [prEvent_eq_wp_indicator]
  simp only [wp_bind, wp_pure]
  refine wp_le_const_of_support _ fun g _ => ?_
  refine wp_le_const_of_support _ fun mu hmu => ?_
  -- the `μ` hash leaves the cache's IV hashes
  have hmu' : ∀ b, (mu.2 (.inr (.iv, b))).isSome → b ∈ p.ivEntries c := fun b hb => by
    simp only [ParamSet.progQuery, isChallQuery, Bool.false_eq_true, ↓reduceIte] at hmu
    have hne : (Sum.inr (HashTag.iv, b) : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) ≠
        .inr (.mu, sk.extract 0 p.owfInputBytes ++ owf p (sk.extract p.owfInputBytes
          (p.owfInputBytes + p.lambda / 8)) (sk.extract 0 p.owfInputBytes) ++ msg) := by simp
    rcases hc : c.fst (.inr (.mu, sk.extract 0 p.owfInputBytes ++ owf p (sk.extract
      p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) (sk.extract 0 p.owfInputBytes) ++ msg))
      with _ | v
    · simp only [randomOracle.run_eq, hc, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hmu
      obtain ⟨u, -, rfl⟩ := hmu
      rw [QueryCache.cacheQuery_of_ne _ _ hne] at hb
      simpa [ParamSet.ivEntries] using hb
    · simp only [randomOracle.run_eq, hc, support_pure, Set.mem_singleton_iff] at hmu
      subst hmu
      simpa [ParamSet.ivEntries] using hb
  have hstep : ∀ x : {b : ByteArray // b.size = ivBytes},
      (wp ((p.progQuery (.inr (.iv, x.1 ++ mu.1.1))).run mu.2) fun x1 =>
        wp ((p.uhashBy p.progQuery x1.1.1).run x1.2) fun _ =>
          if x1.1.1 ∈ ivPrefixes p d then (1 : ℝ≥0∞) else 0) ≤
      (if (mu.2 (.inr (.iv, x.1 ++ mu.1.1))).isSome then 1 else 0) +
        (ivPrefixes p d).encard * (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹ := fun x => by
    refine le_trans (le_of_eq ?_) (p.wp_progQuery_iv_le mu.2 _ (ivPrefixes p d))
    congr 1
    funext x1
    exact wp_const _ _
  refine (wp_mono _ hstep).trans ?_
  rw [wp_add, wp_const, ← prEvent_eq_wp_indicator, add_mul]
  refine add_le_add ?_ le_rfl
  have hinj : Function.Injective fun x : {b : ByteArray // b.size = ivBytes} =>
      x.1 ++ mu.1.1 := fun x y h => Subtype.ext (by
    have h' := congrArg (fun b : ByteArray => b.extract 0 ivBytes) h
    simp only at h'
    rwa [Assay.Kat.Bytes.extract_prefix_of_size _ _ x.2,
      Assay.Kat.Bytes.extract_prefix_of_size _ _ y.2] at h')
  have h := prEvent_uniformSample_apply_mem_set_le hinj
    {b | (mu.2 (.inr (.iv, b))).isSome}
  rw [Nat.card_eq_fintype_card, Assay.card_byteString] at h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul_left ?_ _)
  exact ENat.toENNReal_le.2 (Set.encard_le_encard fun b hb => hmu' b hb)

/-- The inputs at which a cache of the verifier's hashes holds an IV hash. -/
def ParamSet.ivSet (b : p.byteSpec.QueryCache) : Set ByteArray := {x | (b (.inr (.iv, x))).isSome}

/-- Writing an entry off the IV hashes keeps the IV hashes. -/
theorem ParamSet.ivSet_cacheQuery_of_ne (b : p.byteSpec.QueryCache) {q}
    (hq : ∀ x, q ≠ .inr (.iv, x))
    (u : p.byteSpec.Range q) : p.ivSet (b.cacheQuery q u) = p.ivSet b := by
  ext x
  simp only [ParamSet.ivSet, Set.mem_ofPred_eq]
  rw [QueryCache.cacheQuery_of_ne _ _ (hq x).symm]

/-- Writing an entry adds at most its input to the IV hashes. -/
theorem ParamSet.ivSet_cacheQuery_subset (b : p.byteSpec.QueryCache) (q) (u : p.byteSpec.Range q) :
    p.ivSet (b.cacheQuery q u) ⊆ insert (match q with | .inr (.iv, x) => x | _ => ByteArray.empty)
      (p.ivSet b) := by
  intro x hx
  by_cases h : q = .inr (.iv, x)
  · subst h; exact Set.mem_insert _ _
  · right
    simpa [ParamSet.ivSet, QueryCache.cacheQuery_of_ne _ _ (Ne.symm h)] using hx

/-- A step of the programming signer off the IV hashes keeps the IV hashes. -/
theorem ParamSet.ivSet_of_mem_support_progQuery (b : p.byteSpec.QueryCache) {q}
    (hq : ∀ x, q ≠ .inr (.iv, x)) (z) (hz : z ∈ support ((p.progQuery q).run b)) :
    p.ivSet z.2 = p.ivSet b := by
  unfold ParamSet.progQuery at hz
  split_ifs at hz
  · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact p.ivSet_cacheQuery_of_ne b hq u
  · rcases hb : b q with _ | v
    · simp only [randomOracle.run_eq, hb, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact p.ivSet_cacheQuery_of_ne b hq u
    · simp only [randomOracle.run_eq, hb, support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl

/-- A step of the programming signer at an IV hash adds at most its input. -/
theorem ParamSet.ivSet_of_mem_support_progQuery_iv (b : p.byteSpec.QueryCache) (x : ByteArray)
    (z) (hz : z ∈ support ((p.progQuery (.inr (.iv, x))).run b)) :
    p.ivSet z.2 ⊆ insert x (p.ivSet b) := by
  simp only [ParamSet.progQuery, isChallQuery, Bool.false_eq_true, ↓reduceIte] at hz
  rcases hb : b (.inr (.iv, x)) with _ | v
  · simp only [randomOracle.run_eq, hb, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact p.ivSet_cacheQuery_subset b _ u
  · simp only [randomOracle.run_eq, hb, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Set.subset_insert _ _

/-- Steps of the programming signer off the IV hashes keep the IV hashes. -/
theorem ParamSet.ivSet_of_mem_support_mapM_progQuery {α : Type} (f : α → ByteArray) :
    ∀ (l : List α) (b : p.byteSpec.QueryCache) (z),
      z ∈ support ((l.mapM fun a => p.progQuery (.inl (.inr (f a)))).run b) →
        p.ivSet z.2 = p.ivSet b
  | [], b, z, hz => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | a :: l, b, z, hz => by
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    exact (ParamSet.ivSet_of_mem_support_mapM_progQuery f l y.2 w hw).trans
      (p.ivSet_of_mem_support_progQuery b (q := .inl (.inr (f a))) (fun x => by simp) y hy)

/-- The leaf hash's key keeps the IV hashes. -/
theorem ParamSet.ivSet_of_mem_support_uhashBy (b : p.byteSpec.QueryCache) (iv : ByteArray) (z)
    (hz : z ∈ support ((p.uhashBy p.progQuery iv).run b)) : p.ivSet z.2 = p.ivSet b := by
  unfold ParamSet.uhashBy at hz
  split_ifs at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  · simp only [StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact p.ivSet_of_mem_support_progQuery b (q := .inl (.inl _)) (fun x => by simp) u hu

/-- The cache of the game's IV hashes is that of its verifier part. -/
theorem ParamSet.ivEntries_eq (c : p.cmaSpec.QueryCache) : p.ivEntries c = p.ivSet c.fst := by
  ext x; simp [ParamSet.ivEntries, ParamSet.ivSet]

/-- The tree-sampling signer's start adds at most one IV hash. -/
theorem ParamSet.ivSet_of_mem_support_treeSignerStart (sk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) (a) (ha : a ∈ support (p.treeSignerStart sk msg c)) :
    a.2.2.2.2.2.2.1 = c ∧ ∃ x, p.ivSet a.2.2.2.2.2.2.2 ⊆ insert x (p.ivSet c.fst) := by
  unfold ParamSet.treeSignerStart at ha
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ha
  obtain ⟨g, -, mu, hmu, ivPre, -, iv, hiv, u, hu, rfl⟩ := ha
  refine ⟨rfl, ivPre.1 ++ mu.1.1, ?_⟩
  rw [p.ivSet_of_mem_support_uhashBy iv.2 _ u hu]
  refine (p.ivSet_of_mem_support_progQuery_iv mu.2 _ iv hiv).trans ?_
  rw [p.ivSet_of_mem_support_progQuery c.fst (q := .inr (.mu, _)) (fun x => by simp) mu hmu]

/-- The batch vector commitment keeps the IV hashes. -/
theorem ParamSet.ivSet_of_mem_support_bavcViewBy (iv : ByteArray) (hidden : Array ℕ)
    (uhash : ByteArray) (V : TreeView p.TreeKey ByteArray) (b : p.byteSpec.QueryCache) (z)
    (hz : z ∈ support ((p.bavcViewBy p.progQuery iv hidden uhash V).run b)) :
    p.ivSet z.2 = p.ivSet b := by
  unfold ParamSet.bavcViewBy at hz
  simp only [StateT.run_bind, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hz
  obtain ⟨ys, hys, h, hh, rfl⟩ := hz
  exact (p.ivSet_of_mem_support_progQuery ys.2 (q := .inl (.inr _)) (fun x => by simp) h hh).trans
    (ParamSet.ivSet_of_mem_support_mapM_progQuery p _ _ b ys hys)

/-- Writing the grinding challenges keeps the IV hashes. -/
theorem ParamSet.ivSet_writeGrind (pre3 : ByteArray) :
    ∀ (ctr : ℕ) (us : List p.RawChallenge) (b : p.byteSpec.QueryCache),
      p.ivSet (p.writeGrind pre3 ctr us b) = p.ivSet b
  | _, [], b => rfl
  | ctr, u :: us, b => by
    rw [ParamSet.writeGrind, ParamSet.ivSet_writeGrind pre3 (ctr + 1) us,
      p.ivSet_cacheQuery_of_ne b (fun x => by simp)]

/-- **A signing grows the IV hashes and the derived IVs by at most one each.** -/
theorem ParamSet.encard_of_mem_support_treeWorldSigner (hp : p ∈ allParamSets) (D : ℕ)
    (sk msg : ByteArray) (c : p.cmaSpec.QueryCache) (st : SplitCache p.h5Spec p.H5In H5Out) (z)
    (hz : z ∈ support ((simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
      (p.treeWorldSigner t D sk msg c)).run (st, false))) :
    ((p.ivEntries z.1.2).encard : ℝ≥0∞) + (ivPrefixes p z.2.1.2).encard ≤
      (p.ivEntries c).encard + (ivPrefixes p st.2).encard + 2 := by
  rw [p.treeWorldSigner_eq, p.run_worldSignerWith_idealRepeat] at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨a, ha, V, -, zg, hzg, r, hr, rfl⟩ := hz
  obtain ⟨hac, x, hx⟩ := p.ivSet_of_mem_support_treeSignerStart sk msg c a ha
  have hρ : p.ivEntries r.2 ⊆ insert x (p.ivEntries c) := by
    rw [p.treeSignerFinishGv_eq] at hr
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨b, hb, c1, -, c2, -, rfl⟩ := hr
    rw [p.ivEntries_eq, p.ivEntries_eq]
    simp only [ParamSet.signOut, ParamSet.fst_withByte, ParamSet.ivSet_writeGrind]
    rw [p.ivSet_cacheQuery_of_ne _ (fun x => by simp),
      p.ivSet_cacheQuery_of_ne _ (fun x => by simp),
      p.ivSet_of_mem_support_bavcViewBy _ _ _ _ _ b hb]
    exact hx
  have hκ : ivPrefixes p zg.2.1.2 ⊆ insert a.2.2.2.2.1 (ivPrefixes p st.2) := by
    rintro v ⟨y, hy, rfl⟩
    rcases (p.mem_support_gateQueries_idealRepeat t hp _ _ _ _ st false zg hzg).2 y hy with h | h
    · exact .inr ⟨y, h, rfl⟩
    · exact .inl h
  have h1 := ENat.toENNReal_le.2 ((Set.encard_le_encard hρ).trans (Set.encard_insert_le _ _))
  have h2 := ENat.toENNReal_le.2 ((Set.encard_le_encard hκ).trans (Set.encard_insert_le _ _))
  push_cast at h1 h2
  calc _ ≤ ((p.ivEntries c).encard + 1 : ℝ≥0∞) + ((ivPrefixes p st.2).encard + 1) :=
        add_le_add h1 h2
    _ = _ := by ring

/-- Writing an entry adds at most one IV hash to the game's cache. -/
theorem ParamSet.encard_ivEntries_cacheQuery_le (c : p.cmaSpec.QueryCache) (q)
    (u : p.cmaSpec.Range q) :
    ((p.ivEntries (c.cacheQuery q u)).encard : ℝ≥0∞) ≤ (p.ivEntries c).encard + 1 := by
  have hs : p.ivEntries (c.cacheQuery q u) ⊆
      insert (match q with | .inl (.inr (.iv, x)) => x | _ => ByteArray.empty) (p.ivEntries c) := by
    intro x hx
    by_cases h : q = .inl (.inr (.iv, x))
    · subst h; exact Set.mem_insert _ _
    · right
      simpa [ParamSet.ivEntries, QueryCache.cacheQuery_of_ne _ _ (Ne.symm h)] using hx
  have := ENat.toENNReal_le.2 ((Set.encard_le_encard hs).trans (Set.encard_insert_le _ _))
  push_cast at this
  exact this

/-- **A repeated derivation in the ideal game of the tree-sampling signer**: against an adversary
making at most `qS` signing and `qH` hash queries, at most `(qS · qH + 2 · C(qS, 2)) / 2^128`,
for IVs of 16 bytes. -/
theorem ParamSet.prEvent_treeWorldSigner_repeat_le (hp : p ∈ allParamSets) (D : ℕ)
    (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray →
      OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
        (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldSignQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldHashQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qH) :
    Pr{let keys ← gen
       let z ← (simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
        (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
          (fun msg c => p.treeWorldSigner t D keys.2 msg c) (main keys.1)
          (p.h5Judge t keys.1))).run ((∅, ∅), false)}[z.2.2 = true] ≤
      (qS * qH + qS.choose 2 * 2) * (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹ := by
  -- Strategy: Assay's repeat-flag bound per key pair, with the IV hashes of the cache and the
  -- derived IVs as the resource.
  let _ : MeasurableSpace (ByteArray × ByteArray) := ⊤
  simp only [prEvent_bind_bind_eq_lintegral_of_discrete]
  refine (MeasureTheory.lintegral_mono (g := fun _ =>
    (qS * qH + qS.choose 2 * 2 : ℝ≥0∞) * (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹)
      fun keys => ?_).trans ?_
  · have h := prEvent_worldRun_repeat_le (fun msg c => p.treeWorldSigner t D keys.2 msg c)
      (main keys.1) (p.h5Judge t keys.1) (fun c => ((p.ivEntries c).encard : ℝ≥0∞))
      (fun d => ((ivPrefixes p d).encard : ℝ≥0∞)) (ζ := 0)
      (β := (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹) (g := 2)
      (fun c q u => p.encard_ivEntries_cacheQuery_le c q u)
      (fun msg c st => by
        rw [zero_add, p.treeWorldSigner_eq]
        exact (p.prEvent_worldSignerWith_repeat_le t hp D _ _ _ st).trans
          (p.prEvent_treeSignerStart_iv_mem_le keys.2 msg c st.2))
      (fun msg c st z hz => p.encard_of_mem_support_treeWorldSigner t hp D keys.2 msg c st z hz)
      (hS keys.1) (hH keys.1) (∅, ∅)
    refine h.trans (le_of_eq ?_)
    simp [ParamSet.ivEntries, ivPrefixes]
  · rw [MeasureTheory.lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end FAEST
