/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.VoleResponse
public import FAEST.LeafCommitBinding
public import Assay.Kat.Bytes
public import Assay.Vole.UniqueChoice

/-!
# Extracting the committed seeds from the hash queries

The straight-line extractor of the specification's extractable binding (Lemma 10.19) reads
the commitment `h` of a VOLE commitment back through the queries made to `H1`: the unique
known preimage of `h` is `H1(com of tree 0) ‖ … ‖ H1(com of tree τ-1)`, the unique known
preimage of each block is the tree's leaf commitments, and every leaf commitment determines
its seed by exhaustive search over the keys. This file proves the deterministic part: if every
input that an accepted reconstruction hashes was known, `H1` has no collision among the known
inputs, and no leaf commitment has two seeds, then the extracted seeds are the reconstructed
seeds off the hidden leaves, so (`voleReconstruct_eq_some`) the verifier's response is the
extracted response. The random-oracle half, that these conditions fail only with small
probability, is separate.

## Main definitions

* `FAEST.ParamSet.extractedSeed` — the extractor's seed of a leaf, from the known `H1` inputs.
* `FAEST.ParamSet.bavcQueries` — the inputs that the reconstruction hashes with `H1`.
* `FAEST.ParamSet.extractedResponse` — the extracted response function on challenges.

## Main results

* `FAEST.ParamSet.prg_congr_key` — the PRG reads only the first `λ/8` bytes of its key.
* `FAEST.extractedSeed_eq` — with the known inputs, no collision and no ambiguous seed, the
  extracted seeds are the reconstructed ones off the hidden leaves.
* `FAEST.extractedResponse_eq` — then the accepted reconstruction is the extracted response.
* `FAEST.bavcQueries_subset_of_late` — the known inputs cover an accepted reconstruction when
  no later query hashes into a node of the commitment's time.
-/

@[expose] public section

namespace FAEST

open Assay (uniqueChoice uniqueChoice_eq_some existsUnique_preimage)
open Assay.Kat.Bytes (extract_foldl_append_block getElem?_flatMap_range)

open VCVio.Algorithms VCVio.Algorithms.Rijndael

/-- The key that `key` acts as: its first `λ/8` bytes, padded with zeros. -/
def ParamSet.normKey (p : ParamSet) (key : ByteArray) : ByteArray :=
  ⟨(Array.range (p.lambda / 8)).map key.get!⟩

/-- A normalized key has `λ/8` bytes. -/
theorem ParamSet.size_normKey (p : ParamSet) (key : ByteArray) :
    (p.normKey key).size = p.lambda / 8 := by
  simp [ParamSet.normKey, ByteArray.size]

/-- The PRG's key schedule has `λ/8` key bytes. -/
theorem ParamSet.four_mul_prgCipher_nk {p : ParamSet} (hp : p ∈ allParamSets) :
    4 * p.prgCipher.nk = p.lambda / 8 := by
  rcases lambda_cases p hp with h | h | h <;>
    simp [ParamSet.prgCipher, h, Shape.aes128, Shape.aes192, Shape.aes256]

/-- The PRG reads only the first `λ/8` bytes of its key. -/
theorem ParamSet.prg_congr_key {p : ParamSet} (hp : p ∈ allParamSets) {key key' : ByteArray}
    (h : ∀ i < p.lambda / 8, key.get! i = key'.get! i) (iv : ByteArray) (tweak len : ℕ) :
    p.prg key iv tweak len = p.prg key' iv tweak len := by
  -- The key enters only through the first `4 nk` words of the schedule.
  have hw : (Array.range (4 * p.prgCipher.nk)).map (fun i => key.get! i) =
      (Array.range (4 * p.prgCipher.nk)).map fun i => key'.get! i := by
    refine Array.ext (by simp) fun i h1 _ => ?_
    simp only [Array.size_map, Array.size_range] at h1
    simp only [Array.getElem_map, Array.getElem_range]
    exact h i (p.four_mul_prgCipher_nk hp ▸ h1)
  have hs : expandKey p.prgCipher key = expandKey p.prgCipher key' := by
    simp only [expandKey, hw]
  simp only [ParamSet.prg, hs]

/-- A key and its normalization give the same PRG output. -/
theorem ParamSet.prg_normKey {p : ParamSet} (hp : p ∈ allParamSets) (key iv : ByteArray)
    (tweak len : ℕ) : p.prg (p.normKey key) iv tweak len = p.prg key iv tweak len := by
  refine p.prg_congr_key hp (fun i hi => ?_) iv tweak len
  simp [ParamSet.normKey, ByteArray.get!, hi]

/-- A key and its normalization give the same leaf seed and commitment. -/
theorem ParamSet.leafCommit_normKey {p : ParamSet} (hp : p ∈ allParamSets) (key iv uhash : ByteArray)
    (i : ℕ) (hem : p.em = false) :
    p.leafCommit (p.normKey key) iv uhash i = p.leafCommit key iv uhash i := by
  simp only [ParamSet.leafCommit, hem, Bool.false_eq_true, ↓reduceIte, p.prg_normKey hp]

/-! ## The reconstruction's seeds and hash inputs -/

/-- The first leaf of tree `i` is the number of leaves of the trees before it. -/
theorem ParamSet.leafOffset_eq_sum (p : ParamSet) (i : ℕ) :
    p.leafOffset i = ((List.range i).map p.width).sum := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ParamSet.leafOffset, List.range_succ, List.foldl_append, ← ParamSet.leafOffset, ih]
    simp

/-- The verifier's seed of leaf `j` of tree `i`. -/
theorem ParamSet.getElem!_treeSeeds (p : ParamSet) (hidden : Array ℕ) (keys : Array ByteArray)
    (iv uhash : ByteArray) {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) :
    (p.treeSeeds hidden keys iv uhash)[p.leafOffset i + j]! =
      if j = hidden[i]! then ByteArray.empty
      else (p.leafCommit keys[p.posInTree i j]! iv uhash i).1 := by
  -- The flattened list, read through `getElem?`.
  have h := getElem?_flatMap_range (fun i => (List.range (p.width i)).map fun j =>
    if j = hidden[i]! then ByteArray.empty
    else (p.leafCommit keys[p.posInTree i j]! iv uhash i).1) p.tau i hi j (by simpa using hj)
  simp only [List.length_map, List.length_range] at h
  rw [ParamSet.treeSeeds, getElem!_def, List.getElem?_toArray, p.leafOffset_eq_sum, h]
  simp [hj]

/-- The verifier's expanded leaf `j` of tree `i`. -/
theorem ParamSet.getElem!_treeLeaves (p : ParamSet) (hidden : Array ℕ) (keys : Array ByteArray)
    (iv uhash : ByteArray) {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) :
    (p.treeLeaves hidden keys iv uhash)[p.leafOffset i + j]! =
      if j = hidden[i]! then (ByteArray.empty, ByteArray.empty)
      else p.leafCommit keys[p.posInTree i j]! iv uhash i := by
  -- The flattened list, read through `getElem?`.
  have h := getElem?_flatMap_range (fun i => (List.range (p.width i)).map fun j =>
    if j = hidden[i]! then (ByteArray.empty, ByteArray.empty)
    else p.leafCommit keys[p.posInTree i j]! iv uhash i) p.tau i hi j (by simpa using hj)
  simp only [List.length_map, List.length_range] at h
  rw [ParamSet.treeLeaves, getElem!_def, List.getElem?_toArray, p.leafOffset_eq_sum, h]
  simp [hj]

/-- The seeds of the expanded leaves are the verifier's seeds. -/
theorem ParamSet.map_fst_treeLeaves (p : ParamSet) (hidden : Array ℕ) (keys : Array ByteArray)
    (iv uhash : ByteArray) :
    (p.treeLeaves hidden keys iv uhash).map Prod.fst = p.treeSeeds hidden keys iv uhash := by
  -- Map the first component through the flattened list.
  simp only [ParamSet.treeLeaves, ParamSet.treeSeeds, List.map_toArray, List.map_flatMap,
    List.map_map]
  congr 1
  refine List.flatMap_congr fun i _ => List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- The commitments read from the expanded leaves are the verifier's commitments. -/
theorem ParamSet.treeComsOf_treeLeaves (p : ParamSet) (decom : ByteArray) (hidden : Array ℕ)
    (keys : Array ByteArray) (iv uhash : ByteArray) {i : ℕ} (hi : i < p.tau) :
    p.treeComsOf decom hidden (p.treeLeaves hidden keys iv uhash) i =
      p.treeComs decom hidden keys iv uhash i := by
  -- Leaf by leaf, through `getElem!_treeLeaves`.
  simp only [ParamSet.treeComsOf, ParamSet.treeComs]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  split_ifs with hji
  · rfl
  · rw [p.getElem!_treeLeaves hidden keys iv uhash hi (List.mem_range.1 hj), ite_eq_right hji]

/-- The reconstruction as the trees' commitments and seeds (`treeComs`, `treeSeeds`). -/
theorem ParamSet.bavcReconstructWith_eq (p : ParamSet) (hash0 hash1 : ByteArray → ByteArray)
    (decom : ByteArray) (hidden : Array ℕ) (iv : ByteArray) :
    p.bavcReconstructWith hash0 hash1 decom hidden iv =
      (p.bavcKeys decom hidden iv).map fun keys =>
        let uhash := if p.em then ByteArray.empty else hash0 iv
        (hash1 (((List.range p.tau).map fun i =>
            hash1 (p.treeComs decom hidden keys iv uhash i)).foldl (· ++ ·) ByteArray.empty),
          p.treeSeeds hidden keys iv uhash) := by
  -- The expanded leaves give the same commitments and seeds.
  unfold ParamSet.bavcReconstructWith
  congr 1
  funext keys
  simp only [ParamSet.map_fst_treeLeaves]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  rw [p.treeComsOf_treeLeaves decom hidden keys iv _ (List.mem_range.1 hi)]

/-- The inputs that the reconstruction hashes with `H1`: the concatenation of the trees'
hashes, then each tree's commitments. -/
def ParamSet.bavcQueries (p : ParamSet) (hash0 hash1 : ByteArray → ByteArray)
    (decom : ByteArray) (hidden : Array ℕ) (iv : ByteArray) : Option (List ByteArray) :=
  (p.bavcKeys decom hidden iv).map fun keys =>
    let uhash := if p.em then ByteArray.empty else hash0 iv
    (((List.range p.tau).map fun i =>
        hash1 (p.treeComs decom hidden keys iv uhash i)).foldl (· ++ ·) ByteArray.empty) ::
      (List.range p.tau).map fun i => p.treeComs decom hidden keys iv uhash i

/-- The size in bytes of an `H1` output, `2λ/8`. -/
def ParamSet.h1Bytes (p : ParamSet) : ℕ := 2 * (p.lambda / 8)

/-- The extractor's seed of leaf `j` of tree `i`, from the known `H1` inputs `known`: the unique
known preimage of `h`, its block `i`, the unique known preimage of that block, its commitment
`j`, and the unique seed of a key with that commitment; `none` if a preimage or the seed is
missing or not unique. -/
noncomputable def ParamSet.extractedSeed (p : ParamSet) (known : Set ByteArray)
    (hash1 : ByteArray → ByteArray) (h iv uhash : ByteArray) (i j : ℕ) : Option ByteArray :=
  (uniqueChoice fun x => x ∈ known ∧ hash1 x = h).bind fun x =>
    (uniqueChoice fun y => y ∈ known ∧
        hash1 y = x.extract (p.h1Bytes * i) (p.h1Bytes * (i + 1))).bind fun y =>
      uniqueChoice fun s => ∃ r : ByteArray, r.size = p.lambda / 8 ∧
        p.leafCommit r iv uhash i = (s, y.extract (p.comBytes * j) (p.comBytes * (j + 1)))

/-- A FAEST leaf commitment has `comBytes` bytes. -/
theorem ParamSet.size_leafCommit_snd {p : ParamSet} (hem : p.em = false) (key iv uhash : ByteArray)
    (i : ℕ) : (p.leafCommit key iv uhash i).2.size = p.comBytes := by
  simp [ParamSet.leafCommit, hem, bytesOf, Assay.size_toLE, ParamSet.comBytes, ParamSet.nLeafCom]

/-- **The extracted seeds are the reconstructed seeds.** If a FAEST reconstruction with the
hashes `H0`, `H1` returns `(h, seeds)`, every input it hashes with `H1` is known, `H1` has
fixed-size outputs and no collision among the known inputs, the opening holds the hidden
leaves' commitments, and no key pair of size `λ/8` gives two seeds with one commitment, then
the extractor reads every seed off the hidden leaves back from the known queries. -/
theorem extractedSeed_eq {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    {hash0 hash1 : ByteArray → ByteArray} {known : Set ByteArray}
    {decom iv h : ByteArray} {hidden : Array ℕ} {seeds : Array ByteArray}
    (hr : p.bavcReconstructWith hash0 hash1 decom hidden iv = some (h, seeds))
    (hq : ∀ qs, p.bavcQueries hash0 hash1 decom hidden iv = some qs → ∀ x ∈ qs, x ∈ known)
    (hsize : ∀ x, (hash1 x).size = p.h1Bytes) (hinj : Set.InjOn hash1 known)
    (hdecom : p.tau * p.comBytes ≤ decom.size)
    (hamb : ∀ i < p.tau, ∀ r r' : ByteArray, r.size = p.lambda / 8 → r'.size = p.lambda / 8 →
      (p.leafCommit r iv (hash0 iv) i).2 = (p.leafCommit r' iv (hash0 iv) i).2 →
        (p.leafCommit r iv (hash0 iv) i).1 = (p.leafCommit r' iv (hash0 iv) i).1)
    {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) (hji : j ≠ hidden[i]!) :
    p.extractedSeed known hash1 h iv (hash0 iv) i j = some seeds[p.leafOffset i + j]! := by
  -- Follow the reconstruction's hash inputs down to leaf `j` of tree `i`.
  rw [ParamSet.bavcReconstructWith_eq] at hr
  obtain ⟨keys, hk, hrk⟩ := Option.map_eq_some_iff.1 hr
  simp only [hem, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hrk
  obtain ⟨rfl, rfl⟩ := hrk
  set tc := fun i => p.treeComs decom hidden keys iv (hash0 iv) i with htc
  set outer := ((List.range p.tau).map fun i => hash1 (tc i)).foldl (· ++ ·) ByteArray.empty
  have hqs := hq (outer :: (List.range p.tau).map tc) (by simp [ParamSet.bavcQueries, hk, hem, outer, tc])
  -- The outer input is the unique known preimage of `h`.
  have hout : outer ∈ known := hqs outer (by simp [outer])
  -- Its block `i` is the hash of tree `i`'s commitments.
  have eb : outer.extract (p.h1Bytes * i) (p.h1Bytes * (i + 1)) = hash1 (tc i) := by
    rw [extract_foldl_append_block _ (by simp [hsize]) i (by simpa using hi)]
    simp
  have htci : tc i ∈ known :=
    hqs (tc i) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  -- Its block `j` is leaf `j`'s commitment.
  set key := keys[p.posInTree i j]!
  have ec : (tc i).extract (p.comBytes * j) (p.comBytes * (j + 1)) =
      (p.leafCommit key iv (hash0 iv) i).2 := by
    simp only [htc, ParamSet.treeComs]
    rw [extract_foldl_append_block _ ?_ j (by simpa using hj)]
    · simp [hji, key]
    · simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
      rintro b x hx rfl
      split_ifs
      · simp only [ByteArray.size_extract]
        have : (i + 1) * p.comBytes ≤ p.tau * p.comBytes := Nat.mul_le_mul_right _ hi
        rw [Nat.min_eq_left (by omega), Nat.add_mul]
        omega
      · exact p.size_leafCommit_snd hem _ _ _ _
  -- The seed is unique among keys of `λ/8` bytes; the normalized key is one.
  have h2 : ∃! s, ∃ r : ByteArray, r.size = p.lambda / 8 ∧
      p.leafCommit r iv (hash0 iv) i = (s, (p.leafCommit key iv (hash0 iv) i).2) := by
    refine ⟨(p.leafCommit key iv (hash0 iv) i).1, ⟨p.normKey key, p.size_normKey key, ?_⟩, ?_⟩
    · rw [p.leafCommit_normKey hp _ _ _ _ hem]
    · rintro s ⟨r, hr, hrs⟩
      have := hamb i hi r (p.normKey key) hr (p.size_normKey key)
        (by rw [hrs, p.leafCommit_normKey hp _ _ _ _ hem])
      rw [hrs, p.leafCommit_normKey hp _ _ _ _ hem] at this
      exact this
  rw [ParamSet.getElem!_treeSeeds p hidden keys iv _ hi hj, ite_eq_right hji, ParamSet.extractedSeed,
    uniqueChoice_eq_some (existsUnique_preimage hinj hout) ⟨hout, rfl⟩, Option.bind_some, eb,
    uniqueChoice_eq_some (existsUnique_preimage hinj htci) ⟨htci, rfl⟩, Option.bind_some, ec]
  exact uniqueChoice_eq_some h2
    ⟨p.normKey key, p.size_normKey key, by rw [p.leafCommit_normKey hp _ _ _ _ hem]⟩

/-- **Queries made after the commitment are not used.** Let `K` be the `H1` inputs known when
the commitment `h` was made and `M` a set of values that were nodes then: `h`, and the blocks of
every known preimage of `h`. If no input queried later (in `Q`, outside `K`) hashes into `M`,
every input that a reconstruction to `h` hashes, all queried, was known. -/
theorem bavcQueries_subset_of_late {p : ParamSet} {hash0 hash1 : ByteArray → ByteArray}
    {K M Q : Set ByteArray} {decom iv h : ByteArray} {hidden : Array ℕ}
    {seeds : Array ByteArray}
    (hr : p.bavcReconstructWith hash0 hash1 decom hidden iv = some (h, seeds))
    (hQ : ∀ qs, p.bavcQueries hash0 hash1 decom hidden iv = some qs → ∀ x ∈ qs, x ∈ Q)
    (hsize : ∀ x, (hash1 x).size = p.h1Bytes)
    (hmark : h ∈ M ∧ ∀ x ∈ K, hash1 x = h → ∀ i < p.tau,
      x.extract (p.h1Bytes * i) (p.h1Bytes * (i + 1)) ∈ M)
    (hlate : ∀ x ∈ Q, x ∉ K → hash1 x ∉ M) :
    ∀ qs, p.bavcQueries hash0 hash1 decom hidden iv = some qs → ∀ x ∈ qs, x ∈ K := by
  -- The outer input hashes to `h ∈ M`, so it was known; then its blocks are in `M`, and the
  -- trees' inputs hash to them, so they were known too.
  rw [ParamSet.bavcReconstructWith_eq] at hr
  obtain ⟨keys, hk, hrk⟩ := Option.map_eq_some_iff.1 hr
  simp only [Prod.mk.injEq] at hrk
  obtain ⟨rfl, -⟩ := hrk
  set uhash := if p.em then ByteArray.empty else hash0 iv
  set tc := fun i => p.treeComs decom hidden keys iv uhash i with htc
  set outer := ((List.range p.tau).map fun i => hash1 (tc i)).foldl (· ++ ·) ByteArray.empty
  have hqs : p.bavcQueries hash0 hash1 decom hidden iv =
      some (outer :: (List.range p.tau).map tc) := by
    simp [ParamSet.bavcQueries, hk, outer, tc, uhash]
  have hQ' := hQ _ hqs
  have known_of : ∀ x ∈ Q, hash1 x ∈ M → x ∈ K := fun x hx hM => by
    by_contra hK
    exact hlate x hx hK hM
  have hout : outer ∈ K := known_of outer (hQ' outer (by simp)) hmark.1
  intro qs hqs' x hx
  rw [hqs, Option.some.injEq] at hqs'
  subst hqs'
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hout
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hi
    refine known_of _ (hQ' _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))) ?_
    have eb : outer.extract (p.h1Bytes * i) (p.h1Bytes * (i + 1)) = hash1 (tc i) := by
      rw [extract_foldl_append_block _ (by simp [hsize]) i (by simpa using hi)]
      simp
    rw [← eb]
    exact hmark.2 outer hout rfl i hi

/-! ## The extracted response -/

/-- The extractor's seeds, small tree by small tree (empty where a seed was not extracted). -/
noncomputable def ParamSet.extractedSeeds (p : ParamSet) (known : Set ByteArray)
    (hash1 : ByteArray → ByteArray) (h iv uhash : ByteArray) : Array ByteArray :=
  ((List.range p.tau).flatMap fun i => (List.range (p.width i)).map fun j =>
    (p.extractedSeed known hash1 h iv uhash i j).getD ByteArray.empty).toArray

open Classical in
/-- **The extracted response function**: at `chall_3`, the verifier's response of the extracted
seeds if every seed off the hidden leaves that `chall_3` names was extracted; otherwise none.
It depends only on what was known when the commitment was made. -/
noncomputable def ParamSet.extractedResponse (p : ParamSet) (hash5 : ByteArray → ByteArray)
    (t : Crt.Tables) (known : Set ByteArray)
    (hash1 : ByteArray → ByteArray) (h iv uhash c cMult chall3 : ByteArray) :
    Option (Array ℕ × Array ℕ) :=
  if ∀ i < p.tau, ∀ x < p.width i, x ≠ (p.decodeChallenge chall3)[i]! →
      (p.extractedSeed known hash1 h iv uhash i x).isSome then
    some (p.voleResponse hash5 t iv chall3 (p.extractedSeeds known hash1 h iv uhash) c cMult)
  else none

/-- **Extractable binding, deterministic part.** Under the conditions of `extractedSeed_eq`,
an accepted VOLE reconstruction to `h` is the extracted response at its challenge. -/
theorem extractedResponse_eq {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    {hash0 hash1 hash5 : ByteArray → ByteArray} {known : Set ByteArray} {t : Crt.Tables}
    {iv chall3 decom c cMult : ByteArray} {r : VoleReconstruction}
    (hr : p.voleReconstructWith hash0 hash1 hash5 t iv chall3 decom c cMult = some r)
    (hq : ∀ qs, p.bavcQueries hash0 hash1 decom (p.decodeChallenge chall3) iv = some qs →
      ∀ x ∈ qs, x ∈ known)
    (hsize : ∀ x, (hash1 x).size = p.h1Bytes) (hinj : Set.InjOn hash1 known)
    (hdecom : p.tau * p.comBytes ≤ decom.size)
    (hamb : ∀ i < p.tau, ∀ r r' : ByteArray, r.size = p.lambda / 8 → r'.size = p.lambda / 8 →
      (p.leafCommit r iv (hash0 iv) i).2 = (p.leafCommit r' iv (hash0 iv) i).2 →
        (p.leafCommit r iv (hash0 iv) i).1 = (p.leafCommit r' iv (hash0 iv) i).1) :
    p.extractedResponse hash5 t known hash1 r.h iv (hash0 iv) c cMult chall3 =
      some (r.qRows, r.qBar) := by
  -- Every seed off the hidden leaves is extracted and equals the opening's.
  obtain ⟨seeds, hb, -, hresp⟩ := voleReconstructWith_eq_some hr
  have hseed : ∀ i < p.tau, ∀ x < p.width i, x ≠ (p.decodeChallenge chall3)[i]! →
      p.extractedSeed known hash1 r.h iv (hash0 iv) i x = some seeds[p.leafOffset i + x]! :=
    fun i hi x hx hne => extractedSeed_eq hp hem hb hq hsize hinj hdecom hamb hi hx hne
  rw [ParamSet.extractedResponse, ite_eq_left fun i hi x hx hne => by
    simp [hseed i hi x hx hne]]
  refine congrArg some (hresp _ fun i hi x hx hne => ?_).symm
  have hx' : x < p.width i := hx
  -- The extracted array's entry is the extracted seed.
  have h := getElem?_flatMap_range (fun i => (List.range (p.width i)).map fun j =>
    (p.extractedSeed known hash1 r.h iv (hash0 iv) i j).getD ByteArray.empty) p.tau i hi x
    (by simpa using hx')
  simp only [List.length_map, List.length_range] at h
  have he : (p.extractedSeeds known hash1 r.h iv (hash0 iv))[p.leafOffset i + x]! =
      seeds[p.leafOffset i + x]! := by
    rw [ParamSet.extractedSeeds, getElem!_def, List.getElem?_toArray, p.leafOffset_eq_sum, h]
    simp [hx', hseed i hi x hx' hne, ← p.leafOffset_eq_sum]
  exact he.symm

end FAEST
