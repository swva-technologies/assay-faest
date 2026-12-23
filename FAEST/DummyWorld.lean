/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.SignatureSwap
public import FAEST.H5Judge

/-!
# The whole chosen-message game with the key-free signer

The per-signature swap of `FAEST.SignatureSwap`, summed over the signing queries, takes the
chosen-message game of the tree-sampling signer to a game whose signer never reads the secret
key.

* `ParamSet.prEvent_ideal_le_dummy`: per key pair, the ideal game is at most the domain game of
  the dummy-witness signer, plus a repeated derivation, plus `2 · 2^-λ` per signing query.
* `ParamSet.bitsOf_extendWitness_mod`: for the sets without the Even–Mansour shape, the low `λ`
  bits of an extended witness are its key.
* `ParamSet.keyFreeWorldSigner`, `ParamSet.dummyWorldSigner_eq_keyFree`: with the dummy witness of
  a key `key0`, the dummy-witness signer reads only the public key.
* `ParamSet.prEvent_treeSigner_table_le_keyFree`: **the whole game**: the table game of the
  tree-sampling signer is at most the key-free signer's domain game, plus a repeated derivation,
  plus `2 · 2^-λ` per signing query.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec SecretEncoding
open scoped ENNReal
namespace FAEST
open Crt VCVio.Algorithms.Rijndael Assay.BinaryField
variable (p : ParamSet) (t : Crt.Tables)

/-- The tree-sampling signer's start carries an IV of `ivBytes` bytes and the hidden leaves of its
grinding outcome. -/
theorem ParamSet.treeSignerStart_support (sk msg : ByteArray) (c : p.cmaSpec.QueryCache)
    {a : (ByteArray × Array ℕ × ByteArray) × p.TreeSignerState}
    (ha : a ∈ support (p.treeSignerStart sk msg c)) :
    a.2.2.2.2.1.size = ivBytes ∧ a.1.2.1 = p.grindHidden a.2.1.1 := by
  unfold ParamSet.treeSignerStart at ha
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ha
  obtain ⟨g, -, mu, -, ivPre, -, iv, -, u, -, rfl⟩ := ha
  exact ⟨iv.1.2, rfl⟩

/-- A depth with `4 · leaves ≤ 2^D` lies past every hidden leaf. -/
theorem ParamSet.log_posInTree_lt (g : Option (ByteArray × ℕ)) {D : ℕ}
    (hD : 4 * p.leaves ≤ 2 ^ D) {i : ℕ} (hi : i < p.tau) :
    Nat.log 2 (2 * p.posInTree i (p.grindHidden g)[i]! + 2) < D := by
  have h : p.posInTree i (p.grindHidden g)[i]! < 2 * p.leaves - 1 :=
    p.posInTree_lt hi (decodeChallenge_lt p ((g.map Prod.fst).getD ByteArray.empty) i hi)
  exact Nat.log_lt_of_lt_pow (by omega) (by omega)

/-- **The dummy-witness signer of a key** in the domain world: the tree-sampling signer's start,
the derivation mask moved by `L = w ⊕ w0`, and the dummy-witness finish. -/
noncomputable def ParamSet.dummyWorldSigner (D : ℕ) (w0 sk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) : OracleComp p.h5World (ByteArray × p.cmaSpec.QueryCache) :=
  let owfIn := sk.extract 0 p.owfInputBytes
  let key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)
  p.worldSignerWith t D (p.treeSignerStart sk msg c)
    (p.skKey sk ^^^ witnessDiff (p.extendWitness key owfIn) w0 % 2 ^ p.lambda)
    (p.dummyFinish t w0 owfIn (owf p key owfIn))

/-- **The ideal game against the dummy-witness signer, for one key pair**: an event of the ideal
game (the judge accepts, or a derived input lies at its encoding in the public cache) is at most
the event in the domain world with the dummy-witness signer, plus a repeated derivation, plus
`2 · 2^-λ` per signing query. -/
theorem ParamSet.prEvent_ideal_le_dummy (hp : p ∈ allParamSets)
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (pk sk : ByteArray) (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (hw : (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
      (sk.extract 0 p.owfInputBytes)).size = p.ell / 8)
    (w0 : ByteArray) (hw0 : w0.size = p.ell / 8)
    (main : OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {N : ℕ}
    (hN : main.IsQueryBoundP (IsWorldSignQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) N)
    {D : ℕ} (hD : 4 * p.leaves ≤ 2 ^ D) :
    Pr{let z ← (simulateQ (idealImpl p.h5Spec p.H5In H5Out)
          (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
            (fun msg c => p.treeWorldSigner t D sk msg c) main (p.h5Judge t pk))).run (∅, ∅)}[
        z.1 = true ∨
          ∃ x, (z.2.2 x).isSome ∧ (z.2.1 (p.keyEncoding.enc (p.skKey sk) x)).isSome] ≤
      Pr{let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
          (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
            (fun msg c => p.dummyWorldSigner t D w0 sk msg c) main
            (p.h5Judge t pk))).run (∅, ∅)}[
        z.1 = true ∨ ∃ x ∈ z.2.2, (z.2.1 (p.keyEncoding.enc (p.skKey sk) x)).isSome] +
      Pr{let z ← (simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
          (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
            (fun msg c => p.treeWorldSigner t D sk msg c) main (p.h5Judge t pk))).run
              ((∅, ∅), false)}[z.2.2 = true] +
      N * (2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹) := by
  -- Strategy: fresh derivations up to a repeat; their domain; the per-call swap.
  let _ : MeasurableSpace (Bool × DomainState p.h5Spec p.H5In) := ⊤
  refine (prEvent_idealImpl_le_freshImpl_add _ _ _).trans ?_
  refine (add_le_add (?_ : _ ≤ _ + N * (2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹)) le_rfl).trans
    (le_of_eq (add_right_comm _ _ _))
  have hdom : (domainOf ((∅, ∅) : SplitCache p.h5Spec p.H5In H5Out)) = (∅, ∅) := by
    simp only [domainOf, Prod.mk.injEq, true_and]; ext x; simp
  have hfresh := map_run_simulateQ_freshImpl (pub := p.h5Spec) (X := p.H5In) (R := H5Out)
    (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
      (fun msg c => p.treeWorldSigner t D sk msg c) main (p.h5Judge t pk)) (∅, ∅)
  rw [hdom] at hfresh
  have hP : Pr{let z ← (simulateQ (freshImpl p.h5Spec p.H5In H5Out)
      (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
        (fun msg c => p.treeWorldSigner t D sk msg c) main (p.h5Judge t pk))).run (∅, ∅)}[
      z.1 = true ∨
        ∃ x, (z.2.2 x).isSome ∧ (z.2.1 (p.keyEncoding.enc (p.skKey sk) x)).isSome] =
      Pr{let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
        (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
          (fun msg c => p.treeWorldSigner t D sk msg c) main (p.h5Judge t pk))).run (∅, ∅)}[
      z.1 = true ∨ ∃ x ∈ z.2.2, (z.2.1 (p.keyEncoding.enc (p.skKey sk) x)).isSome] := by
    rw [← hfresh, prEvent_map]
    rfl
  rw [hP]
  refine (prEvent_le_prEvent_add_measureETVDist _ _ _ measurable_from_top).trans
    (add_le_add le_rfl ?_)
  refine measureETVDist_worldRun_le _ _ _ _ main _ hN (fun msg c st => ?_) _
  rw [p.treeWorldSigner_eq t D sk msg c]
  exact p.measureETVDist_worldSigner_dummy_le t hp htab hcrt hbasis hshape sk w0 hsk hacc hw hw0 D
    _ (fun a ha => by
      obtain ⟨h1, h2⟩ := p.treeSignerStart_support sk msg c ha
      exact ⟨h1, h2, fun i hi => by rw [h2]; exact p.log_posInTree_lt _ hD hi⟩) _ st

/-- The extended witness of a key starts with the key. -/
theorem ParamSet.extract_extendWitness (hp : p ∈ allParamSets)
    {key : ByteArray} (hkey : key.size = p.lambda / 8) (x : ByteArray) :
    (p.extendWitness key x).extract 0 (p.lambda / 8) = key := by
  cases hem : p.em
  swap
  · have h1 : key.extract 0 (p.lambda / 8) = key := by
      rw [← hkey, ByteArray.extract_zero_size]
    simp only [ParamSet.extendWitness, hem, ↓reduceIte, h1]
    exact Assay.Kat.Bytes.extract_prefix_of_size _ _ hkey
  · obtain ⟨hl, hinc, hsh, hnk, -, -, -, h4, -, hcnk, hcnb, hcr⟩ := keyShape p hp hem
    have hEs : (expandKey p.cipher key).size = 16 * (p.rounds + 1) := by
      rw [expandKey_size _ (by rw [hcnk]; rcases hsh with h | h | h <;> omega)
        (by rw [hcnk, hcnb, hcr]; omega), hcnb, hcr]
    have hks : key.data.size = p.lambda / 8 := hkey
    apply ByteArray.ext
    simp only [ByteArray.data_extract]
    rw [extendWitness_aes hp hem, concatBlocks_extract _ (by rw [hEs]; omega), ← hl,
      extract_expandKey hp hem hkey, Array.append_assoc]
    apply Array.ext (by simp [hks])
    intro i h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]
    rw [Array.getElem_append_left (by omega)]

/-- **The extended witness's first `λ` bits are the key.** -/
theorem ParamSet.bitsOf_extendWitness_mod (hp : p ∈ allParamSets)
    {key : ByteArray} (hkey : key.size = p.lambda / 8) (x : ByteArray) :
    bitsOf (p.extendWitness key x) % 2 ^ p.lambda = bitsOf key := by
  unfold bitsOf
  rw [← eight_mul_lambda_div hp, ofLE_mod_two_pow, p.extract_extendWitness hp hkey]

/-- The tree-sampling signer's start from the public key's parts: the one-way function's input
and output. -/
noncomputable def ParamSet.pkStart (owfIn owfOut msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState) := do
  let g ← p.grindDraw grindFuel 0
  let mu ← (p.progQuery (.inr (.mu, owfIn ++ owfOut ++ msg))).run c.fst
  let ivPre ← $ᵗ {b : ByteArray // b.size = ivBytes}
  let iv ← (p.progQuery (.inr (.iv, ivPre.1 ++ mu.1.1))).run mu.2
  let u ← (p.uhashBy p.progQuery iv.1.1).run iv.2
  pure ((iv.1.1, p.grindHidden g.1, u.1), (g, mu.1.1, ivPre.1, iv.1.1, u.1, c, u.2))

/-- The tree-sampling signer's start reads the secret key only through the public key. -/
theorem ParamSet.treeSignerStart_eq_pkStart (sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    p.treeSignerStart sk msg c = p.pkStart (sk.extract 0 p.owfInputBytes)
      (owf p (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
        (sk.extract 0 p.owfInputBytes)) msg c :=
  rfl

/-- **The key-free signer**: from the public key `owfIn ‖ owfOut` and a fixed dummy key `key0`,
the tree-sampling start, derivation mask `key0` and the finish with the dummy witness of `key0`. -/
noncomputable def ParamSet.keyFreeWorldSigner (D : ℕ) (key0 pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) : OracleComp p.h5World (ByteArray × p.cmaSpec.QueryCache) :=
  let owfIn := pk.extract 0 p.owfInputBytes
  let owfOut := pk.extract p.owfInputBytes pk.size
  p.worldSignerWith t D (p.pkStart owfIn owfOut msg c) (bitsOf key0)
    (p.dummyFinish t (p.extendWitness key0 owfIn) owfIn owfOut)

/-- **The dummy-witness signer is key-free**: with the dummy witness of a key `key0`, its
derivation mask is `key0`, so it reads the secret key only through the public key. -/
theorem ParamSet.dummyWorldSigner_eq_keyFree (hp : p ∈ allParamSets)
    (D : ℕ) (key0 sk msg : ByteArray) (c : p.cmaSpec.QueryCache)
    (hkey0 : key0.size = p.lambda / 8) (hsk : sk.size = p.owfInputBytes + p.lambda / 8) :
    let owfIn := sk.extract 0 p.owfInputBytes
    let pk := owfIn ++ owf p (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) owfIn
    p.dummyWorldSigner t D (p.extendWitness key0 owfIn) sk msg c =
      p.keyFreeWorldSigner t D key0 pk msg c := by
  intro owfIn pk
  have hin : owfIn.size = p.owfInputBytes := by simp [owfIn, hsk]
  have hkey : (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)).size =
      p.lambda / 8 := by simp [hsk]
  have h1 : pk.extract 0 p.owfInputBytes = owfIn := by
    exact Assay.Kat.Bytes.extract_prefix_of_size _ _ hin
  have h2 : pk.extract p.owfInputBytes pk.size =
      owf p (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) owfIn := by
    have := Assay.Kat.Bytes.extract_append_size_size owfIn
      (owf p (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) owfIn)
    rwa [hin] at this
  have hmask : p.skKey sk ^^^ witnessDiff (p.extendWitness (sk.extract p.owfInputBytes
      (p.owfInputBytes + p.lambda / 8)) owfIn) (p.extendWitness key0 owfIn) % 2 ^ p.lambda =
      bitsOf key0 := by
    unfold witnessDiff ParamSet.skKey
    rw [Nat.xor_mod_two_pow, p.bitsOf_extendWitness_mod hp hkey,
      p.bitsOf_extendWitness_mod hp hkey0, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  unfold ParamSet.dummyWorldSigner ParamSet.keyFreeWorldSigner
  simp only [h1, h2]
  rw [hmask, p.treeSignerStart_eq_pkStart]

/-- **From the table game to the key-free signer**: for FAEST-λ, the chosen-message game of the
tree-sampling signer against a uniform `H5` table is won at most as often as, in the domain world
with the key-free signer of a dummy key `key0`, the judge accepts or some derived input lies at
its encoding under the real key in the public cache, plus a repeated derivation in the ideal
game, plus `2 · 2^-λ` per signing query. -/
theorem ParamSet.prEvent_treeSigner_table_le_keyFree (hp : p ∈ allParamSets)
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) [Fact (Irreducible p.field.modulus)]
    (gen : ProbComp (ByteArray × ByteArray)) (key0 : ByteArray)
    (hkey0 : key0.size = p.lambda / 8)
    (hgen : ∀ keys ∈ support gen, keys.2.size = p.owfInputBytes + p.lambda / 8 ∧
      keyAccepted (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true ∧
      (p.extendWitness (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
        (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      (p.extendWitness key0 (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      keys.1 = keys.2.extract 0 p.owfInputBytes ++ owf p (keys.2.extract p.owfInputBytes
        (p.owfInputBytes + p.lambda / 8)) (keys.2.extract 0 p.owfInputBytes))
    (main : ByteArray →
      OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
        (ByteArray × ByteArray)) {N : ℕ}
    (hN : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldSignQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) N)
    {D : ℕ} (hD : 4 * p.leaves ≤ 2 ^ D) :
    Pr{let b ← (do
        let g ← $ᵗ (p.H5In → H5Out)
        signerGame gen
          (samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
            (fun _ sk _ s V => p.treeSignerFinish (p.hash5Of g) t sk s V) (p.treeViewHybrid D))
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] ≤
      Pr{let keys ← gen
         let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
          (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
            (fun msg c => p.keyFreeWorldSigner t D key0 keys.1 msg c) (main keys.1)
            (p.h5Judge t keys.1))).run (∅, ∅)}[
        z.1 = true ∨ ∃ x ∈ z.2.2, (z.2.1 (p.keyEncoding.enc (p.skKey keys.2) x)).isSome] +
      Pr{let keys ← gen
         let z ← (simulateQ (idealRepeatImpl p.h5Spec p.H5In H5Out)
          (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
            (fun msg c => p.treeWorldSigner t D keys.2 msg c) (main keys.1)
            (p.h5Judge t keys.1))).run ((∅, ∅), false)}[z.2.2 = true] +
      N * (2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹) := by
  -- Strategy: the ideal game (Assay's hop); per key pair, the swap to the dummy-witness signer of
  -- `key0` (`prEvent_ideal_le_dummy`), which is the key-free signer.
  refine (p.prEvent_treeSigner_table_le_ideal t gen main D).trans ?_
  let _ : MeasurableSpace (ByteArray × ByteArray) := ⊤
  simp only [prEvent_bind_bind_eq_lintegral_of_discrete]
  have hpt := fun keys (hk : keys ∈ support gen) => by
    obtain ⟨hsk, hacc, hw, hw0, hpk⟩ := hgen keys hk
    have h := p.prEvent_ideal_le_dummy t hp htab hcrt hbasis hshape keys.1 keys.2 hsk hacc hw
      (p.extendWitness key0 (keys.2.extract 0 p.owfInputBytes)) hw0 (main keys.1) (hN keys.1) hD
    have hfun : (fun msg c => p.dummyWorldSigner t D
        (p.extendWitness key0 (keys.2.extract 0 p.owfInputBytes)) keys.2 msg c) =
        fun msg c => p.keyFreeWorldSigner t D key0 keys.1 msg c := by
      funext msg c
      rw [hpk]
      exact p.dummyWorldSigner_eq_keyFree t hp D key0 keys.2 msg c hkey0 hsk
    rw [hfun] at h
    exact h
  refine (MeasureTheory.lintegral_mono_ae ((evalDist.ae_of_forall_mem_support gen
    (· ∈ support gen) MeasurableSet.of_discrete fun _ h => h).mono hpt)).trans ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const,
    MeasureTheory.lintegral_add_left measurable_from_top, MeasureTheory.lintegral_const]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))

end FAEST
