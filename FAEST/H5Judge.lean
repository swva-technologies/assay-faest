/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.H5Oracle

/-!
# The verifier with `H5` as an oracle

The verifier hashes, for each gate, its key `K_e` with `H5`. `verifyBy` is the verifier in any
monad, with its hash queries and the gate keys' hashes (`kv`) given; `verifyQ` is the instance
with the hashes as queries and `H5` a function (`verifyQ_eq_verifyBy`). `h5Judge` is the forgery
judge with `H5` asked through the oracle `h5Spec`; against a table it is the forgery judge on
`verifyCma` with `hash5Of` (`simulateQ_h5Judge`).

## Main definitions

* `FAEST.ParamSet.verifyBy` — the verifier in a monad.
* `FAEST.ParamSet.h5Judge` — the forgery judge with `H5` as an oracle.

## Main statements

* `FAEST.ParamSet.verifyQ_eq_verifyBy` — `verifyQ` is `verifyBy` with the gate hashes computed.
* `FAEST.ParamSet.simulateQ_h5Judge` — against a table, `h5Judge` is the forgery judge.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Crt Assay.RandomOracle

variable (p : ParamSet) (t : Crt.Tables)

/-- The verifier's view of the VOLE from the opening's commitment `h`, the leaf seeds and the gate
keys' hashes `hk`. -/
def ParamSet.voleFromBavcG (iv chall3 c cMult h : ByteArray) (seeds : Array ByteArray)
    (hk : Array ℕ) : VoleReconstruction :=
  let response := p.voleResponseG t chall3
    (p.verifierRows iv seeds (p.decodeChallenge chall3) c) cMult hk
  ⟨matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda, h, response.1,
    response.2⟩

section generic

variable {m : Type → Type} [Monad m] (byteQ : (q : _) → m (p.byteSpec.Range q))
  (kv : ByteArray → Array ℕ → m (Array ℕ))

/-- **The verifier in a monad**: `verifyQ` with its hash queries `byteQ` and the gate keys'
hashes `kv iv qRowsRaw`. -/
def ParamSet.verifyBy (pk msg sig : ByteArray) : m Bool := do
  let s := p.sigFields sig
  if pk.size ≠ p.pkBytes ∨ sig.size ≠ p.sigBytes ∨ p.grindOk s.chall3 = false then
    return false
  let hidden := p.decodeChallenge s.chall3
  let mu ← byteQ (.inr (.mu, p.pkIn pk ++ p.pkOut pk ++ msg))
  let iv ← byteQ (.inr (.iv, s.ivPre ++ mu.1))
  let uhash ← byteQ (.inl (.inl iv.1))
  match p.bavcKeys s.decom hidden iv.1 with
  | none => return false
  | some keys =>
    let ys ← (List.range p.tau).mapM fun i =>
      byteQ (.inl (.inr (p.treeComs s.decom hidden keys iv.1 uhash.1 i)))
    let h ← byteQ (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
    let seeds := p.treeSeeds hidden keys iv.1 uhash.1
    let hk ← kv iv.1 (p.verifierRows iv.1 seeds hidden s.c)
    let vr := p.voleFromBavcG t iv.1 s.chall3 s.c s.cMult h.1 seeds hk
    let ch1 ← byteQ (.inr (.chall1, mu.1 ++ vr.h ++ s.c ++ s.cMult ++ s.ivPre))
    let ch2 ← byteQ (.inr (.chall2, ch1.1 ++ s.uTilde ++
      p.verifierDHash ch1.1 vr s.uTilde ++ s.d))
    let ch3 ← byteQ (.inr (.chall3, ch2.1 ++
      bytesOf (p.verifierA0 pk ch2.1 vr s) (p.lambda / 8) ++ s.a1toi ++ s.ctr))
    return ch3.1 == s.chall3

end generic

/-- **`verifyQ` is `verifyBy`** with the hash queries and the gate hashes computed by `hash5`. -/
theorem ParamSet.verifyQ_eq_verifyBy (hash5 : ByteArray → ByteArray) (pk msg sig : ByteArray) :
    p.verifyQ hash5 t pk msg sig =
      p.verifyBy t p.byteQuery (fun iv q => pure (p.keyValues hash5 t iv q)) pk msg sig := by
  unfold ParamSet.verifyQ ParamSet.verifyBy
  dsimp only
  split_ifs
  · rfl
  · refine bind_congr fun mu => bind_congr fun iv => bind_congr fun uhash => ?_
    cases p.bavcKeys (p.sigFields sig).decom (p.decodeChallenge (p.sigFields sig).chall3) iv.1 with
    | none => rfl
    | some keys =>
      simp only [pure_bind]
      rfl

/-- **A monad morphism commutes with `verifyBy`.** -/
theorem ParamSet.simulateQ_verifyBy {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec'))
    (byteQ : (q : _) → OracleComp spec (p.byteSpec.Range q))
    (kv : ByteArray → Array ℕ → OracleComp spec (Array ℕ)) (pk msg sig : ByteArray) :
    simulateQ impl (p.verifyBy t byteQ kv pk msg sig) =
      p.verifyBy t (fun q => simulateQ impl (byteQ q)) (fun iv q => simulateQ impl (kv iv q))
        pk msg sig := by
  unfold ParamSet.verifyBy
  dsimp only
  split_ifs
  · simp
  · simp only [simulateQ_bind]
    refine bind_congr fun mu => bind_congr fun iv => bind_congr fun uhash => ?_
    split
    · simp
    · simp [simulateQ_list_mapM]

/-- The oracles of the chosen-message game with `H5` as an oracle: sampling, the signer's hash
functions, then `H5`. -/
abbrev ParamSet.h5JudgeSpec := unifSpec + (p.cmaSpec + p.h5Spec)

/-- A query to one of the verifier's hash functions, with `H5` as an oracle. -/
def ParamSet.h5ByteQuery (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) :
    OracleComp p.h5JudgeSpec (p.byteSpec.Range q) :=
  liftM (p.h5JudgeSpec.query (.inr (.inl (.inl q))))

/-- **The gate keys' hashes as `H5` queries**: for each gate, `H5` at `(iv, e, L_e)`. At an IV of
another length every hash is that of the empty string, as `hash5Of` gives. -/
def ParamSet.h5KeyValues (iv : ByteArray) (qRowsRaw : Array ℕ) :
    OracleComp p.h5JudgeSpec (Array ℕ) :=
  if hiv : iv.size = ivBytes then
    List.toArray <$> (List.range p.nMult).mapM fun e =>
      (fun y : H5Out => bitsOf y.1) <$> liftM (p.h5JudgeSpec.query
        (.inr (.inr ⟨p.h5Point iv e (p.gateLeft t qRowsRaw e), p.size_h5Point hiv e _⟩)))
  else pure (p.keyValues (fun _ => ByteArray.empty) t iv qRowsRaw)

/-- **The forgery judge with `H5` as an oracle.** -/
noncomputable def ParamSet.h5Judge (pk : ByteArray) (z : ByteArray × ByteArray)
    (log : QueryLog (ByteArray →ₒ ByteArray)) : OracleComp p.h5JudgeSpec Bool :=
  forgeryJudge (fun pk msg sig => p.verifyBy t p.h5ByteQuery (p.h5KeyValues t) pk msg sig) pk z log

/-- Against a table, the gate keys' `H5` queries are `keyValues` with `hash5Of`. -/
theorem ParamSet.simulateQ_h5KeyValues (g : p.H5In → H5Out) (iv : ByteArray) (q : Array ℕ) :
    simulateQ (tableAnswer p.cmaSpec g) (p.h5KeyValues t iv q) =
      pure (p.keyValues (p.hash5Of g) t iv q) := by
  unfold ParamSet.h5KeyValues
  split_ifs with hiv
  · rw [simulateQ_map, simulateQ_list_mapM]
    have hq : ∀ e, simulateQ (tableAnswer p.cmaSpec g) ((fun y : H5Out => bitsOf y.1) <$>
        (liftM (p.h5JudgeSpec.query (.inr (.inr ⟨p.h5Point iv e (p.gateLeft t q e),
          p.size_h5Point hiv e _⟩))) : OracleComp p.h5JudgeSpec H5Out)) =
        pure (p.gateHashWith (p.hash5Of g) iv e (p.gateLeft t q e)) := by
      intro e
      rw [p.gateHashWith_hash5Of g hiv]
      simp [tableAnswer]
    simp only [hq]
    rw [List.mapM_pure, map_pure]
    simp only [ParamSet.keyValues]
    rw [← List.toArray_range, List.map_toArray]
  · simp only [simulateQ_pure]
    congr 1
    have hne : ∀ e l, ¬(iv ++ u32le e ++ bytesOf l (p.lambda / 8)).size =
        ivBytes + 4 + p.lambda / 8 := by
      intro e l h
      simp [ByteArray.size_append, size_u32le, bytesOf, Assay.size_toLE] at h
      exact hiv h
    simp only [ParamSet.keyValues, ParamSet.gateHashWith, ParamSet.hash5Of, hne, ↓reduceDIte]

/-- **Against a table, the judge is the forgery judge on `verifyCma` with `hash5Of`.** -/
theorem ParamSet.simulateQ_h5Judge (g : p.H5In → H5Out) (pk : ByteArray)
    (z : ByteArray × ByteArray) (log : QueryLog (ByteArray →ₒ ByteArray)) :
    simulateQ (tableAnswer p.cmaSpec g) (p.h5Judge t pk z log) =
      forgeryJudge (p.verifyCma (p.hash5Of g) t) pk z log := by
  unfold ParamSet.h5Judge forgeryJudge ParamSet.verifyCma
  rw [simulateQ_bind, p.verifyQ_eq_verifyBy, p.simulateQ_verifyBy, p.simulateQ_verifyBy]
  simp only [p.simulateQ_h5KeyValues, simulateQ_pure]
  rfl

/-- **The tree-sampling signer over a uniform `H5`, against the ideal derivation world**: the
signer-swap game with the tree-sampling signer at hybrid depth `D`, over a uniform table for `H5`
(the forger's and the judge's `H5` queries answered by it), is won at most as often as, in
VCVio's ideal game (the points `O_e` answered by an independent table), the judge accepts or
some point `O_e` the signer derived lies, at its encoding under the witness key, in the final
`H5` cache. -/
theorem ParamSet.prEvent_treeSigner_table_le_ideal (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (D : ℕ) :
    Pr{let b ← (do
        let g ← $ᵗ (p.H5In → H5Out)
        signerGame gen
          (samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
            (fun _ sk _ s V => p.treeSignerFinish (p.hash5Of g) t sk s V) (p.treeViewHybrid D))
          (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
          (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] ≤
      Pr{let keys ← gen
         let z ← (simulateQ (SecretEncoding.idealImpl p.h5Spec p.H5In H5Out)
          (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
            (fun msg c => p.treeWorldSigner t D keys.2 msg c) (main keys.1)
            (p.h5Judge t keys.1))).run (∅, ∅)}[
        z.1 = true ∨ ∃ x, (z.2.2 x).isSome ∧
          (z.2.1 (p.keyEncoding.enc (p.skKey keys.2) x)).isSome] := by
  -- Strategy: Assay's hop, with the signer and the judge against a table identified.
  have h := prEvent_signerGame_table_le_ideal (hs := p.cmaSpec) p.keyEncoding p.skKey gen
    (fun _ sk msg c => p.treeWorldSigner t D sk msg c) main (p.h5Judge t)
  have hs : ∀ g : p.H5In → H5Out,
      samplingSigner (PK := ByteArray) (fun _ sk msg c => p.treeSignerStart sk msg c)
        (fun _ sk _ s V => p.treeSignerFinish (p.hash5Of g) t sk s V) (p.treeViewHybrid D) =
      fun (_ : ByteArray) sk msg c => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
        (simulateQ (p.keyEncoding.deriveImpl (p.skKey sk)) (p.treeWorldSigner t D sk msg c)) := by
    intro g
    funext pk sk msg c
    exact (p.simulateQ_treeWorldSigner t D g pk sk msg c).symm
  have hj : ∀ g : p.H5In → H5Out, forgeryJudge (p.verifyCma (p.hash5Of g) t) =
      fun pk a log => simulateQ (tableAnswer p.cmaSpec g) (p.h5Judge t pk a log) := by
    intro g
    funext pk a log
    exact (p.simulateQ_h5Judge t g pk a log).symm
  simp only [hs, hj]
  exact h

end FAEST
