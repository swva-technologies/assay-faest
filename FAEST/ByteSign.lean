/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteOracle
public import VCVio.CryptoFoundations.SignatureAlg

/-!
# Signing against random oracles

FAEST signing (`FAEST.ParamSet.signWith`) with its hash functions as random oracles on byte
strings: the verifier's (`FAEST.ParamSet.byteSpec`) and `H3`, which derives the root key and
`iv_pre` from the secret key, `μ` and the randomness `ρ` (`FAEST.ParamSet.randSpec`). The gate
hash `H5` stays a fixed function (SHAKE), as in the verifier.

`FAEST.ParamSet.signBy` asks the signer's hash calls through given functions in any monad, and
`FAEST.ParamSet.signQ` makes them oracle queries: `μ`, `H3`, `iv`, `H0`,
`H1` of each small tree's commitments and of their hashes, `chall_1`, `chall_2`, and one
`chall_3` per grinding counter. `FAEST.ParamSet.byteSigAlg` is the byte-level signature scheme
with these oracles, which signs with fresh randomness `ρ`; its EUF-CMA experiment is VCVio's
`SignatureAlg.unforgeableExperiment`.

## Main definitions

* `FAEST.ParamSet.randSpec`, `FAEST.ParamSet.cmaSpec` — `H3`, and all the signer's oracles.
* `FAEST.ParamSet.signQ` — signing with oracle queries.
* `FAEST.ParamSet.byteSigAlg` — the byte-level signature scheme against random oracles.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp

/-- The values of `H3`: the root key and `iv_pre`, `λ/8 + 16` bytes. -/
abbrev ParamSet.RandValue (p : ParamSet) : Type :=
  {b : ByteArray // b.size = p.lambda / 8 + ivBytes}

/-- `H3` has an answer: the zero string. -/
instance (p : ParamSet) : Nonempty p.RandValue :=
  ⟨⟨⟨Array.replicate _ 0⟩, Array.size_replicate⟩⟩

/-- `H3` as an oracle on byte strings. -/
abbrev ParamSet.randSpec (p : ParamSet) : OracleSpec ByteArray := ByteArray →ₒ p.RandValue

/-- **The signer's hash functions as random oracles**: the verifier's, then `H3`. -/
abbrev ParamSet.cmaSpec (p : ParamSet) :
    OracleSpec (((ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) ⊕ ByteArray) :=
  p.byteSpec + p.randSpec

/-- Uniform values of `H3`. -/
noncomputable instance ParamSet.sampleableRand (p : ParamSet) : SampleableType p.RandValue :=
  SampleableType.ofFintype p.RandValue

/-- A query to one of the verifier's hash functions, among the signer's oracles. -/
abbrev ParamSet.cmaQuery (p : ParamSet) (t : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) :
    OracleComp (unifSpec + p.cmaSpec) (p.byteSpec.Range t) :=
  liftM ((unifSpec + p.cmaSpec).query (.inr (.inl t)))

/-- A query to `H3`. -/
abbrev ParamSet.randQuery (p : ParamSet) (x : ByteArray) :
    OracleComp (unifSpec + p.cmaSpec) p.RandValue :=
  liftM ((unifSpec + p.cmaSpec).query (.inr (.inr x)))

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

section generic

variable {m : Type → Type} [Monad m] (byteQ : (q : _) → m (p.byteSpec.Range q))

/-- Grinding with the hashes asked through `byteQ`: from counter `ctr`, for at most `fuel`
counters, ask `chall_3 = H2_3(pre_3 ‖ ctr)` until it passes the grinding check and opens the
commitment. -/
def ParamSet.grindBy (bavc : Bavc) (pre3 : ByteArray) :
    ℕ → ℕ → m (Option (ByteArray × ByteArray × ℕ))
  | 0, _ => pure none
  | fuel + 1, ctr => do
    let chall3 ← byteQ (.inr (.chall3, pre3 ++ u32le ctr))
    match p.grindOpen bavc chall3.1 with
    | some decom => pure (some (decom, chall3.1, ctr))
    | none => ParamSet.grindBy bavc pre3 fuel (ctr + 1)

/-- The batch vector commitment with the hashes asked through `byteQ`: `uhash = H0(iv)` (none for
FAEST-EM), `H1` of each small tree's commitments, and `h = H1` of their concatenation. -/
def ParamSet.bavcCommitBy (rootKey iv : ByteArray) : m Bavc := do
  let nodes := p.ggmNodes rootKey iv
  let uhash ← if p.em then pure ByteArray.empty else
    (fun u => u.1) <$> byteQ (.inl (.inl iv))
  let trees := (List.range p.tau).map (p.commitLeaves nodes iv uhash)
  let ys ← trees.mapM fun l => byteQ (.inl (.inr (concatComs l)))
  let h ← byteQ (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
  return ⟨nodes, (trees.flatMap fun l => l.map Prod.fst).toArray,
    (trees.flatMap fun l => l.map Prod.snd).toArray, h.1⟩

/-- **Signing with the hashes asked through `byteQ`**, and `H3` through `h3` on
`owf_key ‖ μ` (the randomness `ρ` appended by `h3`): `signWith` with each hash call except `H5`
asked, computed from the answers before it; the empty string if grinding runs out of
counters. -/
def ParamSet.signBy (h3 : ByteArray → m p.RandValue) (sk msg : ByteArray) : m ByteArray := do
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let witness := p.extendWitness owfKey owfIn
  let mu ← byteQ (.inr (.mu, owfIn ++ owfOut ++ msg))
  let h3v ← h3 (owfKey ++ mu.1)
  let rootKey := h3v.1.extract 0 lb
  let ivPre := h3v.1.extract lb (lb + ivBytes)
  let iv ← byteQ (.inr (.iv, ivPre ++ mu.1))
  let bavc ← p.bavcCommitBy byteQ rootKey iv.1
  let vc := p.voleCommitOf hash5 t rootKey iv.1 bavc
  let chall1 ← byteQ (.inr (.chall1, mu.1 ++ vc.bavc.h ++ vc.c ++ vc.cMult ++ ivPre))
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := p.elemsBytes (p.voleHash chall1.1 (uBits ++ vc.uBar))
  let vTilde := p.elemsBytes (p.voleHash chall1.1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let chall2 ← byteQ (.inr (.chall2, chall1.1 ++ uTilde ++ vTilde ++ d))
  let a := p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut chall2.1
  let a1toi := p.elemsBytes (a.extract 1 7)
  let pre3 := chall2.1 ++ bytesOf a[0]! lb ++ a1toi
  let out ← p.grindBy byteQ vc.bavc pre3 grindFuel 0
  return match out with
    | some (decom, chall3, ctr) =>
      vc.c ++ vc.cMult ++ uTilde ++ d ++ a1toi ++ decom ++ chall3 ++ ivPre ++ u32le ctr
    | none => ByteArray.empty

/-- **The commitment phase of signing**: `μ`, `H3`'s output, the IV and the batch vector
commitment, as `signBy` computes them before its first challenge. -/
def ParamSet.commitBy (h3 : ByteArray → m p.RandValue) (sk msg : ByteArray) :
    m (ByteArray × ByteArray × ByteArray × Bavc) := do
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let mu ← byteQ (.inr (.mu, owfIn ++ owfOut ++ msg))
  let h3v ← h3 (owfKey ++ mu.1)
  let rootKey := h3v.1.extract 0 lb
  let ivPre := h3v.1.extract lb (lb + ivBytes)
  let iv ← byteQ (.inr (.iv, ivPre ++ mu.1))
  let bavc ← p.bavcCommitBy byteQ rootKey iv.1
  return (mu.1, h3v.1, iv.1, bavc)

/-- **The challenge phase of signing**, from the commitment phase's output: the three challenge
hashes and grinding. -/
def ParamSet.respondBy (sk : ByteArray) (cm : ByteArray × ByteArray × ByteArray × Bavc) :
    m ByteArray := do
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let witness := p.extendWitness owfKey owfIn
  let (mu, h3v, iv, bavc) := cm
  let rootKey := h3v.extract 0 lb
  let ivPre := h3v.extract lb (lb + ivBytes)
  let vc := p.voleCommitOf hash5 t rootKey iv bavc
  let chall1 ← byteQ (.inr (.chall1, mu ++ vc.bavc.h ++ vc.c ++ vc.cMult ++ ivPre))
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := p.elemsBytes (p.voleHash chall1.1 (uBits ++ vc.uBar))
  let vTilde := p.elemsBytes (p.voleHash chall1.1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let chall2 ← byteQ (.inr (.chall2, chall1.1 ++ uTilde ++ vTilde ++ d))
  let a := p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut chall2.1
  let a1toi := p.elemsBytes (a.extract 1 7)
  let pre3 := chall2.1 ++ bytesOf a[0]! lb ++ a1toi
  let out ← p.grindBy byteQ vc.bavc pre3 grindFuel 0
  return match out with
    | some (decom, chall3, ctr) =>
      vc.c ++ vc.cMult ++ uTilde ++ d ++ a1toi ++ decom ++ chall3 ++ ivPre ++ u32le ctr
    | none => ByteArray.empty

/-- Signing is its commitment phase, then its challenge phase. -/
theorem ParamSet.signBy_eq_commitBy_bind [LawfulMonad m] (h3 : ByteArray → m p.RandValue)
    (sk msg : ByteArray) :
    p.signBy hash5 t byteQ h3 sk msg = p.commitBy byteQ h3 sk msg >>= p.respondBy hash5 t byteQ sk
        := by
  simp [ParamSet.signBy, ParamSet.commitBy, ParamSet.respondBy]

end generic

/-- **Signing with oracle queries** under the randomness `ρ`: `signBy` with every hash an oracle
query, `H3` at `owf_key ‖ μ ‖ ρ`. -/
def ParamSet.signQ (sk msg rho : ByteArray) : OracleComp (unifSpec + p.cmaSpec) ByteArray :=
  p.signBy hash5 t p.cmaQuery (fun pre => p.randQuery (pre ++ rho)) sk msg

/-- The verifier's oracles answered by the signer's. -/
def ParamSet.byteToCma : QueryImpl (unifSpec + p.byteSpec) (OracleComp (unifSpec + p.cmaSpec))
    where
  toFun
    | .inl n => liftM ((unifSpec + p.cmaSpec).query (.inl n))
    | .inr q => p.cmaQuery q

/-- The verifier with oracle queries, among the signer's oracles. -/
def ParamSet.verifyCma (pk msg sig : ByteArray) : OracleComp (unifSpec + p.cmaSpec) Bool :=
  simulateQ p.byteToCma (p.verifyQ hash5 t pk msg sig)

/-- **The byte-level signature scheme against random oracles**: keys from `gen`, signing with
fresh randomness `ρ` of `λ/8` bytes (`signQ`), and verification (`verifyQ`). -/
noncomputable def ParamSet.byteSigAlg (gen : ProbComp (ByteArray × ByteArray)) :
    SignatureAlg (OracleComp (unifSpec + p.cmaSpec)) ByteArray ByteArray ByteArray ByteArray where
  keygen := liftM gen
  sign _ sk msg := do
    let rho ← liftM ($ᵗ (Vector UInt8 (p.lambda / 8)) : ProbComp _)
    p.signQ hash5 t sk msg ⟨rho.toArray⟩
  verify pk msg sig := p.verifyCma hash5 t pk msg sig

/-! ## Simulating the signer's oracles -/

section simulate

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  (impl : QueryImpl spec (OracleComp spec'))
  (byteQ : (q : _) → OracleComp spec (p.byteSpec.Range q))

/-- Grinding commutes with simulating its queries. -/
theorem simulateQ_grindBy (bavc : Bavc) (pre3 : ByteArray) : ∀ fuel ctr,
    simulateQ impl (p.grindBy byteQ bavc pre3 fuel ctr) =
      p.grindBy (fun q => simulateQ impl (byteQ q)) bavc pre3 fuel ctr
  | 0, _ => by simp [ParamSet.grindBy]
  | fuel + 1, ctr => by
    simp only [ParamSet.grindBy, simulateQ_bind]
    refine bind_congr fun chall3 => ?_
    split <;> simp [simulateQ_grindBy bavc pre3 fuel (ctr + 1)]

/-- The batch vector commitment commutes with simulating its queries. -/
theorem simulateQ_bavcCommitBy (rootKey iv : ByteArray) :
    simulateQ impl (p.bavcCommitBy byteQ rootKey iv) =
      p.bavcCommitBy (fun q => simulateQ impl (byteQ q)) rootKey iv := by
  unfold ParamSet.bavcCommitBy
  cases p.em <;> simp [List.mapM_map, Function.comp_def]

/-- **Signing commutes with simulating its queries.** -/
theorem simulateQ_signBy (h3 : ByteArray → OracleComp spec p.RandValue) (sk msg : ByteArray) :
    simulateQ impl (p.signBy hash5 t byteQ h3 sk msg) =
      p.signBy hash5 t (fun q => simulateQ impl (byteQ q)) (fun pre => simulateQ impl (h3 pre)) sk
          msg := by
  unfold ParamSet.signBy
  simp [simulateQ_bavcCommitBy, simulateQ_grindBy]

end simulate

/-! ## Against fixed answers -/

/-- The signer's hash functions read from fixed answers `f` to its oracles, indexed as in
`signWith`; `H5` is SHAKE. -/
def ParamSet.hashOfAnswers (f : (q : _) → p.cmaSpec.Range q) : ℕ → ByteArray → ByteArray
  | 0, x => (f (.inl (.inl (.inl x)))).1
  | 1, x => (f (.inl (.inl (.inr x)))).1
  | 3, x => (f (.inr x)).1
  | 4, x => (f (.inl (.inr (.iv, x)))).1
  | 5, x => hash5 x
  | 8, x => (f (.inl (.inr (.mu, x)))).1
  | 9, x => (f (.inl (.inr (.chall1, x)))).1
  | 10, x => (f (.inl (.inr (.chall2, x)))).1
  | _, x => (f (.inl (.inr (.chall3, x)))).1

/-- The oracles answered by the fixed answers `f`. -/
def ParamSet.answerImpl (f : (q : _) → p.cmaSpec.Range q) :
    QueryImpl (unifSpec + p.cmaSpec) (OracleComp (unifSpec + p.cmaSpec)) where
  toFun
    | .inl n => liftM ((unifSpec + p.cmaSpec).query (.inl n))
    | .inr q => pure (f q)

variable {p t}

/-- A query to one of the verifier's hash functions, against fixed answers. -/
@[simp] theorem simulateQ_answerImpl_cmaQuery (f : (q : _) → p.cmaSpec.Range q)
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) :
    simulateQ (p.answerImpl f) (p.cmaQuery q) = pure (f (.inl q)) := by
  simp [ParamSet.cmaQuery, ParamSet.answerImpl]

/-- A query to `H3`, against fixed answers. -/
@[simp] theorem simulateQ_answerImpl_randQuery (f : (q : _) → p.cmaSpec.Range q)
    (x : ByteArray) : simulateQ (p.answerImpl f) (p.randQuery x) = pure (f (.inr x)) := by
  simp [ParamSet.randQuery, ParamSet.answerImpl]

/-- Grinding against fixed answers is `grindWith` with `H2_3` read from them. -/
theorem simulateQ_answerImpl_grindBy (f : (q : _) → p.cmaSpec.Range q) (bavc : Bavc)
    (pre3 : ByteArray) : ∀ fuel ctr,
    simulateQ (p.answerImpl f) (p.grindBy p.cmaQuery bavc pre3 fuel ctr) =
      pure (p.grindWith (p.hashOfAnswers hash5 f 11) bavc pre3 fuel ctr)
  | 0, _ => by simp [ParamSet.grindBy, ParamSet.grindWith]
  | fuel + 1, ctr => by
    simp only [ParamSet.grindBy, ParamSet.grindWith, simulateQ_bind,
      simulateQ_answerImpl_cmaQuery, pure_bind]
    change simulateQ (p.answerImpl f) (match p.grindOpen bavc (p.hashOfAnswers hash5 f 11 (pre3 ++
        u32le ctr)) with
      | some decom => pure (some (decom, p.hashOfAnswers hash5 f 11 (pre3 ++ u32le ctr), ctr))
      | none => p.grindBy p.cmaQuery bavc pre3 fuel (ctr + 1)) = _
    split <;> simp_all [simulateQ_answerImpl_grindBy f bavc pre3 fuel (ctr + 1)]

/-- `H1` queries over a list, against fixed answers. -/
theorem simulateQ_answerImpl_mapM {α : Type} (f : (q : _) → p.cmaSpec.Range q)
    (g : α → ByteArray) : ∀ l : List α,
    simulateQ (p.answerImpl f) (l.mapM fun x => p.cmaQuery (.inl (.inr (g x)))) =
      pure (l.map fun x => (f (.inl (.inl (.inr (g x)))) : p.H1Value))
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_answerImpl_mapM f g l, simulateQ_pure,
      List.map_cons]
    erw [simulateQ_answerImpl_cmaQuery, pure_bind]
    rfl

/-- The batch vector commitment against fixed answers is `bavcCommitWith`. -/
theorem simulateQ_answerImpl_bavcCommitBy (f : (q : _) → p.cmaSpec.Range q)
    (rootKey iv : ByteArray) :
    simulateQ (p.answerImpl f) (p.bavcCommitBy p.cmaQuery rootKey iv) =
      pure (p.bavcCommitWith (p.hashOfAnswers hash5 f 0) (p.hashOfAnswers hash5 f 1) rootKey iv) :=
          by
  unfold ParamSet.bavcCommitBy ParamSet.bavcCommitWith
  cases p.em <;>
    simp only [simulateQ_bind, simulateQ_answerImpl_cmaQuery, simulateQ_answerImpl_mapM,
      simulateQ_pure, simulateQ_map, map_pure, pure_bind, Bool.false_eq_true, ↓reduceIte,
      List.map_map, Function.comp_def, ParamSet.hashOfAnswers] <;>
    erw [List.map_map] <;> rfl

/-- **Signing against fixed answers is `signWith`** with the hashes read from them (`H5` being
SHAKE), the empty string when grinding runs out of counters. -/
theorem simulateQ_answerImpl_signQ (f : (q : _) → p.cmaSpec.Range q) (sk msg rho : ByteArray) :
    simulateQ (p.answerImpl f) (p.signQ hash5 t sk msg rho) =
      pure ((p.signWith t (p.hashOfAnswers hash5 f) sk msg rho).getD ByteArray.empty) := by
  unfold ParamSet.signQ ParamSet.signBy ParamSet.signWith ParamSet.voleCommitWith
  simp only [simulateQ_bind, simulateQ_answerImpl_cmaQuery, simulateQ_answerImpl_randQuery,
    simulateQ_answerImpl_bavcCommitBy (hash5 := hash5),
    simulateQ_answerImpl_grindBy (hash5 := hash5), simulateQ_pure, pure_bind,
    ParamSet.hashOfAnswers]
  have h5 : p.hashOfAnswers hash5 f 5 = hash5 := rfl
  rw [h5]
  congr 1
  split <;> next h => simp only [h, Option.map_some, Option.map_none, Option.getD_some,
    Option.getD_none]

end FAEST
