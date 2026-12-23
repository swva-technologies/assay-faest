/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.KeyRecovery
public import Assay.RandomOracle.FreshTable

/-!
# The key-free game against an `H5` table

In the key-free game the signer's derived `H5` answers are fresh, so the probability that the
judge accepts is that of a chosen-message game over a uniform `H5` table, in which the key-free
signer reads the gate key's hash from the table and draws the other gate hash itself
(Assay's `Assay.RandomOracle.prEvent_domainImpl_judge_eq_table`).

* `ParamSet.freshGates`: the gate hashes from a hash function and fresh draws.
* `ParamSet.keyFreeSigner`: the key-free signer against a hash function for `H5`.
* `ParamSet.prEvent_keyFreeGame_judge_eq_table`: **the judge of the key-free game** accepts as
  often as the forger wins the table game signed by `keyFreeSigner`.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec SecretEncoding
open scoped ENNReal

namespace FAEST
open Crt VCVio.Algorithms.Rijndael Assay.BinaryField
variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- **The key-free signer's gate hashes**, from a hash function for `H5`: for each gate, the
hash of the gate key's point, and a fresh uniform value for the other point. -/
noncomputable def ParamSet.freshGates (iv chall3 : ByteArray) (sv : Array ℕ × Array ℕ) :
    ProbComp (Array (ℕ × ℕ)) :=
  if iv.size = ivBytes then
    List.toArray <$> (List.range p.nMult).mapM fun e => do
      let hO ← $ᵗ H5Out
      let hK := p.gateHashWith hash5 iv e (p.gateKey t chall3 sv e)
      pure (if parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) then
        (bitsOf hO.1, hK) else (hK, bitsOf hO.1))
  else pure (p.gateValues (fun _ => ByteArray.empty) t iv sv)

/-- Against a table, with fresh derivations, the gate queries are `freshGates` of the table. -/
theorem ParamSet.simulateQ_gateQueries_fresh (g : p.H5In → H5Out) (sec : ℕ)
    (iv chall3 : ByteArray) (sv : Array ℕ × Array ℕ) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
        (simulateQ (freshDeriveImpl p.h5Spec p.H5In H5Out) (p.gateQueries t sec iv chall3 sv)) =
      p.freshGates (p.hash5Of g) t iv chall3 sv := by
  unfold ParamSet.gateQueries ParamSet.freshGates
  split_ifs with hiv
  · simp only [simulateQ_map, simulateQ_list_mapM]
    refine congrArg (List.toArray <$> ·) (mapM_congr_mem fun e _ => ?_)
    have hq : ∀ x : p.H5In, (unifFwdAnswerImpl (QueryImpl.ofFn g)) (Sum.inr x) =
        (pure (g x) : ProbComp H5Out) := fun x => rfl
    have hf1 : ∀ x : p.H5In, (freshDeriveImpl p.h5Spec p.H5In H5Out) (Sum.inl (Sum.inr x)) =
        ((unifSpec + p.h5Spec).query (.inr x) : OracleComp (unifSpec + p.h5Spec) _) := fun x => rfl
    have hf2 : ∀ x : p.H5In, (freshDeriveImpl p.h5Spec p.H5In H5Out) (Sum.inr x) =
        (liftM ($ᵗ H5Out : ProbComp H5Out) : OracleComp (unifSpec + p.h5Spec) _) := fun x => rfl
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, hf1, hf2,
      simulateQ_unifFwdAnswerImpl_liftM]
    rw [hq, pure_bind, p.gateHashWith_hash5Of g hiv]
    rfl
  · simp

/-- **The key-free signer against an `H5` hash function**: the key-free signer's start, view and
finish, with the gate hashes `freshGates`. -/
noncomputable def ParamSet.keyFreeSigner (D : ℕ) (key0 pk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) : ProbComp (ByteArray × p.cmaSpec.QueryCache) := do
  let owfIn := pk.extract 0 p.owfInputBytes
  let owfOut := pk.extract p.owfInputBytes pk.size
  let a ← p.pkStart owfIn owfOut msg c
  let V ← p.treeViewHybrid D a.1
  let gv ← p.freshGates hash5 t a.2.2.2.2.1 ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
    (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V))
  p.dummyFinish t (p.extendWitness key0 owfIn) owfIn owfOut a.2 V gv

/-- Against a table, with fresh derivations, the key-free world signer is `keyFreeSigner` of the
table. -/
theorem ParamSet.simulateQ_keyFreeWorldSigner (g : p.H5In → H5Out) (D : ℕ)
    (key0 pk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
        (simulateQ (freshDeriveImpl p.h5Spec p.H5In H5Out)
          (p.keyFreeWorldSigner t D key0 pk msg c)) =
      p.keyFreeSigner (p.hash5Of g) t D key0 pk msg c := by
  unfold ParamSet.keyFreeWorldSigner ParamSet.worldSignerWith ParamSet.keyFreeSigner
  simp only [simulateQ_bind, simulateQ_freshDeriveImpl_liftM, simulateQ_unifFwdAnswerImpl_liftM,
    p.simulateQ_gateQueries_fresh]

/-- **The judge of the key-free game is a table game**: the forger wins the key-free game as
often as it wins the chosen-message game over a uniform `H5` table `g`, signed by the key-free
signer against `g`. -/
theorem ParamSet.prEvent_keyFreeGame_judge_eq_table (D : ℕ) (key0 : ByteArray)
    (gen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray →
      OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
        (ByteArray × ByteArray)) :
    Pr{let keys ← gen
       let z ← p.keyFreeGame t D key0 main keys.1}[z.1 = true] =
      Pr{let b ← (do
          let g ← $ᵗ (p.H5In → H5Out)
          signerGame gen (fun pk _ m c => p.keyFreeSigner (p.hash5Of g) t D key0 pk m c)
            (fun pk => simulateQ (tableAnswerCma p.cmaSpec ByteArray ByteArray g) (main pk))
            (forgeryJudge (p.verifyCma (p.hash5Of g) t)))}[b = true] := by
  -- Assay's table form of the fresh-derivation game, then the signer and the judge against the
  -- table.
  have h := prEvent_domainImpl_judge_eq_table (hs := p.cmaSpec) (M := ByteArray) (S := ByteArray)
    gen (fun pk (_ : ByteArray) m c => p.keyFreeWorldSigner t D key0 pk m c) main (p.h5Judge t)
  simp only [p.simulateQ_h5Judge, p.simulateQ_keyFreeWorldSigner] at h
  exact h

end FAEST
