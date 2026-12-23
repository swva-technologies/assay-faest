/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ViewShift
public import FAEST.H5Oracle
public import FAEST.GgmSigner
public import Assay.RandomOracle.FreshDerivations

/-!
# The tree-sampling signer in the domain game

The signer whose `H5` derivations are answered by `domainImpl` (fresh uniform answers, the derived
inputs recorded), put in a normal form for the per-signature simulation step.

* `ParamSet.run_gateQueries_domainMapImpl`: two provers with the same gate points and derivation
  inputs; the second's derived answers are the first's moved by `S`, so its gate hashes are
  `shiftGv` of the first's.
* `ParamSet.run_grindPhase_progQuery`, `ParamSet.treeSignerFinishGv_eq`: the challenge phase
  under the programming signer draws `chall_1` and `chall_2` uniformly and writes them.
* `ParamSet.worldSignerWith`, `ParamSet.run_worldSignerWith`: a world signer from its start, its
  derivation mask and its finish, in the domain game.
* `ParamSet.run_worldSignerWith_evalDistEq`: with a committing finish, the challenges are drawn
  first, in distribution.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec
namespace FAEST

variable (p : ParamSet)

/-- A hash of `H5` moved by `s`: its two bytes as a number, plus `s`. -/
def shiftOut (s : ℕ) (u : H5Out) : H5Out :=
  ⟨bytesOf (bitsOf u.1 ^^^ s) 2, by simp [bytesOf, Assay.size_toLE]⟩

/-- Gate `e`'s pair of hashes with the other point's hash moved by `s`: the first when the
challenge selects the gate, the second otherwise. -/
def ParamSet.shiftPair (t : Crt.Tables) (chall3 : ByteArray) (S : ℕ → ℕ) (e : ℕ) (x : ℕ × ℕ) :
    ℕ × ℕ :=
  if Crt.parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) then (x.1 ^^^ S e, x.2)
  else (x.1, x.2 ^^^ S e)

/-- The gate hashes with each gate's other hash moved by `S`. -/
def ParamSet.shiftGv (t : Crt.Tables) (chall3 : ByteArray) (S : ℕ → ℕ) (gv : Array (ℕ × ℕ)) :
    Array (ℕ × ℕ) :=
  (List.zipWith (p.shiftPair t chall3 S) (List.range p.nMult) gv.toList).toArray

/-- Gate `e`'s derivation input: the other point, masked by `sec`. -/
def ParamSet.otherInput (t : Crt.Tables) (sec : ℕ) {iv : ByteArray} (hiv : iv.size = ivBytes)
    (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (e : ℕ) : p.H5In :=
  ⟨p.maskTail sec (p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv)),
    p.size_maskTail sec (p.size_h5Point hiv e _)⟩

/-- **Two provers with the same gate points and derivation inputs**: the second's gate queries,
with the derived answers moved by `Φ`, are the first's with each other hash moved by `S`. -/
theorem ParamSet.run_gateQueries_domainMapImpl (t : Crt.Tables) (sec sec' : ℕ) {iv : ByteArray}
    (hiv : iv.size = ivBytes) (chall3 : ByteArray) (sv sv' : Array ℕ × Array ℕ) (S : ℕ → ℕ)
    (hS : ∀ e, S e < 2 ^ 16)
    (hkey : ∀ e < p.nMult, p.gateKey t chall3 sv' e = p.gateKey t chall3 sv e)
    (hin : ∀ e < p.nMult, p.otherInput t sec' hiv chall3 sv' e = p.otherInput t sec hiv chall3 sv e)
    (Φ : p.H5In → H5Out → H5Out)
    (hΦ : ∀ e < p.nMult, Φ (p.otherInput t sec hiv chall3 sv e) = shiftOut (S e))
    (st : DomainState p.h5Spec p.H5In) :
    (simulateQ (domainMapImpl p.h5Spec p.H5In Φ) (p.gateQueries t sec' iv chall3 sv')).run st =
      (fun z => (p.shiftGv t chall3 S z.1, z.2)) <$>
        (simulateQ (domainImpl p.h5Spec p.H5In H5Out) (p.gateQueries t sec iv chall3 sv)).run st := by
  unfold ParamSet.gateQueries
  simp only [hiv, ↓reduceDIte, simulateQ_map, simulateQ_list_mapM, StateT.run_map]
  simp only [Functor.map_map, ParamSet.shiftGv]
  have hR := congrArg (fun x => (fun z : List (ℕ × ℕ) × DomainState p.h5Spec p.H5In =>
    (z.1.toArray, z.2)) <$> x) (run_mapM_map (fun e => simulateQ (domainImpl p.h5Spec p.H5In H5Out)
      (do
        let hK ← liftM (OracleSpec.query (spec := p.h5World)
          (Sum.inl (Sum.inr ⟨p.h5Point iv e (p.gateKey t chall3 sv e), p.size_h5Point hiv e _⟩)))
        let hO ← liftM (OracleSpec.query (spec := p.h5World) (Sum.inr ⟨p.maskTail sec
          (p.h5Point iv e (p.gateKey t chall3 sv e ^^^ p.uLam sv)),
          p.size_maskTail sec (p.size_h5Point hiv e _)⟩))
        pure (if Crt.parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) = true then
          (bitsOf hO.1, bitsOf hK.1) else (bitsOf hK.1, bitsOf hO.1))))
      (p.shiftPair t chall3 S) (List.range p.nMult) st)
  simp only [Functor.map_map] at hR
  rw [← hR]
  congr 2
  refine mapM_congr_mem fun e he => ?_
  have he := List.mem_range.1 he
  have hO : (⟨p.maskTail sec' (p.h5Point iv e (p.gateKey t chall3 sv' e ^^^ p.uLam sv')),
      p.size_maskTail sec' (p.size_h5Point hiv e _)⟩ : p.H5In) =
      p.otherInput t sec hiv chall3 sv e := hin e he
  have hK : (⟨p.h5Point iv e (p.gateKey t chall3 sv' e), p.size_h5Point hiv e _⟩ : p.H5In) =
      ⟨p.h5Point iv e (p.gateKey t chall3 sv e), p.size_h5Point hiv e _⟩ :=
    Subtype.ext (by rw [hkey e he])
  rw [hO, hK]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, domainMapImpl, hΦ e he]
  rw [map_bind]
  refine bind_congr fun x => ?_
  have hsh : ∀ u : H5Out, bitsOf (shiftOut (S e) u).1 = bitsOf u.1 ^^^ S e := fun u => by
    have hu : bitsOf u.1 < 2 ^ (8 * 2) := by
      have := Assay.ofLE_lt u.1; rwa [u.2] at this
    simp only [shiftOut, bitsOf, bytesOf]
    exact Assay.ofLE_toLE (Nat.xor_lt_two_pow hu (hS e))
  apply StateT.ext
  intro st'
  simp only [domainImpl, StateT.run_bind, StateT.run_mk, StateT.run_pure,
    bind_map_left, map_bind, map_pure, hsh, ParamSet.shiftPair]
  split_ifs <;> rfl
end FAEST
namespace FAEST
variable (p : ParamSet)

/-- **The challenge phase under the programming signer**: `chall_1` and `chall_2` uniform, written
at their inputs. -/
theorem ParamSet.run_grindPhase_progQuery (P1 : ByteArray) (P2 : p.Challenge → ByteArray)
    (bavc : Bavc) (pre3 : p.Challenge → p.ChallengeRest → ByteArray)
    (fin : p.Challenge → p.ChallengeRest → Option (ByteArray × ByteArray × ℕ) → ByteArray)
    (g : Option (ByteArray × ℕ)) (cc : p.byteSpec.QueryCache) :
    (p.grindPhase p.progQuery P1 P2 bavc pre3 fin g).run cc = (do
      let c1 ← $ᵗ p.Challenge
      let c2 ← $ᵗ p.ChallengeRest
      pure ((fin c1 c2 (p.grindOutput bavc g), pre3 c1 c2),
        (cc.cacheQuery (.inr (.chall1, P1)) c1).cacheQuery (.inr (.chall2, P2 c1)) c2)) := by
  simp [ParamSet.grindPhase, ParamSet.progQuery, isChallQuery]
end FAEST
namespace FAEST
variable (p : ParamSet) (t : Crt.Tables)

/-- The pieces of the challenge phase with the prover's `a_0`: the input of `H2_1`, the input of
`H2_2` at `chall_1`, the input of `H2_3` and the signature at `chall_1`, `chall_2`. -/
def ParamSet.gvPhase (sk mu ivPre hi : ByteArray) (bavc : Bavc) (sv : Array ℕ × Array ℕ)
    (gv : Array (ℕ × ℕ)) (g : Option (ByteArray × ℕ)) :
    ByteArray × (p.Challenge → ByteArray) × (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray) :=
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let witness := p.extendWitness owfKey owfIn
  let vc := p.voleCommitG t hi bavc sv gv
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (uBits ++ vc.uBar))
  let vTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let a := fun c2 : p.ChallengeRest =>
    p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut c2.1
  let a1toi := fun c2 : p.ChallengeRest => p.elemsBytes ((a c2).extract 1 7)
  (mu ++ bavc.h ++ vc.c ++ vc.cMult ++ ivPre,
    fun c1 => c1.1 ++ uTilde c1 ++ vTilde c1 ++ d,
    fun _ c2 => c2.1 ++ bytesOf (a c2)[0]! lb ++ a1toi c2,
    fun c1 c2 => match p.grindOutput bavc g with
      | some (decom, chall3, ctr) =>
        vc.c ++ vc.cMult ++ uTilde c1 ++ d ++ a1toi c2 ++ decom ++ chall3 ++ ivPre ++ u32le ctr
      | none => ByteArray.empty)

/-- The challenge phase with the prover's `a_0` queries `H2_1` and `H2_2` at its pieces. -/
theorem ParamSet.respondGvBy_eq {m : Type → Type} [Monad m]
    (byteQ : (q : _) → m (p.byteSpec.Range q)) (sk mu ivPre hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) (g : Option (ByteArray × ℕ)) :
    p.respondGvBy t byteQ sk mu ivPre hi bavc sv gv g = (do
      let c1 ← byteQ (.inr (.chall1, (p.gvPhase t sk mu ivPre hi bavc sv gv g).1))
      let c2 ← byteQ (.inr (.chall2, (p.gvPhase t sk mu ivPre hi bavc sv gv g).2.1 c1))
      pure ((p.gvPhase t sk mu ivPre hi bavc sv gv g).2.2.2 c1 c2,
        (p.gvPhase t sk mu ivPre hi bavc sv gv g).2.2.1 c1 c2)) :=
  rfl

/-- The signature and the cache from the challenge-phase pieces `X`, at `chall_1`, `chall_2`,
after the cache `cc` of the batch vector commitment. -/
def ParamSet.signOut (s : p.TreeSignerState)
    (X : ByteArray × (p.Challenge → ByteArray) × (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray))
    (cc : p.byteSpec.QueryCache) (c1 : p.Challenge) (c2 : p.ChallengeRest) :
    ByteArray × p.cmaSpec.QueryCache :=
  (X.2.2.2 c1 c2, p.withByte s.2.2.2.2.2.1 (p.writeGrind (X.2.2.1 c1 c2) 0 s.1.2
    ((cc.cacheQuery (.inr (.chall1, X.1)) c1).cacheQuery (.inr (.chall2, X.2.1 c1)) c2)))

/-- **The finish of the tree-sampling signer**: the batch vector commitment, then `chall_1` and
`chall_2` uniform, then the signature and the cache from the pieces. -/
theorem ParamSet.treeSignerFinishGv_eq (sk : ByteArray) (s : p.TreeSignerState)
    (V : TreeView p.TreeKey ByteArray) (gv : Array (ℕ × ℕ)) :
    p.treeSignerFinishGv t sk s V gv = (do
      let b ← (p.bavcViewBy p.progQuery s.2.2.2.1 (p.grindHidden s.1.1) s.2.2.2.2.1 V).run
        s.2.2.2.2.2.2
      let c1 ← $ᵗ p.Challenge
      let c2 ← $ᵗ p.ChallengeRest
      pure (p.signOut s (p.gvPhase t sk s.2.1 s.2.2.1 (p.viewHi V) b.1
        (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V)) gv s.1.1) b.2 c1 c2)) := by
  unfold ParamSet.treeSignerFinishGv
  simp only [p.respondGvBy_eq]
  simp [StateT.run_bind, ParamSet.progQuery, isChallQuery, ParamSet.signOut]
end FAEST
namespace FAEST
variable (p : ParamSet) (t : Crt.Tables)

/-- **A tree-sampling signer with `H5` as queries**, from its start, its derivation mask `sec`
and its finish from the gate hashes. -/
noncomputable def ParamSet.worldSignerWith (D : ℕ)
    (start : ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState)) (sec : ℕ)
    (finish : p.TreeSignerState → TreeView p.TreeKey ByteArray → Array (ℕ × ℕ) →
      ProbComp (ByteArray × p.cmaSpec.QueryCache)) :
    OracleComp p.h5World (ByteArray × p.cmaSpec.QueryCache) := do
  let a ← liftM start
  let V ← liftM (p.treeViewHybrid D a.1)
  let gv ← p.gateQueries t sec a.2.2.2.2.1 ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
    (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V))
  liftM (finish a.2 V gv)

/-- The tree-sampling signer is the world signer with the key's start, mask and finish. -/
theorem ParamSet.treeWorldSigner_eq (D : ℕ) (sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    p.treeWorldSigner t D sk msg c =
      p.worldSignerWith t D (p.treeSignerStart sk msg c) (p.skKey sk) (p.treeSignerFinishGv t sk) :=
  rfl

/-- **A world signer in the domain game**: its start, the view, the gate queries, its finish. -/
theorem ParamSet.run_worldSignerWith (D : ℕ)
    (start : ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState)) (sec : ℕ)
    (finish : p.TreeSignerState → TreeView p.TreeKey ByteArray → Array (ℕ × ℕ) →
      ProbComp (ByteArray × p.cmaSpec.QueryCache)) (st : DomainState p.h5Spec p.H5In) :
    (simulateQ (domainImpl p.h5Spec p.H5In H5Out) (p.worldSignerWith t D start sec finish)).run st =
      (do
        let a ← start
        let V ← p.treeViewHybrid D a.1
        let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out) (p.gateQueries t sec a.2.2.2.2.1
          ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
          (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V)))).run st
        let r ← finish a.2 V z.1
        pure (r, z.2)) := by
  simp only [ParamSet.worldSignerWith, simulateQ_bind, StateT.run_bind,
    run_simulateQ_domainImpl_liftM, bind_map_left]
  refine bind_congr fun a => bind_congr fun V => bind_congr fun z => ?_
  simp
end FAEST
namespace FAEST

end FAEST
namespace FAEST
variable (p : ParamSet) (t : Crt.Tables)

/-- The batch vector commitment of a tree-sampling signer's state and view, with its cache. -/
noncomputable def ParamSet.bavcRun (s : p.TreeSignerState) (V : TreeView p.TreeKey ByteArray) :
    ProbComp (Bavc × p.byteSpec.QueryCache) :=
  (p.bavcViewBy p.progQuery s.2.2.2.1 (p.grindHidden s.1.1) s.2.2.2.2.1 V).run s.2.2.2.2.2.2

/-- **A world signer in the domain game, challenges first**: for a finish that commits, draws
`chall_1`, `chall_2` and signs from pieces `X`, the challenges can be drawn right after the
view. -/
theorem ParamSet.run_worldSignerWith_evalDistEq (D : ℕ)
    (start : ProbComp ((ByteArray × Array ℕ × ByteArray) × p.TreeSignerState)) (sec : ℕ)
    (finish : p.TreeSignerState → TreeView p.TreeKey ByteArray → Array (ℕ × ℕ) →
      ProbComp (ByteArray × p.cmaSpec.QueryCache))
    (X : p.TreeSignerState → TreeView p.TreeKey ByteArray → Array (ℕ × ℕ) → Bavc →
      ByteArray × (p.Challenge → ByteArray) × (p.Challenge → p.ChallengeRest → ByteArray) ×
        (p.Challenge → p.ChallengeRest → ByteArray))
    (hfin : ∀ s V gv, finish s V gv = (do
      let b ← p.bavcRun s V
      let c1 ← $ᵗ p.Challenge
      let c2 ← $ᵗ p.ChallengeRest
      pure (p.signOut s (X s V gv b.1) b.2 c1 c2)))
    (st : DomainState p.h5Spec p.H5In) :
    (simulateQ (domainImpl p.h5Spec p.H5In H5Out) (p.worldSignerWith t D start sec finish)).run st =ᵈ
      (do
        let a ← start
        let V ← p.treeViewHybrid D a.1
        let c1 ← $ᵗ p.Challenge
        let c2 ← $ᵗ p.ChallengeRest
        let z ← (simulateQ (domainImpl p.h5Spec p.H5In H5Out) (p.gateQueries t sec a.2.2.2.2.1
          ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
          (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V)))).run st
        let b ← p.bavcRun a.2 V
        pure (p.signOut a.2 (X a.2 V z.1 b.1) b.2 c1 c2, z.2)) := by
  rw [p.run_worldSignerWith]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun a _ =>
    OracleComp.EvalDistEq.bind_congr_of_support _ fun V _ => ?_
  simp only [hfin, bind_assoc, pure_bind]
  exact draws_first_evalDistEq (C1 := p.Challenge) (C2 := p.ChallengeRest)
    ((simulateQ (domainImpl p.h5Spec p.H5In H5Out) (p.gateQueries t sec a.2.2.2.2.1
          ((a.2.1.1.map Prod.fst).getD ByteArray.empty)
          (p.smallVolesOf (p.viewExps a.2.2.2.2.1 (p.grindHidden a.2.1.1) V)))).run st)
    (p.bavcRun a.2 V) (fun z b c1 c2 => (p.signOut a.2 (X a.2 V z.1 b.1) b.2 c1 c2, z.2))
end FAEST
