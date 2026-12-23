/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module


public import FAEST.ByteProgramGame
public import Assay.RandomOracle.Overlay

/-!
# The signing simulator

FAEST's signing simulator, from the public key alone, as an oracle computation that asks the
verifier's hash functions and programs `chall_3`. It commits to a GGM tree from a fresh root key
as the signer does, draws the grinding challenges `chall_3` until one passes and opens the
commitment, and draws the corrections `c`, `c_mult`, `ũ`, the masked witness `d` and
`ã_1, …, ã_6` uniformly. It then asks what the verifier asks: `H0(iv)` and `H1` on the opening,
which give the VOLE the verifier reconstructs, then `chall_1` at
`μ ‖ h ‖ c ‖ c_mult ‖ iv_pre` and `chall_2` at `chall_1 ‖ ũ ‖ ṽ ‖ d` with the verifier's `ṽ`.
Last, it programs each drawn `chall_3` at `chall_2 ‖ ã_0 ‖ ã_1 … ã_6 ‖ ctr` with the verifier's
`ã_0`, so the signature passes verification.

## Main definitions

* `FAEST.ParamSet.simGrind` — the grinding challenges, drawn until one passes.
* `FAEST.ParamSet.simCore` — the simulator's queries, before programming.
* `FAEST.ParamSet.signOfCore` — the simulator of a core: its queries, then the programming.
* `FAEST.ParamSet.simSign` — the simulator.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Assay.RandomOracle

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- **The simulator's grinding**: from counter `ctr`, for at most `fuel` counters, draw `chall_3`
until it passes the grinding check and opens the commitment. Returns the opening, the passing
challenge and its counter, if any, and the challenges drawn, in order. -/
noncomputable def ParamSet.simGrind (bavc : Bavc) :
    ℕ → ℕ → ProbComp (Option (ByteArray × ByteArray × ℕ) × List p.RawChallenge)
  | 0, _ => pure (none, [])
  | fuel + 1, ctr => do
    let chall3 ← $ᵗ p.byteSpec.Range (.inr (.chall3, ByteArray.empty))
    match p.grindOpen bavc chall3.1 with
    | some decom => pure (some (decom, chall3.1, ctr), [chall3])
    | none => do
      let (out, rest) ← ParamSet.simGrind bavc fuel (ctr + 1)
      pure (out, chall3 :: rest)

/-- The simulator's oracles: uniform draws, the verifier's hash functions, `H3`, and programming
the verifier's hash functions. -/
abbrev ParamSet.simSpec (p : ParamSet) := SimSpec p.byteSpec p.randSpec

/-- The verifier's oracles among the simulator's. -/
def ParamSet.simEmbed : QueryImpl (unifSpec + p.byteSpec) (OracleComp p.simSpec) where
  toFun
    | .inl n => liftM (p.simSpec.query (.inl (.inl n)))
    | .inr q => liftM (p.simSpec.query (.inl (.inr (.inl q))))

/-- **The simulator's queries, before programming**: the signature, and the prefix and the
drawn challenges to program, if grinding and the reconstruction succeed. -/
noncomputable def ParamSet.simCore (pk msg : ByteArray) :
    OracleComp (unifSpec + p.byteSpec) (ByteArray × Option (ByteArray × List p.RawChallenge)) := do
  let lb := p.lambda / 8
  let mu ← p.byteQuery (.inr (.mu, p.pkIn pk ++ p.pkOut pk ++ msg))
  let h3v ← (liftM ($ᵗ p.RandValue : ProbComp _) : OracleComp (unifSpec + p.byteSpec) _)
  let rootKey := h3v.1.extract 0 lb
  let ivPre := h3v.1.extract lb (lb + ivBytes)
  let iv ← p.byteQuery (.inr (.iv, ivPre ++ mu.1))
  let bavc ← p.bavcCommitBy p.byteQuery rootKey iv.1
  let grind ← (liftM (p.simGrind bavc grindFuel 0) : OracleComp (unifSpec + p.byteSpec) _)
  match grind.1 with
  | none => return (ByteArray.empty, none)
  | some (decom, chall3, ctr) => do
    let draw (n : ℕ) : OracleComp (unifSpec + p.byteSpec) ByteArray := liftM (uniformBytes n)
    let c ← draw p.offCMult
    let cMult ← draw (p.offUTilde - p.offCMult)
    let uTilde ← draw (p.offD - p.offUTilde)
    let d ← draw (p.offA1toi - p.offD)
    let a1toi ← draw (p.offDecom - p.offA1toi)
    let hidden := p.decodeChallenge chall3
    let uhash ← p.byteQuery (.inl (.inl iv.1))
    match p.bavcKeys decom hidden iv.1 with
    | none => return (ByteArray.empty, none)
    | some keys => do
      let ys ← (List.range p.tau).mapM fun i =>
        p.byteQuery (.inl (.inr (p.treeComs decom hidden keys iv.1 uhash.1 i)))
      let h ← p.byteQuery (.inl (.inr ((ys.map Subtype.val).foldl (· ++ ·) ByteArray.empty)))
      let vr := p.voleFromBavc hash5 t iv.1 chall3 c cMult h.1 (p.treeSeeds hidden keys iv.1
          uhash.1)
      let ch1 ← p.byteQuery (.inr (.chall1, mu.1 ++ vr.h ++ c ++ cMult ++ ivPre))
      let ch2 ← p.byteQuery (.inr (.chall2, ch1.1 ++ uTilde ++
        p.verifierDHash ch1.1 vr uTilde ++ d))
      let sf : SigFields := ⟨c, cMult, uTilde, d, a1toi, decom, chall3, ivPre, u32le ctr⟩
      let pre3 := ch2.1 ++ bytesOf (p.verifierA0 pk ch2.1 vr sf) lb ++ a1toi
      return (c ++ cMult ++ uTilde ++ d ++ a1toi ++ decom ++ chall3 ++ ivPre ++ u32le ctr,
        some (pre3, grind.2))

/-- Program the drawn grinding challenges at `pre3 ‖ ctr`, counters from `ctr`. -/
def ParamSet.programGrind (pre3 : ByteArray) :
    ℕ → List p.RawChallenge → OracleComp p.simSpec Unit
  | _, [] => pure ()
  | ctr, u :: us => do
    liftM (p.simSpec.query (.inr ⟨.inr (.chall3, pre3 ++ u32le ctr), u⟩))
    ParamSet.programGrind pre3 (ctr + 1) us

/-- **The signing simulator of a core**: the core's queries, then the programming of the
challenges it drew at the prefix it returns. -/
noncomputable def ParamSet.signOfCore
    (core : OracleComp (unifSpec + p.byteSpec)
      (ByteArray × Option (ByteArray × List p.RawChallenge))) :
    OracleComp p.simSpec ByteArray := do
  let r ← simulateQ p.simEmbed core
  match r.2 with
  | none => pure r.1
  | some (pre3, drawn) => do
    p.programGrind pre3 0 drawn
    pure r.1

/-- **The signing simulator**, from the public key alone: its queries, then the programming of
the drawn challenges. -/
noncomputable def ParamSet.simSign (pk msg : ByteArray) : OracleComp p.simSpec ByteArray :=
  p.signOfCore (p.simCore hash5 t pk msg)

end FAEST
