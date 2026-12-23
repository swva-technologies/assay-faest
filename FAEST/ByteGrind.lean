/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteProgramGame

/-!
# Programmed grinding as draws made first

Whether a grinding challenge `chall_3` is accepted depends on `chall_3` alone: the grinding check,
and the number of nodes its hidden paths leave to open (`ParamSet.grindAccepts`). So under the
programming signer, grinding is a run of fresh draws until one is accepted (`ParamSet.grindDraw`),
which never looks at the commitment, followed by writing the draws into the cache.

## Main statements

* `FAEST.ParamSet.isSome_bavcOpen` — the opening exists exactly when the hidden paths fit.
* `FAEST.ParamSet.run_simulateQ_progSignImpl_grindBy` — programmed grinding is `grindDraw`, the
  opening of the accepted challenge, and the draws written into the cache.
* `FAEST.ParamSet.run_simulateQ_progSignImpl_signBy` — programmed signing is, in distribution,
  `grindDraw` first, then signing with that outcome (`signGrindBy`), then the writes.
* `FAEST.ParamSet.signerOn_progSignImpl_evalDistEq` — the same for the signer on the shared
  cache (`grindFirstSigner`).
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- The hidden paths leave a number of nodes to open within the opening's bounds. -/
def ParamSet.openFits (hidden : Array Nat) : Bool :=
  !((p.hiddenPaths hidden).2 + 1 < 2 * p.tau ||
    (p.hiddenPaths hidden).2 + 1 > p.tOpen + 2 * p.tau)

/-- **The opening exists exactly when the hidden paths fit**, whatever the commitment. -/
theorem ParamSet.isSome_bavcOpen (vc : Bavc) (hidden : Array Nat) :
    (p.bavcOpen vc hidden).isSome = p.openFits hidden := by
  -- Strategy: the only `none` is the early return on the node count; past it the result is
  -- `some` of the loop's output.
  unfold ParamSet.bavcOpen ParamSet.openFits
  simp only [Id.run]
  split
  · rename_i h
    change false = _
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Bool.not_or, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      Eq.comm (a := false)]
    omega
  · rename_i h
    change true = _
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    simp only [Bool.not_or, Eq.comm (a := true), Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega

/-- **A grinding challenge accepted on its own**: it passes the grinding check and its hidden
paths fit the opening. -/
def ParamSet.grindAccepts (chall3 : ByteArray) : Bool :=
  p.grindOk chall3 && p.openFits (p.decodeChallenge chall3)

/-- The opening for a grinding challenge exists exactly when the challenge is accepted. -/
theorem ParamSet.isSome_grindOpen (bavc : Bavc) (chall3 : ByteArray) :
    (p.grindOpen bavc chall3).isSome = p.grindAccepts chall3 := by
  unfold ParamSet.grindOpen ParamSet.grindAccepts
  cases p.grindOk chall3 <;> simp [p.isSome_bavcOpen]

/-- **Grinding by fresh draws**: from counter `ctr`, for at most `fuel` counters, draw a challenge
until one is accepted. Returns the accepted challenge and its counter, if any, and the draws in
order. It never looks at the commitment. -/
noncomputable def ParamSet.grindDraw :
    ℕ → ℕ → ProbComp (Option (ByteArray × ℕ) × List p.RawChallenge)
  | 0, _ => pure (none, [])
  | fuel + 1, ctr => do
    let u ← $ᵗ p.byteSpec.Range (.inr (.chall3, ByteArray.empty))
    if p.grindAccepts u.1 then pure (some (u.1, ctr), [u])
    else do
      let r ← ParamSet.grindDraw fuel (ctr + 1)
      pure (r.1, u :: r.2)

/-- The draws written into the cache at `pre3 ‖ ctr`, counters from `ctr`. -/
def ParamSet.writeGrind (pre3 : ByteArray) :
    ℕ → List p.RawChallenge → p.byteSpec.QueryCache → p.byteSpec.QueryCache
  | _, [], c => c
  | ctr, u :: us, c =>
    ParamSet.writeGrind pre3 (ctr + 1) us (c.cacheQuery (.inr (.chall3, pre3 ++ u32le ctr)) u)

/-- The grinding output from the accepted challenge: its opening, the challenge and its
counter. -/
def ParamSet.grindOutput (bavc : Bavc) (r : Option (ByteArray × ℕ)) :
    Option (ByteArray × ByteArray × ℕ) :=
  r.bind fun a => (p.grindOpen bavc a.1).map fun d => (d, a.1, a.2)

/-- **Programmed grinding is grinding by fresh draws**: the opening of the accepted challenge,
and the draws written into the cache. -/
theorem ParamSet.run_simulateQ_progSignImpl_grindBy (bavc : Bavc) (pre3 : ByteArray) :
    ∀ fuel ctr (c : p.byteSpec.QueryCache),
      (simulateQ p.progSignImpl (p.grindBy p.cmaQuery bavc pre3 fuel ctr)).run c =
        (fun r => (p.grindOutput bavc r.1, p.writeGrind pre3 ctr r.2 c)) <$>
          p.grindDraw fuel ctr
  | 0, ctr, c => by simp [ParamSet.grindBy, ParamSet.grindDraw, ParamSet.grindOutput,
      ParamSet.writeGrind]
  | fuel + 1, ctr, c => by
    -- Strategy: one draw; split on acceptance, which `grindOpen` sees through `isSome`.
    simp only [ParamSet.grindBy, ParamSet.grindDraw, simulateQ_bind,
      p.simulateQ_progSignImpl_cmaQuery, StateT.run_bind, ParamSet.progQuery, isChallQuery,
      ite_true, StateT.run_mk, bind_map_left, map_bind]
    refine bind_congr fun u => ?_
    have hs := p.isSome_grindOpen bavc u.1
    cases ho : p.grindOpen bavc u.1 with
    | some d =>
      rw [ho] at hs
      simp [← hs, ParamSet.grindOutput, ho, ParamSet.writeGrind]
    | none =>
      rw [ho] at hs
      simp [← hs, ParamSet.run_simulateQ_progSignImpl_grindBy bavc pre3 fuel (ctr + 1),
        ParamSet.writeGrind]

section phase

variable {m : Type → Type} [Monad m] (byteQ : (q : _) → m (p.byteSpec.Range q))

/-- **The challenge phase with the grinding outcome given**: `H2_1` at `P1`, `H2_2` at
`P2 chall_1`, then the signature from the given accepted challenge, and the grinding prefix. -/
def ParamSet.grindPhase (P1 : ByteArray) (P2 : p.Challenge → ByteArray) (bavc : Bavc)
    (pre3 : p.Challenge → p.ChallengeRest → ByteArray)
    (fin : p.Challenge → p.ChallengeRest → Option (ByteArray × ByteArray × ℕ) → ByteArray)
    (g : Option (ByteArray × ℕ)) : m (ByteArray × ByteArray) := do
  let c1 ← byteQ (.inr (.chall1, P1))
  let c2 ← byteQ (.inr (.chall2, P2 c1))
  return (fin c1 c2 (p.grindOutput bavc g), pre3 c1 c2)

end phase

/-- **Programmed grinding drawn first**: under the programming signer, the challenge phase is
`grindDraw`, then the two challenge hashes and the signature from the accepted challenge, then the
draws written into the cache. -/
theorem ParamSet.run_simulateQ_progSignImpl_challengePhase (P1 : ByteArray)
    (P2 : p.Challenge → ByteArray) (bavc : Bavc) (pre3 : p.Challenge → p.ChallengeRest → ByteArray)
    (fin : p.Challenge → p.ChallengeRest → Option (ByteArray × ByteArray × ℕ) → ByteArray)
    (c : p.byteSpec.QueryCache) :
    (simulateQ p.progSignImpl (p.challengePhase p.cmaQuery P1 P2 bavc pre3 fin)).run c =ᵈ
      (do
        let g ← p.grindDraw grindFuel 0
        let r ← (simulateQ p.progSignImpl
          (p.grindPhase p.cmaQuery P1 P2 bavc pre3 fin g.1)).run c
        pure (r.1.1, p.writeGrind r.1.2 0 g.2 r.2)) := by
  -- Strategy: the grinding is last and, by `run_simulateQ_progSignImpl_grindBy`, independent of
  -- what precedes it; swap its draws to the front.
  have hA : ∀ g : Option (ByteArray × ℕ) × List p.RawChallenge,
      (simulateQ p.progSignImpl (p.grindPhase p.cmaQuery P1 P2 bavc pre3 fin g.1)).run c =
        (fun x : (p.Challenge × p.ChallengeRest) × p.byteSpec.QueryCache =>
            ((fin x.1.1 x.1.2 (p.grindOutput bavc g.1), pre3 x.1.1 x.1.2), x.2)) <$>
          (simulateQ p.progSignImpl (do
            let c1 ← p.cmaQuery (.inr (.chall1, P1))
            let c2 ← p.cmaQuery (.inr (.chall2, P2 c1))
            pure (c1, c2))).run c := by
    intro g
    simp [ParamSet.grindPhase, simulateQ_bind, StateT.run_bind, map_bind]
  have hL : (simulateQ p.progSignImpl (p.challengePhase p.cmaQuery P1 P2 bavc pre3 fin)).run c =
      (simulateQ p.progSignImpl (do
            let c1 ← p.cmaQuery (.inr (.chall1, P1))
            let c2 ← p.cmaQuery (.inr (.chall2, P2 c1))
            pure (c1, c2))).run c >>= fun x =>
        p.grindDraw grindFuel 0 >>= fun g =>
          pure (fin x.1.1 x.1.2 (p.grindOutput bavc g.1),
            p.writeGrind (pre3 x.1.1 x.1.2) 0 g.2 x.2) := by
    simp [ParamSet.challengePhase, simulateQ_bind, StateT.run_bind,
      p.run_simulateQ_progSignImpl_grindBy, map_eq_bind_pure_comp]
  simp only [hL, hA, bind_map_left]
  exact EvalDistEq.bind_bind_swap _ _ _

section respond

variable {m : Type → Type} [Monad m] (byteQ : (q : _) → m (p.byteSpec.Range q))

/-- **The challenge phase of signing with the grinding outcome given**: `respondBy` with its
grinding replaced by the accepted challenge `g`; also returns the grinding prefix. -/
def ParamSet.respondGrindBy (sk : ByteArray) (cm : ByteArray × ByteArray × ByteArray × Bavc)
    (g : Option (ByteArray × ℕ)) : m (ByteArray × ByteArray) :=
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let witness := p.extendWitness owfKey owfIn
  let vc := p.voleCommitOf hash5 t (cm.2.1.extract 0 lb) cm.2.2.1 cm.2.2.2
  let ivPre := cm.2.1.extract lb (lb + ivBytes)
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (uBits ++ vc.uBar))
  let vTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let a := fun c2 : p.ChallengeRest =>
    p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut c2.1
  let a1toi := fun c2 : p.ChallengeRest => p.elemsBytes ((a c2).extract 1 7)
  p.grindPhase byteQ
    (cm.1 ++ vc.bavc.h ++ vc.c ++ vc.cMult ++ ivPre)
    (fun c1 => c1.1 ++ uTilde c1 ++ vTilde c1 ++ d) vc.bavc
    (fun _ c2 => c2.1 ++ bytesOf (a c2)[0]! lb ++ a1toi c2)
    (fun c1 c2 out => match out with
      | some (decom, chall3, ctr) =>
        vc.c ++ vc.cMult ++ uTilde c1 ++ d ++ a1toi c2 ++ decom ++ chall3 ++ ivPre ++ u32le ctr
      | none => ByteArray.empty) g

/-- **Signing with the grinding outcome given**: the commitment phase, then
`respondGrindBy`. -/
def ParamSet.signGrindBy (h3 : ByteArray → m p.RandValue) (sk msg : ByteArray)
    (g : Option (ByteArray × ℕ)) : m (ByteArray × ByteArray) :=
  p.commitBy byteQ h3 sk msg >>= fun cm => p.respondGrindBy hash5 t byteQ sk cm g

end respond

/-- **Programmed signing with the grinding drawn first**: under the programming signer, signing
is `grindDraw`, then signing with that grinding outcome, then the draws written into the cache at
the grinding prefix. -/
theorem ParamSet.run_simulateQ_progSignImpl_signBy (sk msg : ByteArray)
    (c : p.byteSpec.QueryCache) :
    (simulateQ p.progSignImpl (p.signBy hash5 t p.cmaQuery p.randQuery sk msg)).run c =ᵈ
      (do
        let g ← p.grindDraw grindFuel 0
        let r ← (simulateQ p.progSignImpl
          (p.signGrindBy hash5 t p.cmaQuery p.randQuery sk msg g.1)).run c
        pure (r.1.1, p.writeGrind r.1.2 0 g.2 r.2)) := by
  -- Strategy: split off the commitment phase; on each of its outcomes the challenge phase is
  -- `run_simulateQ_progSignImpl_challengePhase`; then swap the draws past the commitment.
  rw [p.signBy_eq_commitBy_bind, simulateQ_bind, StateT.run_bind]
  simp only [ParamSet.signGrindBy, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine (EvalDistEq.bind_congr_of_support _ fun x _ => ?_).trans
    (EvalDistEq.bind_bind_swap _ _ _)
  exact p.run_simulateQ_progSignImpl_challengePhase _ _ _ _ _ x.2

/-- **The programming signer with its grinding drawn first**, on the shared cache:
`grindDraw`, signing with that outcome, the draws written into the cache. -/
noncomputable def ParamSet.grindFirstSigner (_pk sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    ProbComp (ByteArray × p.cmaSpec.QueryCache) :=
  (fun z => (z.1, p.withByte c z.2)) <$> (do
    let g ← p.grindDraw grindFuel 0
    let r ← (simulateQ p.progSignImpl
      (p.signGrindBy hash5 t p.cmaQuery p.randQuery sk msg g.1)).run c.fst
    pure (r.1.1, p.writeGrind r.1.2 0 g.2 r.2))

/-- **The programming signer draws its grinding challenges first**, in distribution. -/
theorem ParamSet.signerOn_progSignImpl_evalDistEq (pk sk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) :
    p.signerOn hash5 t p.progSignImpl pk sk msg c =ᵈ p.grindFirstSigner hash5 t pk sk msg c :=
  EvalDistEq.map (p.run_simulateQ_progSignImpl_signBy hash5 t sk msg c.fst) _

end FAEST
