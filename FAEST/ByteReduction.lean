/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteOracle
public import FAEST.FiatShamirBound
public import Assay.MultiRound.Padding
public import Assay.RandomOracle.ExtraQueries
public import Assay.RandomOracle.Routing

/-!
# From a byte-level forger to a forger against the chained random oracle

The reduction behind the byte-level EUF-NMA bound. A forger against the byte-level signatures
(`FAEST.byteNmaExperiment`) asks the verifier's hash functions as random oracles on byte strings.
`FAEST.ParamSet.chainForger` runs it, and the verifier on its forgery, against a router
(`Assay.RandomOracle.routeImpl`) that answers the challenge hashes `H9`, `H10`, `H11` through the
chained random oracle of the response protocol (`FAEST.ParamSet.byteGames`, padded with the
hashes' inputs) and the other hashes itself. At an `H9` query it reads the extracted response from
the `H1` queries made so far; before it, `iv = H4(iv_pre ‖ μ)`, `H0(iv)` and `H1(h)` are asked
(`FAEST.ParamSet.byteExtra`), so that the commitment is fixed when the challenge is drawn.

## Main definitions

* `FAEST.ParamSet.byteGames` — the response protocol of the FAEST constraints, padded with bytes.
* `FAEST.ParamSet.byteRoute` — the router's choice of chained queries.
* `FAEST.ParamSet.chainForger` — the forger against the chained random oracle.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp RoundByRound Assay Assay.MultiRound Assay.RandomOracle

variable (p : ParamSet) [Fact (Irreducible p.field.modulus)]

/-! ## The games -/

/-- The number of constraints on the keys: the bit constraints and the one-way function's. -/
noncomputable def ParamSet.byteCount : ℕ :=
  p.ell + p.constraintCount ByteArray.empty ByteArray.empty

/-- The constraints of the public key `pk` on the keys, in a number that does not depend on
`pk`. -/
noncomputable def ParamSet.byteConstraints (pk : ByteArray) :
    Fin p.byteCount → MvPolynomial (Fin (p.ell + 6 + 4)) (AdjoinRoot p.field.modulus) :=
  fun j => p.transcriptConstraints (p.pkIn pk) (p.pkOut pk)
    (Fin.cast (by rw [ParamSet.byteCount, p.constraintCount_eq]) j)

/-- Uniform challenges `chall_1`. -/
noncomputable instance ParamSet.sampleableChallenge : SampleableType p.Challenge :=
  haveI : Nonempty p.Challenge := ⟨⟨⟨Array.replicate _ 0⟩, Array.size_replicate⟩⟩
  SampleableType.ofFintype _

/-- Uniform challenges `chall_2`. -/
noncomputable instance ParamSet.sampleableChallengeRest : SampleableType p.ChallengeRest :=
  haveI : Nonempty p.ChallengeRest := ⟨⟨⟨Array.replicate _ 0⟩, Array.size_replicate⟩⟩
  SampleableType.ofFintype _

/-- Uniform challenges `chall_3`. -/
noncomputable instance ParamSet.sampleableRawChallenge : SampleableType p.RawChallenge :=
  haveI : Nonempty p.RawChallenge := ⟨⟨⟨Array.replicate _ 0⟩, Array.size_replicate⟩⟩
  SampleableType.ofFintype _

variable (hp : p ∈ allParamSets) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- The response protocol of the FAEST constraints: the VOLE hash under `chall_1`, the ZK hash's
batching under `chall_2`, QuickSilver's masks, and the keys `rawKey` of `chall_3`. -/
noncomputable abbrev ParamSet.responseGamesOf (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) (t : Crt.Tables) : KnowledgeExtractionFamily 3 :=
  responseGames 7 (p.voleHashFamily (p.ell + 6)) (p.zkBatch p.byteCount) p.byteConstraints
    (fun _ => p.transcriptMasks) (p.rawKey hp t)

/-- **The games of the reduction**: the response protocol, each message padded with the bytes of
the hash input it was read from. -/
noncomputable abbrev ParamSet.byteGames (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) (t : Crt.Tables) : KnowledgeExtractionFamily 3 :=
  (p.responseGamesOf hp t).pad fun _ => ByteArray

/-- Equality of chained queries, classically: the reduction needs it only to cache them. -/
noncomputable instance ParamSet.decEqChainQuery : DecidableEq (p.byteGames hp t).ChainQuery :=
  Classical.decEq _

/-- Equality of chained keys, classically. -/
noncomputable instance ParamSet.decEqChainKey : DecidableEq (p.byteGames hp t).ChainKey :=
  Classical.decEq _

/-! ## Reading the challenge hashes' inputs -/

/-- The fields of an `H9` input `μ ‖ h ‖ c ‖ c_mult ‖ iv_pre`: `μ`, `h`, `c`, `c_mult`, `iv_pre`. -/
def ParamSet.chall1Fields (x : ByteArray) :
    ByteArray × ByteArray × ByteArray × ByteArray × ByteArray :=
  let a := 2 * (p.lambda / 8)
  let b := a + p.h1Bytes
  let c := b + p.offCMult
  let d := c + (p.offUTilde - p.offCMult)
  (x.extract 0 a, x.extract a b, x.extract b c, x.extract c d,
    x.extract d (d + (p.offCtr - p.offIvPre)))

/-- The bytes of a `chall_1` at the start of an `H10` input. -/
def ParamSet.chall1Length : ℕ := 8 * (p.lambda / 8) + 8

/-- The bytes of a `chall_2` at the start of an `H11` input. -/
def ParamSet.chall2Length : ℕ := 3 * (p.lambda / 8) + 8

/-- The round-1 message of an `H10` input `chall_1 ‖ ũ ‖ ṽ ‖ d`: `ũ`, `ṽ` and the correction `d`,
read in the field. -/
noncomputable def ParamSet.chall2Message (x : ByteArray) :
    (Fin 4 → AdjoinRoot p.field.modulus) × (Fin 4 → AdjoinRoot p.field.modulus) ×
      (Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus) :=
  let a := p.chall1Length
  let b := a + 4 * (p.lambda / 8)
  let c := b + 4 * (p.lambda / 8)
  (p.hashValues (x.extract a b), p.hashValues (x.extract b c),
    p.correction (x.extract c (c + p.ell / 8)))

/-- The round-2 message of an `H11` input `chall_2 ‖ ã_0 ‖ ã_1 … ã_6 ‖ ctr`: the coefficients
`ã_0, …, ã_6`, read in the field. -/
noncomputable def ParamSet.chall3Message (x : ByteArray) : Fin 7 → AdjoinRoot p.field.modulus :=
  let a := p.chall2Length
  let b := a + p.lambda / 8
  p.checkCoefficients (ofLE (x.extract a b)) (x.extract b (b + 6 * (p.lambda / 8)))

/-! ## The extracted response at a snapshot -/

/-- The `H0` and `H1` entries of a trace of the verifier's hash functions. -/
def ParamSet.bavcTrace (p : ParamSet)
    (l : List ((q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) × p.byteSpec.Range q)) :
    List ((t : ByteArray ⊕ ByteArray) × p.bavcSpec.Range t) :=
  l.filterMap fun e => match e with
    | ⟨.inl t, y⟩ => some ⟨t, y⟩
    | ⟨.inr _, _⟩ => none

/-- The router's mirror of the verifier's hash functions. -/
abbrev ParamSet.ByteMirror (p : ParamSet) : Type := Mirror p.byteSpec

/-- **The extracted response at a snapshot** `m` of the mirror, for the `H9` input `x`: at each
`chall_3`, the extractor's response from the `H1` inputs of `m`, with `iv` and `H0(iv)` read from
`m`, as keys. -/
noncomputable def ParamSet.snapshotResponse (m : p.ByteMirror) (x : ByteArray) :
    p.RawChallenge → Option (Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus) :=
  let f := p.chall1Fields x
  let iv := p.cacheTagged m.1 .iv (f.2.2.2.2 ++ f.1)
  fun chall3 => (p.extractedResponse hash5 t (p.knownInputs (p.bavcTrace m.2))
    (p.cacheHash1 (p.bavcCache m.1)) f.2.1 iv (p.cacheHash0 (p.bavcCache m.1) iv) f.2.2.1
    f.2.2.2.1 chall3.1).map fun r => p.keyVector r.1 r.2

/-! ## The router -/

/-- The router's private data: for each `H9` input routed, the mirror when it was routed. -/
abbrev ParamSet.Snapshots (p : ParamSet) : Type := ByteArray → Option p.ByteMirror

/-- The chained query of round 0 for the `H9` input `x`, at the public key, with the extracted
response at the snapshot `m`. -/
noncomputable def ParamSet.point1 (pk : ByteArray) (m : p.ByteMirror) (x : ByteArray) :
    (p.byteGames hp t).ChainQuery :=
  ⟨0, .inl pk, (p.snapshotResponse hash5 t m x, x)⟩

/-- The chained query of round 1 for the `H10` input `x`, at the `chall_1` it starts with. -/
noncomputable def ParamSet.point2 (x : ByteArray) (h : p.chall1Length ≤ x.size) :
    (p.byteGames hp t).ChainQuery :=
  ⟨1, .inr ⟨0, ⟨x.extract 0 p.chall1Length, by
    simp [ByteArray.size_extract, ParamSet.chall1Length] at h ⊢; omega⟩⟩, (p.chall2Message x, x)⟩

/-- The chained query of round 2 for the `H11` input `x`, at the `chall_2` it starts with. -/
noncomputable def ParamSet.point3 (x : ByteArray) (h : p.chall2Length ≤ x.size) :
    (p.byteGames hp t).ChainQuery :=
  ⟨2, .inr ⟨1, ⟨x.extract 0 p.chall2Length, by
    simp [ByteArray.size_extract, ParamSet.chall2Length] at h ⊢; omega⟩⟩, (p.chall3Message x, x)⟩

/-- **The router's choice.** `H9` at `x` is the chained query of round 0 at the public key, with
the extracted response at the current mirror; `H10` and `H11` are the chained queries of rounds 1
and 2 at the challenge their input starts with, with the message they carry; each is padded with
the input. The other hashes are answered by the router. -/
noncomputable def ParamSet.byteRoute (pk : ByteArray) (s : p.ByteMirror × p.Snapshots) :
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) →
      Option (Σ q' : (p.byteGames hp t).ChainQuery,
        (p.byteGames hp t).chainSpec.Range q' ≃ p.byteSpec.Range q)
  | .inr (.chall1, x) => some ⟨p.point1 hp hash5 t pk s.1 x, Equiv.refl _⟩
  | .inr (.chall2, x) =>
    if h : p.chall1Length ≤ x.size then some ⟨p.point2 hp t x h, Equiv.refl _⟩ else none
  | .inr (.chall3, x) =>
    if h : p.chall2Length ≤ x.size then some ⟨p.point3 hp t x h, Equiv.refl _⟩ else none
  | _ => none

/-- The router records the mirror at each `H9` input it routes. -/
def ParamSet.byteRecord (s : p.ByteMirror × p.Snapshots)
    (q : (ByteArray ⊕ ByteArray) ⊕ (HashTag × ByteArray)) : p.Snapshots :=
  match q with
  | .inr (.chall1, x) => Function.update s.2 x (some s.1)
  | _ => s.2

/-- **The extra queries**: before `H9` at `μ ‖ h ‖ c ‖ c_mult ‖ iv_pre`, `iv = H4(iv_pre ‖ μ)`,
`H0(iv)` and `H1(h)`. -/
def ParamSet.byteExtra :
    (t : (unifSpec + p.byteSpec).Domain) → OracleComp (unifSpec + p.byteSpec) Unit
  | .inr (.inr (.chall1, x)) => do
    let f := p.chall1Fields x
    let iv ← p.byteQuery (.inr (.iv, f.2.2.2.2 ++ f.1))
    let _ ← p.byteQuery (.inl (.inl iv.1))
    let _ ← p.byteQuery (.inl (.inr f.2.1))
    pure ()
  | _ => pure ()

/-! ## The forger against the chained random oracle -/

/-- The verifier's inputs to `H9`, `H10` and `H11` for the message `msg` and signature `sig`, with
the hash functions read from the cache `c`. -/
def ParamSet.challengeInputs (c : p.byteSpec.QueryCache) (pk msg sig : ByteArray) :
    ByteArray × ByteArray × ByteArray :=
  let hash := p.cacheHashes hash5 c
  let s := p.sigFields sig
  let mu := p.verifierMu hash pk msg
  let iv := p.verifierIv hash mu s
  let vr := (p.voleReconstructWith (hash 0) (hash 1) (hash 5) t iv s.chall3 s.decom s.c
      s.cMult).getD
    ⟨0, ByteArray.empty, #[], #[]⟩
  let chall1 := p.verifierChall1 hash mu vr.h s
  let chall2 := p.verifierChall2 hash chall1 vr s
  (mu ++ vr.h ++ s.c ++ s.cMult ++ s.ivPre,
    chall1 ++ s.uTilde ++ p.verifierDHash chall1 vr s.uTilde ++ s.d,
    chall2 ++ bytesOf (p.verifierA0 pk chall2 vr s) (p.lambda / 8) ++ s.a1toi ++ s.ctr)

/-- **The forged proof** read from the router's end state: the verifier's challenge inputs, each
with the message the router routed it with. -/
noncomputable def ParamSet.forgedProof (s : p.ByteMirror × p.Snapshots) (pk msg sig : ByteArray) :
    (p.byteGames hp t).FSProof :=
  let x := p.challengeInputs hash5 t s.1.1 pk msg sig
  ⟨fun round => match round with
    | 0 => (p.snapshotResponse hash5 t ((s.2 x.1).getD (∅, [])) x.1, x.1)
    | 1 => (p.chall2Message x.2.1, x.2.1)
    | 2 => (p.chall3Message x.2.2, x.2.2), ()⟩

/-- The forger's run followed by the verifier on its forgery, keeping both. -/
def ParamSet.forgeAndVerify (forger : ByteArray → OracleComp (unifSpec + p.byteSpec)
    (ByteArray × ByteArray)) (pk : ByteArray) :
    OracleComp (unifSpec + p.byteSpec) ((ByteArray × ByteArray) × Bool) := do
  let out ← forger pk
  let b ← p.verifyQ hash5 t pk out.1 out.2
  return (out, b)

/-- **The forger against the chained random oracle**: run the byte-level forger and the verifier
on its forgery, with the extra queries, through the router; output the forged message and the
proof read from the router's end state. -/
noncomputable def ParamSet.chainForger
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray))
    (pk : ByteArray) :
    OracleComp (unifSpec + (p.byteGames hp t).chainSpec)
      (ByteArray × (p.byteGames hp t).FSProof) := do
  let z ← (simulateQ (routeImpl (p.byteRoute hp hash5 t pk) fun s q _ => p.byteRecord s q)
    (simulateQ (withExtra p.byteExtra) (p.forgeAndVerify hash5 t forger pk))).run
      ((∅, []), fun _ => none)
  return (z.1.1.1, p.forgedProof hp hash5 t z.2 pk z.1.1.1 z.1.1.2)

end FAEST
