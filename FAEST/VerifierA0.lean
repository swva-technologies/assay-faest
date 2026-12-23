/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.MaskEntry
public import FAEST.GgmSigner

/-!
# Signing with the verifier's `ã_0`

The signing simulator cannot compute the prover's `ã_0` without the witness. It computes the
verifier's instead, from the rows the small VOLEs determine (`qRowsOf`) and the verifier's gate
hashes (`respondA0By`), with the witness and the one-way function's input and output given. For an accepted key the two agree (`respondGvBy_eq_respondA0By`, from
`honest_a0`), so the real signer is this one with the real key. In it the witness enters only
through `d` and `ã_1, …, ã_6`, which the witness swap keeps: two provers agreeing on these, the
corrections, `c_mult` and `ũ`, with rows correlated with the same verifier rows, give the same
challenge-phase pieces (`a0Phase_swap`).
-/

@[expose] public section

namespace FAEST

open Finset Assay


section respond

variable (p : ParamSet) (t : Crt.Tables) {m : Type → Type} [Monad m]
  (byteQ : (q : _) → m (p.byteSpec.Range q))

/-- **The challenge phase with the verifier's `ã_0`**: `respondGvBy`, except that `ã_0` is what
the verifier recomputes from the rows `qRowsOf` the small VOLEs determine and the verifier's gate
hashes `kv`, not the prover's. The witness enters only through `d`. -/
def ParamSet.respondA0By (witness owfIn owfOut mu ivPre hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) (kv : Array ℕ) (g : Option (ByteArray × ℕ)) :
    m (ByteArray × ByteArray) :=
  let lb := p.lambda / 8
  let vc := p.voleCommitG t hi bavc sv gv
  let chall3 := (g.map Prod.fst).getD ByteArray.empty
  let resp := p.voleResponseG t chall3 (p.qRowsOf chall3 vc.c sv) vc.cMult kv
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (uBits ++ vc.uBar))
  let vTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let a := fun c2 : p.ChallengeRest =>
    p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut c2.1
  let a1toi := fun c2 : p.ChallengeRest => p.elemsBytes ((a c2).extract 1 7)
  let a0 := fun c2 : p.ChallengeRest => p.verifyOwf d resp.1 resp.2
    (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda)
    owfIn owfOut c2.1 (a1toi c2)
  p.grindPhase byteQ
    (mu ++ bavc.h ++ vc.c ++ vc.cMult ++ ivPre)
    (fun c1 => c1.1 ++ uTilde c1 ++ vTilde c1 ++ d) bavc
    (fun _ c2 => c2.1 ++ bytesOf (a0 c2) lb ++ a1toi c2)
    (fun c1 c2 out => match out with
      | some (decom, chall3, ctr) =>
        vc.c ++ vc.cMult ++ uTilde c1 ++ d ++ a1toi c2 ++ decom ++ chall3 ++ ivPre ++ u32le ctr
      | none => ByteArray.empty) g

/-- **An honest prover's `ã_0` is the verifier's**: for an accepted key, the challenge phase is
the one with the verifier's `ã_0`, given the verifier's gate hashes at the rows the small VOLEs
determine. -/
theorem ParamSet.respondGvBy_eq_respondA0By (hp : p ∈ allParamSets) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) (hash5 : ByteArray → ByteArray)
    (sk mu ivPre hi iv : ByteArray) (bavc : Bavc) (sv : Array ℕ × Array ℕ)
    (hsv : sv.2.size = ∑ i ∈ range p.tau, p.depth i)
    (hsk : sk.size = p.owfInputBytes + p.lambda / 8)
    (hacc : keyAccepted (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true)
    (g : Option (ByteArray × ℕ)) :
    p.respondGvBy t byteQ sk mu ivPre hi bavc sv (p.gateValues hash5 t iv sv) g =
      p.respondA0By t byteQ
        (p.extendWitness (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
          (sk.extract 0 p.owfInputBytes)) (sk.extract 0 p.owfInputBytes)
        (owf p (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
          (sk.extract 0 p.owfInputBytes)) mu ivPre hi bavc sv (p.gateValues hash5 t iv sv)
        (p.keyValues hash5 t iv (p.qRowsOf ((g.map Prod.fst).getD ByteArray.empty)
          (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv)) g := by
  -- Only `ã_0` differs, and `honest_a0` equates it.
  have : Fact (Irreducible p.field.modulus) := ⟨irreducible_field hp⟩
  unfold ParamSet.respondGvBy ParamSet.respondA0By
  simp only
  congr 2
  funext c1 c2
  congr 3
  set chall3 := (g.map Prod.fst).getD ByteArray.empty
  have hQ := rowsCorrelated_qRowsOf p chall3
    (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv hsv
  have := honest_a0 hp htab hcrt hbasis hshape hash5 hi bavc iv sv _ chall3 c2 hQ
    (key := sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
    (owfIn := sk.extract 0 p.owfInputBytes) (by simp [hsk]) (by simp [hsk]) hacc
  simp only at this
  rw [this]

/-- The pieces of the challenge phase with the verifier's `ã_0`: the input of `H2_1`, the input
of `H2_2` at `chall_1`, the input of `H2_3` and the signature at `chall_1`, `chall_2`. -/
def ParamSet.a0Phase (witness owfIn owfOut mu ivPre hi : ByteArray) (bavc : Bavc) (sv : Array ℕ × Array ℕ)
    (gv : Array (ℕ × ℕ)) (kv : Array ℕ) (g : Option (ByteArray × ℕ)) :
    ByteArray × (p.Challenge → ByteArray) × (p.Challenge → p.ChallengeRest → ByteArray) ×
      (p.Challenge → p.ChallengeRest → ByteArray) :=
  let lb := p.lambda / 8
  let vc := p.voleCommitG t hi bavc sv gv
  let chall3 := (g.map Prod.fst).getD ByteArray.empty
  let resp := p.voleResponseG t chall3 (p.qRowsOf chall3 vc.c sv) vc.cMult kv
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (uBits ++ vc.uBar))
  let vTilde := fun c1 : p.Challenge => p.elemsBytes (p.voleHash c1.1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let a := fun c2 : p.ChallengeRest =>
    p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut c2.1
  let a1toi := fun c2 : p.ChallengeRest => p.elemsBytes ((a c2).extract 1 7)
  let a0 := fun c2 : p.ChallengeRest => p.verifyOwf d resp.1 resp.2
    (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda)
    owfIn owfOut c2.1 (a1toi c2)
  (mu ++ bavc.h ++ vc.c ++ vc.cMult ++ ivPre,
    fun c1 => c1.1 ++ uTilde c1 ++ vTilde c1 ++ d,
    fun _ c2 => c2.1 ++ bytesOf (a0 c2) lb ++ a1toi c2,
    fun c1 c2 => match p.grindOutput bavc g with
      | some (decom, chall3, ctr) =>
        vc.c ++ vc.cMult ++ uTilde c1 ++ d ++ a1toi c2 ++ decom ++ chall3 ++ ivPre ++ u32le ctr
      | none => ByteArray.empty)

/-- The challenge phase with the verifier's `ã_0` queries `H2_1` and `H2_2` at its pieces. -/
theorem ParamSet.respondA0By_eq (witness owfIn owfOut mu ivPre hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) (kv : Array ℕ) (g : Option (ByteArray × ℕ)) :
    p.respondA0By t byteQ witness owfIn owfOut mu ivPre hi bavc sv gv kv g = (do
      let c1 ← byteQ (.inr (.chall1, (p.a0Phase t witness owfIn owfOut mu ivPre hi bavc sv gv kv g).1))
      let c2 ← byteQ (.inr (.chall2, (p.a0Phase t witness owfIn owfOut mu ivPre hi bavc sv gv kv g).2.1 c1))
      pure ((p.a0Phase t witness owfIn owfOut mu ivPre hi bavc sv gv kv g).2.2.2 c1 c2,
        (p.a0Phase t witness owfIn owfOut mu ivPre hi bavc sv gv kv g).2.2.1 c1 c2)) :=
  rfl

end respond

variable (p : ParamSet) (t : Crt.Tables)

/-- **The swap's congruence**: two provers, with witnesses `w`, `w'`, small VOLEs `sv`, `sv'`,
masks' high bits `hi`, `hi'` and gate hashes from `H5`, `H5'`, give the same challenge-phase
pieces at `chall_1`, `chall_2` when the second's rows are correlated with the rows the first
determines, and they agree on the corrections, `c_mult`, `d`, `ũ`, `ã_1, …, ã_6` and the
verifier's gate hashes. `ṽ` agrees because both are the verifier's `d` hash. -/
theorem ParamSet.a0Phase_swap (hp : p ∈ allParamSets) (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true) (hash5 hash5' : ByteArray → ByteArray)
    (w w' owfIn owfOut mu ivPre hi hi' iv : ByteArray) (bavc : Bavc)
    (sv sv' : Array ℕ × Array ℕ)
    (g : Option (ByteArray × ℕ)) (c1 : p.Challenge) (c2 : p.ChallengeRest)
    (hsv : sv.2.size = ∑ i ∈ range p.tau, p.depth i)
    (hQ' : p.RowsCorrelated ((g.map Prod.fst).getD ByteArray.empty)
      (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c
      (p.qRowsOf ((g.map Prod.fst).getD ByteArray.empty)
        (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv) sv')
    (hc : (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).c =
      (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c)
    (hcm : (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).cMult =
      (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).cMult)
    (hd : bitsOf w' ^^^ (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).u =
      bitsOf w ^^^ (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).u)
    (hu : p.voleHash c1.1 (((Array.range p.ell).map fun i =>
        if bit (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).u i then 1 else 0) ++
        (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).uBar) =
      p.voleHash c1.1 (((Array.range p.ell).map fun i =>
        if bit (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).u i then 1 else 0) ++
        (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).uBar))
    (ha : ((p.proveOwf w' (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).vRows
        (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).uBar
        (p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')).vBar owfIn owfOut
        c2.1).extract 1 7) =
      ((p.proveOwf w (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).vRows
        (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).uBar
        (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).vBar owfIn owfOut
        c2.1).extract 1 7))
    (hkey : p.keyValues hash5' t iv (p.qRowsOf ((g.map Prod.fst).getD ByteArray.empty)
        (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv) =
      p.keyValues hash5 t iv (p.qRowsOf ((g.map Prod.fst).getD ByteArray.empty)
        (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv)) :
    let kv := p.keyValues hash5 t iv (p.qRowsOf ((g.map Prod.fst).getD ByteArray.empty)
      (p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)).c sv)
    let X := p.a0Phase t w owfIn owfOut mu ivPre hi bavc sv (p.gateValues hash5 t iv sv) kv g
    let X' := p.a0Phase t w' owfIn owfOut mu ivPre hi' bavc sv' (p.gateValues hash5' t iv sv') kv g
    X'.1 = X.1 ∧ X'.2.1 c1 = X.2.1 c1 ∧ X'.2.2.1 c1 c2 = X.2.2.1 c1 c2 ∧
      X'.2.2.2 c1 c2 = X.2.2.2 c1 c2 := by
  intro kv X X'
  have : Fact (Irreducible p.field.modulus) := ⟨irreducible_field hp⟩
  simp only [X, X', ParamSet.a0Phase]
  set chall3 := (g.map Prod.fst).getD ByteArray.empty
  set vc := p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)
  set vc' := p.voleCommitG t hi' bavc sv' (p.gateValues hash5' t iv sv')
  set Q := p.qRowsOf chall3 vc.c sv
  have hQ : p.RowsCorrelated chall3 vc.c Q sv := rowsCorrelated_qRowsOf p chall3 vc.c sv hsv
  have hQ'' : Q = p.qRowsOf chall3 vc'.c sv' := by
    rw [hc]; exact eq_qRowsOf_of_rowsCorrelated hQ'
  -- `ṽ`: both are the verifier's `d` hash on the same response.
  have hv : p.elemsBytes (p.voleHash c1.1 (vc'.vRows ++ vc'.vBar)) =
      p.elemsBytes (p.voleHash c1.1 (vc.vRows ++ vc.vBar)) := by
    have h1 := honest_dHash hp htab hcrt hbasis hshape hash5 hi bavc iv sv Q chall3 c1.1
      ByteArray.empty hQ
    have h2 := honest_dHash hp htab hcrt hbasis hshape hash5' hi' bavc iv sv' Q chall3 c1.1
      ByteArray.empty (by rw [hc]; exact hQ')
    simp only at h1 h2
    rw [hcm, hkey, hu, h1] at h2
    exact h2.symm
  have hd' : bytesOf (bitsOf w' ^^^ vc'.u) (p.ell / 8) =
      bytesOf (bitsOf w ^^^ vc.u) (p.ell / 8) := by
    rw [hd]
  have hr : p.voleResponseG t chall3 (p.qRowsOf chall3 vc'.c sv') vc'.cMult kv =
      p.voleResponseG t chall3 Q vc.cMult kv := by rw [← hQ'', hcm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hc, hcm]
  · simp only [hu, hv, hd']
  · simp only [hr, hd', ha]
  · simp only [hc, hcm, hu, hd', ha]


end FAEST
