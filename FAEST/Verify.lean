/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Sign

/-!
# Verification

FAEST verification (specification Algorithm 7.3), as the reference computes it
(`faest_impl.c`, `faest_verify` at tag `v3.0.0`):

1. reject unless the top `w_grind` bits of `chall_3` are zero; `μ` and `iv` as in signing;
2. the VOLE reconstruction from `chall_3`, the opening and the corrections
   (`FAEST.ParamSet.voleReconstruct`);
3. `chall_1`, the VOLE hash `Q̃` of the rows with `D = Q̃ + ũ · Δ`, and `chall_2`;
4. the QuickSilver check: the keys `q + d · Δ` of the witness bits, each constraint's value at
   `Δ` (degree-2 constraints times `Δ^5`) hashed by the ZK hash, the masks
   `q* = Σ_{j<6} q̄_j Δ^j`, and `ã_0 = q̃ + Σ_{j=1}^{6} ã_j Δ^j`;
5. accept when `H2_3(chall_2 ‖ ã_0 ‖ ã_1..6 ‖ ctr)` is `chall_3`.

The reference's verifier evaluates, on the keys, the same constraint expressions whose
coefficients in `Δ` the prover hashes. The model computes them once
(`FAEST.ParamSet.owfConstraints`) and evaluates the polynomials at `Δ`: a key `q + d·Δ` is the
wire with tag `q` and value `d`, a public constant `c` the wire with value `c` and tag zero.

## Main definitions

* `FAEST.ParamSet.verifyOwf` — the verifier's `ã_0`.
* `FAEST.ParamSet.offCMult`, …, `offCtr` — where the signature's fields start.
* `FAEST.verify` — verification of a detached signature.
-/

@[expose] public section

namespace FAEST

open Assay

/-- The value of a polynomial at `x` (Horner). -/
def Poly.eval (F : BinaryField) (x : Nat) (a : Poly) : Nat :=
  a.foldr (fun c acc => F.mul acc x ^^^ c) 0

/-- The verifier's sink: the ZK hash of each constraint's value at `Δ`, raised to degree
seven. -/
def ConstraintSink.verifier (F : BinaryField) (delta delta5 : Nat) : ConstraintSink ZkHash :=
  let push (z : ZkHash) (v : Nat) := z.update (#[v] ++ Array.replicate 6 0)
  ⟨fun z c => push z (F.mul (c.eval F delta) delta5), fun z c => push z (c.eval F delta)⟩

namespace ParamSet

variable (p : ParamSet)

/-- The verifier's `ã_0` from the masked witness `d`, the rows `Q_row` (the keys' tags), the
masks `q̄`, `Δ`, the challenge `chall_2` and the prover's `ã_1, …, ã_6` (`aes_*_verifier`). -/
def verifyOwf (d : ByteArray) (qRows qBar : Array Nat) (delta : Nat)
    (owfIn owfOut chall2 a1toi : ByteArray) : Nat := Id.run do
  let ctx := p.proverCtx
  let F := ctx.F
  let dp := (Array.range 8).map fun j => F.pow delta j
  let sink := ConstraintSink.verifier F delta dp[5]!
  let w : Wires := ⟨(Wires.ofBytes d).val.extract 0 p.ell, qRows.extract 0 p.ell⟩
  let mut z := p.zkHashInit chall2
  for i in [0:p.ell] do
    z := sink.deg2 z (Poly.mul F (w.poly i) ((w.poly i).add #[0, 1]))
  z := p.owfConstraints ctx sink z w owfIn owfOut
  let qStar := (List.range 6).foldl (fun acc j => acc ^^^ F.mul qBar[j]! dp[j]!) 0
  let qTilde := (z.finalize (#[qStar] ++ Array.replicate 6 0))[0]!
  return (List.range 6).foldl
    (fun acc j => acc ^^^ F.mul (p.elemAt a1toi j) dp[j + 1]!) qTilde

end ParamSet

/-! ## The signature's layout -/

namespace ParamSet

variable (p : ParamSet)

/-- Where the corrections `c_mult` start. -/
def offCMult : Nat := (p.tau - 1) * (p.ell / 8)

/-- Where `ũ` starts. -/
def offUTilde : Nat := p.offCMult + nMaskCount * ((p.nMult + 7) / 8)

/-- Where the masked witness `d` starts. -/
def offD : Nat := p.offUTilde + 4 * (p.lambda / 8)

/-- Where `ã_1, …, ã_6` start. -/
def offA1toi : Nat := p.offD + p.ell / 8

/-- Where the opening starts. -/
def offDecom : Nat := p.offA1toi + 6 * (p.lambda / 8)

/-- Where `chall_3` starts. -/
def offChall3 : Nat := p.offDecom + p.tau * p.comBytes + p.tOpen * (p.lambda / 8)

/-- Where `iv_pre` starts. -/
def offIvPre : Nat := p.offChall3 + p.lambda / 8

/-- Where the grinding counter starts. -/
def offCtr : Nat := p.offIvPre + ivBytes

end ParamSet

/-- FAEST verification of the detached signature `sig` of `msg` under the public key
`pk = owf_in ‖ owf_out`, with the CRT tables `t`. -/
def verify (p : ParamSet) (t : Crt.Tables) (pk msg sig : ByteArray) : Bool := Id.run do
  let lb := p.lambda / 8
  if pk.size ≠ p.pkBytes || sig.size ≠ p.sigBytes then return false
  let c := sig.extract 0 p.offCMult
  let cMult := sig.extract p.offCMult p.offUTilde
  let uTilde := sig.extract p.offUTilde p.offD
  let d := sig.extract p.offD p.offA1toi
  let a1toi := sig.extract p.offA1toi p.offDecom
  let decom := sig.extract p.offDecom p.offChall3
  let chall3 := sig.extract p.offChall3 p.offIvPre
  let ivPre := sig.extract p.offIvPre p.offCtr
  let ctr := sig.extract p.offCtr (p.offCtr + 4)
  if !p.grindOk chall3 then return false
  let owfIn := pk.extract 0 p.owfInputBytes
  let owfOut := pk.extract p.owfInputBytes p.pkBytes
  let mu := p.hash (owfIn ++ owfOut ++ msg) 8 (2 * lb)
  let iv := p.hash (ivPre ++ mu) 4 ivBytes
  let some vr := p.voleReconstruct t iv chall3 decom c cMult | return false
  let F := p.field
  let chall1 := p.hash (mu ++ vr.h ++ c ++ cMult ++ ivPre) 9 (8 * lb + 8)
  let qTilde := p.voleHash chall1 (vr.qRows ++ vr.qBar)
  let dHash := p.elemsBytes ((Array.range 4).map fun i =>
    qTilde[i]! ^^^ F.mul (p.elemAt uTilde i) vr.delta)
  let chall2 := p.hash (chall1 ++ uTilde ++ dHash ++ d) 10 (3 * lb + 8)
  let a0 := p.verifyOwf d vr.qRows vr.qBar vr.delta owfIn owfOut chall2 a1toi
  return p.hash (chall2 ++ bytesOf a0 lb ++ a1toi ++ ctr) 11 lb == chall3

end FAEST
