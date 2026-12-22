/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtLift
public import FAEST.OwfConstraints
public import FAEST.QuickSilverCheck
public import FAEST.SymbolicCircuit
public import FAEST.VoleHashModel
public import FAEST.VoleResponse
public import FAEST.WordBits
public import Assay.Vole.ResponseProtocol
import Assay.Kat.Bytes

/-!
# The verifier's transcript

FAEST's byte-level verifier, read as the VOLE-in-the-head proof of `Assay.Vole`. The verifier is
first written with its hashes as functions (`FAEST.ParamSet.verifyWith`, which `verify` is with
SHAKE): it accepts exactly when the signature and key have their sizes, `chall_3` passes grinding,
the VOLE reconstructs at `chall_3`, and `chall_3` is the hash `H11` of the chained transcript
`μ = H8(pk ‖ msg)`, `chall_1 = H9(μ ‖ h ‖ c ‖ c_mult ‖ iv_pre)`,
`chall_2 = H10(chall_1 ‖ ũ ‖ ṽ ‖ d)` (`verifyWith_eq_true_iff`).

The reconstruction is then an accepting transcript of `Assay.Vole.ResponseAccepts`
(`responseAccepts_of_voleReconstructWith`): its rows and masks are the keys (`ℓ + 10` of them),
the VOLE hash under `chall_1` is Assay's polynomial hash and the recomputed `ṽ` is `q̃ + ũ Δ`,
and the verifier's `ã_0` is QuickSilver's check on the batched constraints. The constraints are
the bit constraints `w_i (w_i + 1)` on the witness and the AES circuit's `constraintPolys`
(`signatureConstraints`): each value the verifier hashes is QuickSilver's value of its constraint
at degree seven (`elem_constraintValues`), and the ZK hash batches them
(`sum_zkBatch_constraintValues`). With grinding, `Δ` is the raw challenge's key `rawKey`
(`verifyWith_accepts`).

## Main definitions

* `FAEST.ParamSet.verifyWith` — the verifier with its hashes as functions.
* `FAEST.ParamSet.signatureConstraints` — the bit constraints and the AES circuit.
* `FAEST.ParamSet.keyVector`, `FAEST.ParamSet.correction`, `FAEST.ParamSet.checkCoefficients`
  — the transcript read in the field.

## Main results

* `FAEST.verifyWith_eq_true_iff` — what the verifier checks.
* `FAEST.responseAccepts_of_voleReconstructWith` — a reconstruction passes QuickSilver.
* `FAEST.verifyWith_accepts` — an accepted signature is an accepting transcript.
-/

@[expose] public section

namespace FAEST

open Assay Polynomial

/-- Horner's rule: the executable value of a coefficient array at `x`, read in the field, is its
polynomial at `x`. -/
theorem Poly.elem_eval {F : BinaryField} (hF : F.WellFormed) (x : ℕ) (a : Poly) :
    F.elem (a.eval F x) = (a.toPolynomial F).eval (F.elem x) := by
  -- Horner's rule on the list of coefficients.
  have hl : ∀ l : List ℕ, F.elem (l.foldr (fun c acc => F.mul acc x ^^^ c) 0) =
      ∑ i ∈ Finset.range l.length, F.elem l[i]! * F.elem x ^ i := by
    intro l
    induction l with
    | nil => simp [BinaryField.elem_zero]
    | cons c l ih =>
      rw [List.foldr_cons, BinaryField.elem_xor, BinaryField.elem_mul _ hF, ih,
        List.length_cons, Finset.sum_range_succ', Finset.sum_mul]
      simp [pow_succ, mul_assoc]
  rw [Poly.eval, ← Array.foldr_toList, hl, Poly.toPolynomial, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [getElem!_def]




/-- **A constraint's value at `Δ`.** If a constraint of degree `e ∈ {2, 7}` is the check
polynomial of `g` on tags `V` and values `w`, the value the verifier hashes for it (times
`Δ^5` for degree two) is QuickSilver's value of `g` at degree seven on the keys
`V + w Δ`. -/
theorem elem_valueVector {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    {σ : Type} (c : Constraint) (g : MvPolynomial σ (AdjoinRoot p.field.modulus))
    (V w : σ → AdjoinRoot p.field.modulus) {e : ℕ} (he : e = 7 ∨ e = 2)
    (hc : c.1 = decide (e = 7)) (hpoly : c.2.toPolynomial p.field = Vole.checkPoly g e V w)
    (hg : g.totalDegree ≤ e) (delta : ℕ) :
    p.field.elem (valueVector p.field delta (p.field.pow delta 5) c)[0]! =
      Vole.checkValue g 7 (fun i => V i + w i * p.field.elem delta) (p.field.elem delta) := by
  -- The value at `Δ` is the check polynomial at `Δ`, raised to degree seven for degree two.
  have hF := field_wellFormed hp
  have hval : p.field.elem (c.2.eval p.field delta) =
      Vole.checkValue g e (fun i => V i + w i * p.field.elem delta) (p.field.elem delta) := by
    rw [Poly.elem_eval hF, hpoly, Vole.eval_checkPoly]
  rcases he with rfl | rfl
  · simp only [valueVector, hc, decide_true, ite_true]
    simpa using hval
  · simp only [valueVector, hc, show ¬ (2 = 7) by omega, decide_false, Bool.false_eq_true,
      ite_false]
    have h0 : (#[p.field.mul (c.2.eval p.field delta) (p.field.pow delta 5)] ++
        Array.replicate 6 0)[0]! = p.field.mul (c.2.eval p.field delta) (p.field.pow delta 5) := by
      simp
    rw [h0, BinaryField.elem_mul _ hF, BinaryField.elem_pow _ hF, hval, mul_comm]
    conv_rhs => rw [show (7 : ℕ) = 5 + 2 from rfl, Vole.checkValue_raise hg]




/-- A wire's polynomial `[t, v]` is `v X + t`. -/
theorem toPolynomial_pair (F : BinaryField) (t v : ℕ) :
    Poly.toPolynomial F #[t, v] = C (F.elem v) * X + C (F.elem t) := by
  simp [Poly.toPolynomial, Finset.sum_range_succ, add_comm]

/-- The verifier's bit constraint on wire `i` is the check polynomial of `X_j (X_j + 1)` at
degree two, on the wire's tag and value. -/
theorem toPolynomial_bitConstraint {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] {σ : Type} (w : Wires)
    (j : σ) (i : ℕ) (V W : σ → AdjoinRoot p.field.modulus) (hV : V j = p.field.elem w.tag[i]!)
    (hW : W j = p.field.elem w.val[i]!) :
    (Poly.mul p.field (w.poly i) ((w.poly i).add #[0, 1])).toPolynomial p.field =
      Vole.checkPoly (MvPolynomial.X j * (MvPolynomial.X j + 1)) 2 V W := by
  -- `X_j` at bound one is the wire's line; the constant `1` at bound one is `X`.
  have hF := field_wellFormed hp
  have h1 : (MvPolynomial.X j : MvPolynomial σ (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 := by
    simp
  have h2 : (MvPolynomial.X j + 1 : MvPolynomial σ (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le h1 (by simp))
  have hm := Vole.checkPoly_mul h1 h2 V W
  rw [show (1 : ℕ) + 1 = 2 from rfl] at hm
  rw [hm, Vole.checkPoly_add,
    ← MvPolynomial.C_1, Vole.checkPoly_C, Vole.checkPoly_X, Poly.toPolynomial_mul hF,
    Poly.toPolynomial_add, Wires.poly, toPolynomial_pair, toPolynomial_pair, hV, hW]
  simp only [Vole.line, BinaryField.elem_zero, BinaryField.elem_one, map_zero, map_one,
    add_zero, one_mul, pow_one]




variable {p : ParamSet} [Fact (Irreducible p.field.modulus)]

/-- The bit constraint `w_i (w_i + 1)` on witness bit `i`. -/
noncomputable def ParamSet.bitPoly (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (i : Fin p.ell) : MvPolynomial (Fin p.ell) (AdjoinRoot p.field.modulus) :=
  MvPolynomial.X i * (MvPolynomial.X i + 1)

/-- The constraints the verifier checks: the bit constraints on the witness, then the one-way
function's. -/
noncomputable def ParamSet.signatureConstraints (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (owfIn owfOut : ByteArray) :
    Fin (p.ell + p.constraintCount owfIn owfOut) →
      MvPolynomial (Fin p.ell) (AdjoinRoot p.field.modulus) :=
  Fin.append p.bitPoly (p.constraintPolys owfIn owfOut)

/-- **The constraint values are QuickSilver's.** On wires holding `ℓ` bits with their tags,
the list of values the verifier hashes has one entry per constraint of
`signatureConstraints`, and entry `j` is QuickSilver's value of constraint `j` at degree seven
on the keys `tag + val Δ`. -/
theorem elem_constraintValues (hp : p ∈ allParamSets) {w : Wires} (hv : w.val.size = p.ell)
    (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1) (owfIn owfOut : ByteArray)
    (delta : ℕ) :
    ∃ hlen : ((p.constraintList p.proverCtx w owfIn owfOut).map
        (valueVector p.field delta (p.field.pow delta 5))).length =
        p.ell + p.constraintCount owfIn owfOut,
      ∀ j : Fin (p.ell + p.constraintCount owfIn owfOut),
        p.field.elem (((p.constraintList p.proverCtx w owfIn owfOut).map
          (valueVector p.field delta (p.field.pow delta 5)))[j.1]'(by rw [hlen]; exact j.2))[0]! =
        Vole.checkValue (p.signatureConstraints owfIn owfOut j) 7
          (fun i => p.field.elem w.tag[i.1]! + p.field.elem w.val[i.1]! * p.field.elem delta)
          (p.field.elem delta) := by
  have hown := ParamSet.length_owfConstraintList hp hv ht hb owfIn owfOut
  have hbits : (ParamSet.bitConstraintList p.proverCtx.F w p.ell).length = p.ell := by
    simp [ParamSet.bitConstraintList]
  refine ⟨by simp [ParamSet.constraintList, hown, hbits], fun j => ?_⟩
  simp only [List.getElem_map]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · have hi : (i : ℕ) < (ParamSet.bitConstraintList p.proverCtx.F w p.ell).length := by
      rw [hbits]; exact i.2
    have hdeg : (p.bitPoly i).totalDegree ≤ 2 := by
      unfold ParamSet.bitPoly
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (MvPolynomial.X i : MvPolynomial (Fin p.ell)
          (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 := by simp
      exact add_le_add hx ((MvPolynomial.totalDegree_add _ _).trans (max_le hx (by simp)))
    simp only [ParamSet.signatureConstraints, Fin.append_left, Fin.val_castAdd,
      ParamSet.constraintList, List.getElem_append_left hi]
    simp only [ParamSet.bitConstraintList, List.getElem_map, List.getElem_range]
    rw [show p.proverCtx.F = p.field from rfl]
    have hpoly := toPolynomial_bitConstraint hp w i i (fun i => p.field.elem w.tag[i.1]!)
      (fun i => p.field.elem w.val[i.1]!) rfl rfl
    have := elem_valueVector hp (false, Poly.mul p.field (w.poly ↑i) ((w.poly ↑i).add #[0, 1]))
      (p.bitPoly i) (fun i => p.field.elem w.tag[i.1]!)
      (fun i => p.field.elem w.val[i.1]!) (Or.inr rfl) (by simp) hpoly hdeg delta
    exact this
  · obtain ⟨h1, h2, h3⟩ := ParamSet.toPolynomial_owfConstraintList hp hv ht hb owfIn owfOut k
    simp only [ParamSet.signatureConstraints, Fin.append_right, Fin.val_natAdd,
      ParamSet.constraintList]
    rw [List.getElem_append_right (by rw [hbits]; omega)]
    have hidx : p.ell + k.1 - (ParamSet.bitConstraintList p.proverCtx.F w p.ell).length = k.1 := by
      rw [hbits]; omega
    simp only [hidx]
    have hdeg : p.constraintDegree owfIn owfOut k = 7 ∨ p.constraintDegree owfIn owfOut k = 2 := by
      simp only [ParamSet.constraintDegree]
      split <;> simp
    exact elem_valueVector hp _ (p.constraintPolys owfIn owfOut k)
      (fun i => p.field.elem w.tag[i.1]!) (fun i => p.field.elem w.val[i.1]!) hdeg h1 h2 h3 delta

/-- **The batched constraint values**: the ZK hash's batching of the verifier's values is
QuickSilver's value of the batched `signatureConstraints`. -/
theorem sum_zkBatch_constraintValues (hp : p ∈ allParamSets) {w : Wires}
    (hv : w.val.size = p.ell) (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1)
    (owfIn owfOut : ByteArray) (delta : ℕ) (r : p.ChallengeRest) :
    let vs := (p.constraintList p.proverCtx w owfIn owfOut).map
      (valueVector p.field delta (p.field.pow delta 5))
    ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][0]! =
      Vole.checkValue (Vole.batch (p.signatureConstraints owfIn owfOut)
          (p.zkBatch (p.ell + p.constraintCount owfIn owfOut) r)) 7
        (fun i => p.field.elem w.tag[i.1]! + p.field.elem w.val[i.1]! * p.field.elem delta)
        (p.field.elem delta) := by
  -- Entry by entry, by `elem_constraintValues`, after reindexing by the list's length.
  intro vs
  obtain ⟨hlen, hval⟩ := elem_constraintValues hp hv ht hb owfIn owfOut delta
  have key : ∀ (m : ℕ) (hm : vs.length = m),
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][0]! =
        ∑ k : Fin m, p.zkBatch m r k * p.field.elem (vs[k.1]'(by rw [hm]; exact k.2))[0]! := by
    rintro _ rfl
    rfl
  rw [key _ hlen, Vole.checkValue_batch]
  exact Finset.sum_congr rfl fun k _ => by rw [hval k]

/-- The output length of the hash `H_sep` the verifier calls. -/
def ParamSet.hashLen (p : ParamSet) : ℕ → ℕ
  | 0 => 3 * p.lambda / 8
  | 1 => 2 * (p.lambda / 8)
  | 4 => ivBytes
  | 8 => 2 * (p.lambda / 8)
  | 9 => 8 * (p.lambda / 8) + 8
  | 10 => 3 * (p.lambda / 8) + 8
  | 11 => p.lambda / 8
  | _ => 0

/-- FAEST verification with the hashes `H_sep` given as functions `hash sep`. -/
def ParamSet.verifyWith (p : ParamSet) (t : Crt.Tables) (hash : ℕ → ByteArray → ByteArray)
    (pk msg sig : ByteArray) : Bool := Id.run do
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
  let mu := hash 8 (owfIn ++ owfOut ++ msg)
  let iv := hash 4 (ivPre ++ mu)
  let some vr := p.voleReconstructWith (hash 0) (hash 1) t iv chall3 decom c cMult | return false
  let F := p.field
  let chall1 := hash 9 (mu ++ vr.h ++ c ++ cMult ++ ivPre)
  let qTilde := p.voleHash chall1 (vr.qRows ++ vr.qBar)
  let dHash := p.elemsBytes ((Array.range 4).map fun i =>
    qTilde[i]! ^^^ F.mul (p.elemAt uTilde i) vr.delta)
  let chall2 := hash 10 (chall1 ++ uTilde ++ dHash ++ d)
  let a0 := p.verifyOwf d vr.qRows vr.qBar vr.delta owfIn owfOut chall2 a1toi
  return hash 11 (chall2 ++ bytesOf a0 lb ++ a1toi ++ ctr) == chall3

/-- FAEST verification is `verifyWith` with the SHAKE hashes. -/
theorem verify_eq_verifyWith (p : ParamSet) (t : Crt.Tables) (pk msg sig : ByteArray) :
    verify p t pk msg sig =
      p.verifyWith t (fun sep x => p.hash x sep (p.hashLen sep)) pk msg sig :=
  rfl

/-- The fields of a signature, read at the layout's offsets. -/
structure SigFields where
  /-- The VOLE corrections `c`. -/
  c : ByteArray
  /-- The corrections `c_mult`. -/
  cMult : ByteArray
  /-- `ũ`. -/
  uTilde : ByteArray
  /-- The masked witness `d`. -/
  d : ByteArray
  /-- `ã_1, …, ã_6`. -/
  a1toi : ByteArray
  /-- The opening. -/
  decom : ByteArray
  /-- `chall_3`. -/
  chall3 : ByteArray
  /-- `iv_pre`. -/
  ivPre : ByteArray
  /-- The grinding counter. -/
  ctr : ByteArray

/-- The fields of the signature `sig`. -/
def ParamSet.sigFields (p : ParamSet) (sig : ByteArray) : SigFields :=
  ⟨sig.extract 0 p.offCMult, sig.extract p.offCMult p.offUTilde,
    sig.extract p.offUTilde p.offD, sig.extract p.offD p.offA1toi,
    sig.extract p.offA1toi p.offDecom, sig.extract p.offDecom p.offChall3,
    sig.extract p.offChall3 p.offIvPre, sig.extract p.offIvPre p.offCtr,
    sig.extract p.offCtr (p.offCtr + 4)⟩

/-- The one-way function's input in the public key. -/
def ParamSet.pkIn (p : ParamSet) (pk : ByteArray) : ByteArray := pk.extract 0 p.owfInputBytes

/-- The one-way function's output in the public key. -/
def ParamSet.pkOut (p : ParamSet) (pk : ByteArray) : ByteArray :=
  pk.extract p.owfInputBytes p.pkBytes

/-- `μ = H8(owf_in ‖ owf_out ‖ msg)`. -/
def ParamSet.verifierMu (p : ParamSet) (hash : ℕ → ByteArray → ByteArray) (pk msg : ByteArray) :
    ByteArray :=
  hash 8 (p.pkIn pk ++ p.pkOut pk ++ msg)

/-- `iv = H4(iv_pre ‖ μ)`. -/
def ParamSet.verifierIv (_p : ParamSet) (hash : ℕ → ByteArray → ByteArray) (mu : ByteArray)
    (s : SigFields) : ByteArray :=
  hash 4 (s.ivPre ++ mu)

/-- `chall_1 = H9(μ ‖ h ‖ c ‖ c_mult ‖ iv_pre)`. -/
def ParamSet.verifierChall1 (_p : ParamSet) (hash : ℕ → ByteArray → ByteArray) (mu h : ByteArray)
    (s : SigFields) : ByteArray :=
  hash 9 (mu ++ h ++ s.c ++ s.cMult ++ s.ivPre)

/-- The hashed keys' openings `ṽ` that the verifier recomputes: `q̃_i + ũ_i Δ`, as bytes. -/
def ParamSet.verifierDHash (p : ParamSet) (chall1 : ByteArray) (vr : VoleReconstruction)
    (uTilde : ByteArray) : ByteArray :=
  p.elemsBytes ((Array.range 4).map fun i =>
    (p.voleHash chall1 (vr.qRows ++ vr.qBar))[i]! ^^^ p.field.mul (p.elemAt uTilde i) vr.delta)

/-- `chall_2 = H10(chall_1 ‖ ũ ‖ ṽ ‖ d)`. -/
def ParamSet.verifierChall2 (p : ParamSet) (hash : ℕ → ByteArray → ByteArray) (chall1 : ByteArray)
    (vr : VoleReconstruction) (s : SigFields) : ByteArray :=
  hash 10 (chall1 ++ s.uTilde ++ p.verifierDHash chall1 vr s.uTilde ++ s.d)

/-- The verifier's `ã_0`. -/
def ParamSet.verifierA0 (p : ParamSet) (pk chall2 : ByteArray) (vr : VoleReconstruction)
    (s : SigFields) : ℕ :=
  p.verifyOwf s.d vr.qRows vr.qBar vr.delta (p.pkIn pk) (p.pkOut pk) chall2 s.a1toi

/-- **What the verifier checks**: the sizes, grinding, a reconstruction of the VOLE, and that
`chall_3` is the hash of the chained transcript. -/
theorem verifyWith_eq_true_iff (p : ParamSet) (t : Crt.Tables) (hash : ℕ → ByteArray → ByteArray)
    (pk msg sig : ByteArray) :
    p.verifyWith t hash pk msg sig = true ↔
      pk.size = p.pkBytes ∧ sig.size = p.sigBytes ∧ p.grindOk (p.sigFields sig).chall3 = true ∧
      ∃ vr, p.voleReconstructWith (hash 0) (hash 1) t
          (p.verifierIv hash (p.verifierMu hash pk msg) (p.sigFields sig))
          (p.sigFields sig).chall3 (p.sigFields sig).decom (p.sigFields sig).c
          (p.sigFields sig).cMult = some vr ∧
        hash 11 (p.verifierChall2 hash (p.verifierChall1 hash (p.verifierMu hash pk msg) vr.h
            (p.sigFields sig)) vr (p.sigFields sig) ++
          bytesOf (p.verifierA0 pk (p.verifierChall2 hash (p.verifierChall1 hash
            (p.verifierMu hash pk msg) vr.h (p.sigFields sig)) vr (p.sigFields sig)) vr
            (p.sigFields sig)) (p.lambda / 8) ++
          (p.sigFields sig).a1toi ++ (p.sigFields sig).ctr) = (p.sigFields sig).chall3 := by
  -- Unfold the verifier's early returns.
  simp only [ParamSet.verifyWith, Id.run, ParamSet.verifierChall2, ParamSet.verifierChall1,
    ParamSet.verifierDHash, ParamSet.verifierA0, ParamSet.verifierIv, ParamSet.verifierMu,
    ParamSet.pkIn, ParamSet.pkOut]
  split_ifs with h1 h2
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    simp only [false_iff, not_and]
    intro hpk hsig
    rcases h1 with h1 | h1 <;> contradiction
  · simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h2
    simp only [false_iff, not_and]
    intro _ _ h
    simp [ParamSet.sigFields, h2] at h
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at h2
    simp only [ParamSet.sigFields] at h2 ⊢
    simp only [h1.1, h1.2, h2, true_and]
    split
    · next vr heq =>
      simp only [heq, Option.some.injEq, exists_eq_left']
      exact beq_iff_eq
    · next heq =>
      refine iff_of_false (by simp) ?_
      rintro ⟨x, hx, -⟩
      exact heq x hx

/-- Every parameter set has a witness of whole bytes and a signature that ends with the
grinding counter. -/
theorem ell_mod_eight_and_offCtr : ∀ p ∈ allParamSets, p.ell % 8 = 0 ∧ p.offCtr + 4 = p.sigBytes := by
  decide

/-- `8 · (ℓ/8) = ℓ` for every parameter set. -/
theorem eight_mul_ell_div {p : ParamSet} (hp : p ∈ allParamSets) : 8 * (p.ell / 8) = p.ell := by
  have := (ell_mod_eight_and_offCtr p hp).1
  omega

/-- The masked witness `d` of a full-size signature has `ℓ/8` bytes. -/
theorem size_sigFields_d {p : ParamSet} (hp : p ∈ allParamSets) {sig : ByteArray}
    (hs : sig.size = p.sigBytes) : (p.sigFields sig).d.size = p.ell / 8 := by
  have h := (ell_mod_eight_and_offCtr p hp).2
  simp only [ParamSet.sigFields, ByteArray.size_extract, hs]
  simp only [ParamSet.offCtr, ParamSet.offIvPre, ParamSet.offChall3, ParamSet.offDecom,
    ParamSet.offA1toi] at h ⊢
  omega

/-- The response's shape: lifted rows, and masks that are sums of two table products. -/
theorem voleResponse_eq (p : ParamSet) (t : Crt.Tables) (iv chall3 : ByteArray)
    (seeds : Array ByteArray) (c cMult : ByteArray) :
    ∃ rt gates : Array ℕ, p.voleResponse t iv chall3 seeds c cMult =
      (p.liftColumns t (columnsOf (p.verifierRows iv seeds (p.decodeChallenge chall3) c) p.ellHat),
        (Array.range nMaskCount).map fun m =>
          matMulTbl t.wTree rt[m]! p.lambda ^^^ matMulTbl t.wGate gates[m]! p.lambda) := by
  unfold ParamSet.voleResponse
  exact ⟨_, _, rfl⟩

/-- A reconstruction's rows and masks: `ℓ` rows and ten masks, all below `2^λ`. -/
theorem voleReconstructWith_shape {p : ParamSet} {hash0 hash1 : ByteArray → ByteArray}
    {t : Crt.Tables} {iv chall3 decom c cMult : ByteArray} {r : VoleReconstruction}
    (hr : p.voleReconstructWith hash0 hash1 t iv chall3 decom c cMult = some r) :
    r.qRows.size = p.ell ∧ r.qBar.size = nMaskCount ∧
      (∀ i : ℕ, (r.qRows ++ r.qBar)[i]! < 2 ^ p.lambda) ∧ r.delta < 2 ^ p.lambda := by
  obtain ⟨seeds, -, hd, hresp⟩ := voleReconstructWith_eq_some hr
  obtain ⟨rt, gates, he⟩ := voleResponse_eq p t iv chall3 seeds c cMult
  have h := hresp seeds fun _ _ _ _ _ => rfl
  rw [he, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hcols := (columnsOf_spec (p.verifierRows iv seeds (p.decodeChallenge chall3) c) p.ellHat).1
  have hpos : (0 : ℕ) < 2 ^ p.lambda := Nat.two_pow_pos _
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · rw [h1, ParamSet.liftColumns, Array.size_map, Array.size_extract, hcols]
    unfold ParamSet.ellHat; omega
  · rw [h2]; simp
  · rw [h1, h2, getElem!_append_eq]
    split_ifs
    · rw [ParamSet.liftColumns, getElem!_map_eq]
      split
      · exact lt_of_lt_of_le (matMulTbl_lt _ _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      · exact hpos
    · rw [getElem!_map_range_eq]
      split
      · exact Nat.xor_lt_two_pow (matMulTbl_lt _ _ _) (matMulTbl_lt _ _ _)
      · exact hpos
  · rw [hd]; exact matMulTbl_lt _ _ _

/-- Element `i` of the bytes of field elements below `2^λ` is element `i`. -/
theorem elemAt_elemsBytes {p : ParamSet} (hp : p ∈ allParamSets) (xs : Array ℕ) {i : ℕ}
    (hi : i < xs.size) (hx : xs[i] < 2 ^ p.lambda) : p.elemAt (p.elemsBytes xs) i = xs[i] := by
  -- Element `i` is block `i` of the concatenation, the `λ/8` bytes of `x_i`.
  have hl := eight_mul_lambda_div hp
  have hblk : (p.elemsBytes xs).extract (p.lambda / 8 * i) (p.lambda / 8 * (i + 1)) =
      bytesOf xs[i] (p.lambda / 8) := by
    have hf : p.elemsBytes xs = (xs.toList.map fun x => bytesOf x (p.lambda / 8)).foldl (· ++ ·)
        ByteArray.empty := by
      rw [List.foldl_map, Array.foldl_toList]; rfl
    rw [hf, Kat.Bytes.extract_foldl_append_block]
    · rw [List.getElem_map, Array.getElem_toList]
    · intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨x, -, rfl⟩ := hb
      exact size_toLE _ _
    · simpa using hi
  rw [ParamSet.elemAt, mul_comm i, mul_comm (i + 1), hblk, bitsOf, bytesOf,
    ofLE_toLE (by rwa [hl])]

/-- The VOLE hash of values below `2^λ` is below `2^λ`. -/
theorem voleHash_lt {p : ParamSet} (hp : p ∈ allParamSets) (sd : ByteArray) (xs : Array ℕ)
    (hxs : ∀ i : ℕ, xs[i]! < 2 ^ p.lambda) (r : ℕ) : (p.voleHash sd xs)[r]! < 2 ^ p.lambda := by
  -- Products, Horner lanes and inputs are all below `2^λ`.
  have hF := field_wellFormed hp
  have hb := field_bits p
  rw [voleHash_eq, getElem!_map_range_eq]
  split
  · refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ?_ ?_) (hxs _)
    · rw [← hb]; exact p.field.mul_lt hF _ _
    · rw [← hb]; exact BinaryField.hornerFold_lt _ hF _ _ _ (by rw [hb]; exact hxs) _ _
  · exact Nat.two_pow_pos _


/-- The keys the verifier reconstructs: the rows `Q_row` for the witness bits, then the ten
masks (six for QuickSilver, four for the VOLE hash), read in the field. -/
noncomputable def ParamSet.keyVector (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (qRows qBar : Array ℕ) : Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus :=
  fun i => p.field.elem (qRows ++ qBar)[i.1]!

/-- The correction `δ`: the masked witness `d` on the witness bits, zero on the masks. -/
noncomputable def ParamSet.correction (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (d : ByteArray) : Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus :=
  fun i => p.field.elem ((Wires.ofBytes d).val.extract 0 p.ell)[i.1]!

/-- The four field elements of a hash value `ũ` or `ṽ`. -/
noncomputable def ParamSet.hashValues (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (b : ByteArray) : Fin 4 → AdjoinRoot p.field.modulus :=
  fun r => p.field.elem (p.elemAt b r)

/-- QuickSilver's coefficients `ã_0, …, ã_6`. -/
noncomputable def ParamSet.checkCoefficients (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (a0 : ℕ) (a1toi : ByteArray) : Fin 7 → AdjoinRoot p.field.modulus :=
  Fin.cons (p.field.elem a0) fun i => p.field.elem (p.elemAt a1toi i)

/-- The constraints on the keys: `signatureConstraints` on the witness bits. -/
noncomputable def ParamSet.transcriptConstraints (p : ParamSet)
    [Fact (Irreducible p.field.modulus)] (owfIn owfOut : ByteArray) :
    Fin (p.ell + p.constraintCount owfIn owfOut) →
      MvPolynomial (Fin (p.ell + 6 + 4)) (AdjoinRoot p.field.modulus) :=
  fun j => MvPolynomial.rename (Fin.castLE (by omega)) (p.signatureConstraints owfIn owfOut j)

/-- The constraints on the keys have degree at most seven. -/
theorem totalDegree_transcriptConstraints_le (hp : p ∈ allParamSets) (owfIn owfOut : ByteArray)
    (j : Fin (p.ell + p.constraintCount owfIn owfOut)) :
    (p.transcriptConstraints owfIn owfOut j).totalDegree ≤ 7 := by
  -- Renaming keeps the degree; bit constraints have degree two, the circuit's two or seven.
  refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [ParamSet.signatureConstraints, Fin.append_left]
    unfold ParamSet.bitPoly
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : (MvPolynomial.X i : MvPolynomial (Fin p.ell)
        (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 := by simp
    have h1 : (1 : MvPolynomial (Fin p.ell) (AdjoinRoot p.field.modulus)).totalDegree ≤ 1 := by
      simp
    have := add_le_add hx ((MvPolynomial.totalDegree_add _ _).trans (max_le hx h1))
    omega
  · simp only [ParamSet.signatureConstraints, Fin.append_right]
    exact ParamSet.totalDegree_constraintPolys_le hp owfIn owfOut k

/-- QuickSilver's six masks: mask `j` is key `ℓ + j`. -/
noncomputable def ParamSet.transcriptMasks (p : ParamSet) [Fact (Irreducible p.field.modulus)] :
    Fin 6 → Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus :=
  fun j i => if i.1 = p.ell + j.1 then 1 else 0

/-- The key `Δ` of the challenge `chall_3`: `W_CRT · Δ'` read in the field. -/
noncomputable def ParamSet.challengeKeyOf (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (t : Crt.Tables) (chall3 : ByteArray) : AdjoinRoot p.field.modulus :=
  p.field.elem (p.challengeDelta t chall3)

/-- **A reconstruction is an accepting transcript at `chall_3`.** For any hashes, a
reconstruction `vr` of the VOLE at `chall_3`, read as the keys `keyVector`, passes
`Assay.Vole.ResponseAccepts` at `chall_3` (with `Δ = challengeKeyOf t chall_3`) for the
constraints `transcriptConstraints`, the VOLE hash under `chall_1`, the ZK hash's batching
under `chall_2`, QuickSilver's six masks, the correction `d`, the prover's `ũ`, the `ṽ` the
verifier recomputes and the coefficients `ã_0` (recomputed) and `ã_1, …, ã_6`. -/
theorem responseAccepts_of_voleReconstructWith (hp : p ∈ allParamSets)
    {hash0 hash1 : ByteArray → ByteArray} {t : Crt.Tables}
    {iv chall3 decom c cMult : ByteArray} {vr : VoleReconstruction}
    (hvr : p.voleReconstructWith hash0 hash1 t iv chall3 decom c cMult = some vr)
    (owfIn owfOut uTilde d a1toi chall1 : ByteArray) (r : p.ChallengeRest)
    (hd : d.size = p.ell / 8) :
    Vole.ResponseAccepts (d := 7) (p.transcriptConstraints owfIn owfOut)
      (Vole.polyHash (fun q : Fin 4 → AdjoinRoot p.field.modulus => q) (p.voleHashKey chall1))
      (p.zkBatch _ r) p.transcriptMasks (fun _ => some (p.keyVector vr.qRows vr.qBar))
      (p.hashValues uTilde) (p.hashValues (p.verifierDHash chall1 vr uTilde)) (p.correction d)
      (p.checkCoefficients (p.verifyOwf d vr.qRows vr.qBar vr.delta owfIn owfOut r.1 a1toi) a1toi)
      (p.challengeKeyOf t) chall3 := by
  have hF := field_wellFormed hp
  obtain ⟨hrows, hbar, hlt, hdlt⟩ := voleReconstructWith_shape hvr
  have hkey : p.challengeKeyOf t chall3 = p.field.elem vr.delta := by
    rw [ParamSet.challengeKeyOf, voleReconstructWith_delta hvr]
  refine ⟨_, rfl, ?_, ?_⟩
  · -- The hash check: `ṽ` is `q̃ + ũ Δ` by construction.
    funext k
    have hsz : (vr.qRows ++ vr.qBar).size = p.ell + 6 + 4 := by
      simp [hrows, hbar, nMaskCount]
    have hh := elem_voleHash hp chall1 (N := p.ell + 6) (by omega) hsz k
    have hqt := voleHash_lt hp chall1 _ hlt k
    have hys : ((Array.range 4).map fun i => (p.voleHash chall1 (vr.qRows ++ vr.qBar))[i]! ^^^
        p.field.mul (p.elemAt uTilde i) vr.delta)[k.1]'(by simp) =
        (p.voleHash chall1 (vr.qRows ++ vr.qBar))[k.1]! ^^^
          p.field.mul (p.elemAt uTilde k) vr.delta := by simp
    have hmul : p.field.mul (p.elemAt uTilde k) vr.delta < 2 ^ p.lambda := by
      rw [← field_bits p]; exact p.field.mul_lt hF _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ParamSet.hashValues,
      ParamSet.verifierDHash, hkey]
    rw [elemAt_elemsBytes hp _ (by simp) (by rw [hys]; exact Nat.xor_lt_two_pow hqt hmul), hys,
      BinaryField.elem_xor, BinaryField.elem_mul _ hF, hh,
      mul_comm (p.field.elem vr.delta)]
    generalize p.field.elem (p.elemAt uTilde ↑k) * p.field.elem vr.delta = z
    rw [add_assoc _ z z, adjoinRoot_add_self z, add_zero]
    rfl
  · -- QuickSilver: the verifier's check value, through `elem_verifyOwf_eq_iff`.
    rw [hkey]
    set w := p.verifierWires d vr.qRows with hw
    have hv : w.val.size = p.ell := by
      simp [hw, ParamSet.verifierWires, Wires.ofBytes, Wires.const, hd, eight_mul_ell_div hp]
    have ht : w.tag.size = p.ell := by simp [hw, ParamSet.verifierWires, hrows]
    have hb : ∀ i : ℕ, w.val[i]! ≤ 1 := by
      intro i
      simp only [hw, ParamSet.verifierWires, Wires.ofBytes, Wires.const, getElem!_extract_eq,
        getElem!_map_range_eq]
      split_ifs
      · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      all_goals simp
    have hsum := sum_zkBatch_constraintValues hp hv ht hb owfIn owfOut vr.delta r
    have hqs := (elem_verifyOwf_eq_iff hp r d vr.qRows vr.qBar vr.delta owfIn owfOut a1toi
      (p.field.elem (p.verifyOwf d vr.qRows vr.qBar vr.delta owfIn owfOut r.1 a1toi))).mp rfl
    simp only at hsum hqs
    rw [hsum] at hqs
    have h1 : Vole.checkValue (Vole.batch (p.transcriptConstraints owfIn owfOut)
          (p.zkBatch (p.ell + p.constraintCount owfIn owfOut) r)) 7
          (fun i => p.keyVector vr.qRows vr.qBar i + p.correction d i * p.field.elem vr.delta)
          (p.field.elem vr.delta) =
        Vole.checkValue (Vole.batch (p.signatureConstraints owfIn owfOut)
          (p.zkBatch (p.ell + p.constraintCount owfIn owfOut) r)) 7
          (fun i => p.field.elem w.tag[i.1]! + p.field.elem w.val[i.1]! * p.field.elem vr.delta)
          (p.field.elem vr.delta) := by
      rw [Vole.checkValue_batch, Vole.checkValue_batch]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hQ : (fun i => p.keyVector vr.qRows vr.qBar i + p.correction d i *
          p.field.elem vr.delta) ∘ Fin.castLE (by omega) =
          fun i : Fin p.ell => p.field.elem w.tag[i.1]! + p.field.elem w.val[i.1]! *
            p.field.elem vr.delta := by
        funext i
        have hi := i.2
        simp only [Function.comp, ParamSet.keyVector, ParamSet.correction, Fin.val_castLE, hw,
          ParamSet.verifierWires, getElem!_append_eq, hrows, hi, ite_true, getElem!_extract_eq,
          zero_add]
      rw [ParamSet.transcriptConstraints, Vole.checkValue_rename, hQ]
    have h2 : ∑ j : Fin (7 - 1), Vole.hashF p.transcriptMasks
          (fun i => p.keyVector vr.qRows vr.qBar i + p.correction d i * p.field.elem vr.delta) j *
            p.field.elem vr.delta ^ (j : ℕ) =
        ∑ i ∈ Finset.range 6, p.field.elem vr.qBar[i]! * p.field.elem vr.delta ^ i := by
      have hm : ∀ j : Fin 6, Vole.hashF p.transcriptMasks
          (fun i => p.keyVector vr.qRows vr.qBar i + p.correction d i * p.field.elem vr.delta) j =
          p.field.elem vr.qBar[j.1]! := by
        intro j
        rw [Vole.hashF, Finset.sum_eq_single ⟨p.ell + j.1, by omega⟩]
        · simp only [ParamSet.transcriptMasks, ite_true, one_mul, ParamSet.keyVector,
            ParamSet.correction, getElem!_append_eq, hrows, getElem!_extract_eq]
          simp [BinaryField.elem_zero]
        · intro i _ hi
          simp only [ParamSet.transcriptMasks]
          split_ifs with h
          · exact absurd (Fin.ext h) hi
          · rw [zero_mul]
        · simp
      simp only [hm]
      exact Fin.sum_univ_eq_sum_range (fun i => p.field.elem vr.qBar[i]! *
        p.field.elem vr.delta ^ i) 6
    have h3 : ∑ j : Fin 7, p.checkCoefficients
          (p.verifyOwf d vr.qRows vr.qBar vr.delta owfIn owfOut r.1 a1toi) a1toi j *
            p.field.elem vr.delta ^ (j : ℕ) =
        p.field.elem (p.verifyOwf d vr.qRows vr.qBar vr.delta owfIn owfOut r.1 a1toi) +
          ∑ i ∈ Finset.range 6, p.field.elem (p.elemAt a1toi i) * p.field.elem vr.delta ^ (i + 1) := by
      rw [Fin.sum_univ_succ]
      simp only [ParamSet.checkCoefficients, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
        mul_one, Fin.val_succ]
      congr 1
    rw [h1, h2, h3]
    exact hqs

/-- The challenge `chall_3` of a full-size signature has `λ/8` bytes. -/
theorem size_sigFields_chall3 {p : ParamSet} (hp : p ∈ allParamSets) {sig : ByteArray}
    (hs : sig.size = p.sigBytes) : (p.sigFields sig).chall3.size = p.lambda / 8 := by
  have h := (ell_mod_eight_and_offCtr p hp).2
  simp only [ParamSet.sigFields, ByteArray.size_extract, hs]
  simp only [ParamSet.offCtr, ParamSet.offIvPre] at h ⊢
  omega

/-- **An accepted signature is an accepting transcript of the VOLE-in-the-head proof.** If FAEST's
verifier, with any hashes (`H10` of the right output size), accepts `sig` on `msg` under `pk`,
then the VOLE reconstructs at `chall_3`, `chall_3` is grinding-valid and is the hash `H11` of the
chained transcript, and the reconstruction passes `Assay.Vole.ResponseAccepts` at the raw
challenge `chall_3` with the key map `rawKey`: the constraints `transcriptConstraints` (the
witness's bit constraints and the AES circuit of `pk`), the VOLE hash keyed by
`chall_1 = H9(…)`, the ZK hash's batching keyed by `chall_2 = H10(…)`, QuickSilver's six masks,
`d` as the correction and the signature's `ũ`, `ã_1, …, ã_6` with the recomputed `ṽ`, `ã_0`. -/
theorem verifyWith_accepts (hp : p ∈ allParamSets) {t : Crt.Tables} (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) {hash : ℕ → ByteArray → ByteArray}
    (hsize : ∀ x, (hash 10 x).size = 3 * (p.lambda / 8) + 8) {pk msg sig : ByteArray}
    (h : p.verifyWith t hash pk msg sig = true) :
    ∃ (hs : (p.sigFields sig).chall3.size = p.lambda / 8) (vr : VoleReconstruction),
      p.grindOk (p.sigFields sig).chall3 = true ∧
      p.voleReconstructWith (hash 0) (hash 1) t
          (p.verifierIv hash (p.verifierMu hash pk msg) (p.sigFields sig))
          (p.sigFields sig).chall3 (p.sigFields sig).decom (p.sigFields sig).c
          (p.sigFields sig).cMult = some vr ∧
      let chall1 := p.verifierChall1 hash (p.verifierMu hash pk msg) vr.h (p.sigFields sig)
      let chall2 := p.verifierChall2 hash chall1 vr (p.sigFields sig)
      let a0 := p.verifierA0 pk chall2 vr (p.sigFields sig)
      hash 11 (chall2 ++ bytesOf a0 (p.lambda / 8) ++ (p.sigFields sig).a1toi ++
          (p.sigFields sig).ctr) = (p.sigFields sig).chall3 ∧
      Vole.ResponseAccepts (d := 7) (p.transcriptConstraints (p.pkIn pk) (p.pkOut pk))
        (Vole.polyHash (fun q : Fin 4 → AdjoinRoot p.field.modulus => q) (p.voleHashKey chall1))
        (p.zkBatch _ ⟨chall2, hsize _⟩) p.transcriptMasks
        (fun _ => some (p.keyVector vr.qRows vr.qBar)) (p.hashValues (p.sigFields sig).uTilde)
        (p.hashValues (p.verifierDHash chall1 vr (p.sigFields sig).uTilde))
        (p.correction (p.sigFields sig).d) (p.checkCoefficients a0 (p.sigFields sig).a1toi)
        (p.rawKey hp t) ⟨(p.sigFields sig).chall3, hs⟩ := by
  -- The verifier's checks, then the reconstruction's transcript, at `Δ = rawKey chall_3`.
  obtain ⟨-, hsig, hgrind, vr, hvr, hchain⟩ := (verifyWith_eq_true_iff p t hash pk msg sig).1 h
  have hs := size_sigFields_chall3 hp hsig
  refine ⟨hs, vr, hgrind, hvr, hchain, ?_⟩
  have hacc := responseAccepts_of_voleReconstructWith hp hvr (p.pkIn pk) (p.pkOut pk)
    (p.sigFields sig).uTilde (p.sigFields sig).d (p.sigFields sig).a1toi
    (p.verifierChall1 hash (p.verifierMu hash pk msg) vr.h (p.sigFields sig))
    ⟨p.verifierChall2 hash (p.verifierChall1 hash (p.verifierMu hash pk msg) vr.h
      (p.sigFields sig)) vr (p.sigFields sig), hsize _⟩ (size_sigFields_d hp hsig)
  have hk : p.rawKey hp t ⟨(p.sigFields sig).chall3, hs⟩ =
      p.challengeKeyOf t (p.sigFields sig).chall3 := by
    rw [rawKey_eq_deltaKey hp htab hcrt ⟨(p.sigFields sig).chall3, hs⟩ hgrind]
    rfl
  obtain ⟨q, hq, h1, h2⟩ := hacc
  exact ⟨q, hq, by rw [hk]; exact h1, by rw [hk]; exact h2⟩

end FAEST
