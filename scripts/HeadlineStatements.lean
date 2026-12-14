import FAEST

/-!
# Headline statement freeze

Each `example` restates a headline theorem of `FAEST` and proves it by the theorem itself.
If a pull request changes what a headline theorem claims, this file stops compiling, and the
edit to it is where reviewers see the change of claim. CI runs
`lake env lean scripts/HeadlineStatements.lean`. List each theorem of `docs/API_SURFACE.md`
here as it is proved.
-/

namespace FAEST

/-! ## Parameters -/

example :
    allParamSets.map (fun p => (p.ell, p.nLeafCom)) = table32.map fun t => (t.1, t.2.1) :=
  ell_eq_table

example :
    allParamSets.map (fun p => (p.pkBytes, p.sigBytes)) = table32.map (fun t => t.2.2) ∧
      ∀ p ∈ allParamSets, p.sigBits % 8 = 0 :=
  sizes_eq_table

example :
    allParamSets.map (fun p => (p.ell, p.lke, p.lenc, p.owfInputBytes, p.owfOutputBytes,
      p.pkBytes, p.skBytes, p.sigBytes)) = referenceSizes :=
  owf_eq_reference

example :
    allParamSets.map ParamSet.constraints =
      [1121, 1121, 1985, 1985, 2537, 2537, 721, 721, 1297, 1297, 2017, 2017] :=
  constraints_eq_table

/-! ## The one-way function and key generation -/

example (p : ParamSet) (hp : p ∈ allParamSets) (key input : ByteArray)
    (hkey : key.size = p.lambda / 8) :
    (owf p key input).size = p.owfOutputBytes :=
  size_owf p hp key input hkey

example {σ : Type} (draw : σ → Nat → ByteArray × σ) (n fuel : Nat) (s : σ) (key : ByteArray)
    (s' : σ) (h : drawKey draw n fuel s = some (key, s')) :
    keyAccepted key = true :=
  keyAccepted_drawKey draw n fuel s key s' h

example (p : ParamSet) (hp : p ∈ allParamSets) (key input : ByteArray)
    (hkey : key.size = p.lambda / 8) (hinput : input.size = p.owfInputBytes) :
    (keysOf p key input).1.size = p.pkBytes ∧ (keysOf p key input).2.size = p.skBytes :=
  size_keysOf p hp key input hkey hinput

/-! ## The CRT multiplication tables -/

example : ∀ p ∈ allParamSets, (Crt.tableSpecOf p).isSome :=
  Crt.tableSpecOf_isSome

example : ∀ s ∈ Crt.tableSpecs,
    ((Crt.treeSpec s.lam s.tau s.wgrind).map fun (d, c) => d * c).sum = s.lam - s.wgrind ∧
      ((Crt.treeSpec s.lam s.tau s.wgrind).map (·.2)).sum = s.tau :=
  Crt.treeSpec_covers

/-! ## The fields -/

example (p : ParamSet) (hp : p ∈ allParamSets) : Irreducible p.field.modulus :=
  irreducible_field hp

example (p : ParamSet) (hp : p ∈ allParamSets) :
    letI := Fact.mk (irreducible_field hp)
    Nonempty (AdjoinRoot p.field.modulus ≃ₐ[ZMod 2] GaloisField 2 p.lambda) :=
  nonempty_algEquiv_galoisField hp

example (p : ParamSet) (hp : p ∈ allParamSets) :
    Polynomial.aeval (p.field.elem p.betaRoot) Assay.BinaryField.field8.modulus = 0 :=
  aeval_betaRoot hp

example (p : ParamSet) (hp : p ∈ allParamSets) (b : Nat) (hb : b < 256) :
    p.field.elem (p.byteCombineBits b) = byteEmbedding hp (Assay.BinaryField.field8.elem b) :=
  elem_byteCombineBits hp hb

example (p : ParamSet) (hp : p ∈ allParamSets) (a b : Nat) (ha : a < 256) (hb : b < 256)
    (h : p.byteCombineBits a = p.byteCombineBits b) : a = b :=
  byteCombineBits_injective hp ha hb h

example (p : ParamSet) (hp : p ∈ allParamSets) (a b : Nat) (ha : a < 256) (hb : b < 256) :
    p.field.elem (p.byteCombineBits (Assay.BinaryField.field8.mulBits a b)) =
      p.field.elem (p.byteCombineBits a) * p.field.elem (p.byteCombineBits b) :=
  elem_byteCombineBits_mul hp ha hb

example (p : ParamSet) (hp : p ∈ allParamSets) (b : Nat) (hb : b < 256) :
    p.field.elem (p.byteCombineSq (byteBits b)) = p.field.elem (p.byteCombineBits b) ^ 2 :=
  elem_byteCombineSq hp hb

end FAEST
