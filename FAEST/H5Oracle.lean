/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.GgmSigner
public import Assay.RandomOracle.TableOracle

/-!
# The gate hash `H5` as a random oracle

The prover hashes, for each gate `e`, the two points `L_e` and `L_e ⊕ u'` with
`H5(iv, e, ·)`; the verifier hashes its key `K_e`, one of the two. `H5`'s inputs have
`16 + 4 + λ/8` bytes (`ParamSet.H5In`) and its outputs two (`H5Out`). In the random-oracle model
`H5` is a uniform table `g : H5In → H5Out` (`hash5Of g` as the function the scheme evaluates),
and the adversary asks it through the oracle `ParamSet.h5Spec`.

The prover's second point is `O_e = K_e ⊕ u'`, where the first `λ` bits `u'` of its `u` are the
key's bits masked by the published `d`. `keyEncoding` places a derivation input `x` at `x ⊕ key`
in its last `λ/8` bytes, a secret encoding in VCVio's sense: the signer reads `O_e` as the
derivation at `O_e ⊕ key`, which does not depend on the key once `u'` is written as `d' ⊕ key`.

## Main definitions

* `FAEST.ParamSet.H5In`, `FAEST.H5Out`, `FAEST.ParamSet.h5Spec`, `FAEST.ParamSet.hash5Of`.
* `FAEST.ParamSet.keyEncoding` — the secret encoding of `H5`'s inputs by the key.
* `FAEST.ParamSet.gateQueries` — the prover's gate hashes as queries of the derivation world.

## Main statements

* `FAEST.ParamSet.gateHashWith_hash5Of` — `hash5Of g` at a gate point is `g` there.
* `FAEST.ParamSet.simulateQ_gateQueries` — against a table, the queries are `gateValues`.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Crt Assay.RandomOracle

variable (p : ParamSet)

/-- The inputs of `H5`: `iv ‖ e ‖ L`, `16 + 4 + λ/8` bytes. -/
abbrev ParamSet.H5In : Type := {b : ByteArray // b.size = ivBytes + 4 + p.lambda / 8}

/-- The outputs of `H5`: two bytes. -/
abbrev H5Out : Type := {b : ByteArray // b.size = 2}

/-- `H5` as a random oracle on its inputs. -/
abbrev ParamSet.h5Spec : OracleSpec p.H5In := p.H5In →ₒ H5Out

/-- Uniform tables for `H5`. -/
noncomputable instance ParamSet.sampleableH5Table : SampleableType (p.H5In → H5Out) :=
  SampleableType.ofFintype _

/-- The function the scheme evaluates for a table `g` of `H5`: `g` on inputs of `H5`'s length,
the empty string elsewhere. -/
def ParamSet.hash5Of (g : p.H5In → H5Out) (b : ByteArray) : ByteArray :=
  if h : b.size = ivBytes + 4 + p.lambda / 8 then (g ⟨b, h⟩).1 else ByteArray.empty

/-- The input `iv ‖ e ‖ L` of the gate hash. -/
def ParamSet.h5Point (iv : ByteArray) (e l : ℕ) : ByteArray :=
  iv ++ u32le e ++ bytesOf l (p.lambda / 8)

/-- A gate point at an IV of 16 bytes is an input of `H5`. -/
theorem ParamSet.size_h5Point {iv : ByteArray} (hiv : iv.size = ivBytes) (e l : ℕ) :
    (p.h5Point iv e l).size = ivBytes + 4 + p.lambda / 8 := by
  simp [ParamSet.h5Point, ByteArray.size_append, hiv, size_u32le, bytesOf, Assay.size_toLE]

/-- **`hash5Of g` at a gate point is `g` there.** -/
theorem ParamSet.gateHashWith_hash5Of (g : p.H5In → H5Out) {iv : ByteArray}
    (hiv : iv.size = ivBytes) (e l : ℕ) :
    p.gateHashWith (p.hash5Of g) iv e l = bitsOf (g ⟨p.h5Point iv e l, p.size_h5Point hiv e l⟩).1 := by
  have h := p.size_h5Point hiv e l
  simp only [ParamSet.h5Point] at h
  simp only [ParamSet.gateHashWith, ParamSet.hash5Of, h, ↓reduceDIte]
  rfl

/-- The input `b` of `H5` with its last `λ/8` bytes masked by the secret `sec` (reduced below
`2^λ`). -/
def ParamSet.maskTail (sec : ℕ) (b : ByteArray) : ByteArray :=
  b.extract 0 (ivBytes + 4) ++
    bytesOf (bitsOf (b.extract (ivBytes + 4) b.size) ^^^ sec % 2 ^ (8 * (p.lambda / 8)))
      (p.lambda / 8)

/-- Masking keeps the length of `H5`'s inputs. -/
theorem ParamSet.size_maskTail (sec : ℕ) {b : ByteArray}
    (hb : b.size = ivBytes + 4 + p.lambda / 8) :
    (p.maskTail sec b).size = ivBytes + 4 + p.lambda / 8 := by
  simp only [ParamSet.maskTail, ByteArray.size_append, ByteArray.size_extract, hb, bytesOf,
    Assay.size_toLE]
  omega

/-- **Masking twice by the same secret is the identity** on `H5`'s inputs. -/
theorem ParamSet.maskTail_maskTail (sec : ℕ) {b : ByteArray}
    (hb : b.size = ivBytes + 4 + p.lambda / 8) : p.maskTail sec (p.maskTail sec b) = b := by
  -- Strategy: the prefix is kept; the tail is `x ↦ x ⊕ s` on numbers below `2^λ`, an involution.
  have hpre : (b.extract 0 (ivBytes + 4)).size = ivBytes + 4 := by
    simp only [ByteArray.size_extract, hb]; omega
  have hs : sec % 2 ^ (8 * (p.lambda / 8)) < 2 ^ (8 * (p.lambda / 8)) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have htail : Assay.ofLE (b.extract (ivBytes + 4) b.size) < 2 ^ (8 * (p.lambda / 8)) := by
    have := Assay.ofLE_lt (b.extract (ivBytes + 4) b.size)
    simpa only [ByteArray.size_extract, hb, Nat.add_sub_cancel_left, Nat.min_self] using this
  have hx := Nat.xor_lt_two_pow htail hs
  unfold ParamSet.maskTail
  rw [ByteArray.extract_append_eq_left hpre.symm]
  have hsz : (p.maskTail sec b).size = b.size := by rw [p.size_maskTail sec hb, hb]
  simp only [ParamSet.maskTail] at hsz
  rw [hsz, ByteArray.extract_append_eq_right hpre.symm (by
    simp only [ByteArray.size_append, hpre, bytesOf, Assay.size_toLE] at hsz ⊢; omega)]
  simp only [bitsOf, bytesOf]
  rw [Assay.ofLE_toLE hx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have htl : (b.extract (ivBytes + 4) b.size).size = p.lambda / 8 := by
    simp only [ByteArray.size_extract, hb]; omega
  conv_lhs => rw [← htl, Assay.toLE_ofLE]
  rw [ByteArray.extract_append_extract]
  simp only [Nat.zero_le, Nat.min_eq_left]
  rw [Nat.max_eq_right (by omega), ByteArray.extract_zero_size]

/-- **The key's secret encoding of `H5`'s inputs**: a derivation input `x` is read at `x` with
its last `λ/8` bytes masked by the key. -/
def ParamSet.keyEncoding : SecretEncoding p.h5Spec ℕ p.H5In H5Out where
  enc sec x := ⟨p.maskTail sec x.1, p.size_maskTail sec x.2⟩
  range_eq _ _ := rfl
  injective sec x y h := by
    have h' := congrArg (fun z : p.H5In => p.maskTail sec z.1) h
    simp only [p.maskTail_maskTail sec x.2, p.maskTail_maskTail sec y.2] at h'
    exact Subtype.ext h'

/-- The world of the signer's `H5` queries: uniform sampling, `H5`, and derivations. -/
abbrev ParamSet.h5World : OracleSpec ((ℕ ⊕ p.H5In) ⊕ p.H5In) :=
  p.h5Spec.withDerivations p.H5In H5Out

/-- The verifier's key `K_e` of gate `e` as the prover sees it: `L_e`, or `L_e ⊕ u'` when the
challenge bits that `G_e` selects have odd parity. -/
def ParamSet.gateKey (t : Crt.Tables) (chall3 : ByteArray) (sv : Array ℕ × Array ℕ) (e : ℕ) : ℕ :=
  if parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) then
    p.gateLeft t sv.2 e ^^^ p.uLam sv
  else p.gateLeft t sv.2 e

/-- **The prover's gate hashes as queries**: for each gate, `H5` at the verifier's key `K_e`, and
the other point `O_e = K_e ⊕ u'` as the derivation at `O_e` masked by `sec`; read back in the
order of `gateValues`. At an IV of another length every hash is empty, as `hash5Of` gives. -/
def ParamSet.gateQueries (t : Crt.Tables) (sec : ℕ) (iv chall3 : ByteArray)
    (sv : Array ℕ × Array ℕ) : OracleComp p.h5World (Array (ℕ × ℕ)) :=
  if hiv : iv.size = ivBytes then
    List.toArray <$> (List.range p.nMult).mapM fun e => do
      let par := parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind))
      let k := p.gateKey t chall3 sv e
      let hK ← p.h5World.query (.inl (.inr ⟨p.h5Point iv e k, p.size_h5Point hiv e k⟩))
      let hO ← p.h5World.query (.inr ⟨p.maskTail sec (p.h5Point iv e (k ^^^ p.uLam sv)),
        p.size_maskTail sec (p.size_h5Point hiv e _)⟩)
      pure (if par then (bitsOf hO.1, bitsOf hK.1) else (bitsOf hK.1, bitsOf hO.1))
  else pure (p.gateValues (fun _ => ByteArray.empty) t iv sv)

/-- One gate's two queries, against a table with the derivations read at their encodings, are
the gate's two hashes `hash5Of g` at `L_e` and `L_e ⊕ u'`. -/
theorem ParamSet.simulateQ_gateQuery (t : Crt.Tables) (sec : ℕ) (g : p.H5In → H5Out)
    {iv : ByteArray} (hiv : iv.size = ivBytes) (chall3 : ByteArray) (sv : Array ℕ × Array ℕ)
    (e : ℕ) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
        (simulateQ (p.keyEncoding.deriveImpl sec) (do
          let hK ← p.h5World.query (.inl (.inr ⟨p.h5Point iv e (p.gateKey t chall3 sv e),
            p.size_h5Point hiv e _⟩))
          let hO ← p.h5World.query (.inr ⟨p.maskTail sec (p.h5Point iv e
            (p.gateKey t chall3 sv e ^^^ p.uLam sv)), p.size_maskTail sec (p.size_h5Point hiv e _)⟩)
          pure (if parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) then
            (bitsOf hO.1, bitsOf hK.1) else (bitsOf hK.1, bitsOf hO.1)))) =
      pure (p.gateHashWith (p.hash5Of g) iv e (p.gateLeft t sv.2 e),
        p.gateHashWith (p.hash5Of g) iv e (p.gateLeft t sv.2 e ^^^ p.uLam sv)) := by
  -- Strategy: the derivation is read at its encoding, the unmasked point; the table answers both
  -- points; `K_e` and `O_e` are `L_e` and `L_e ⊕ u'` in the order the parity gives.
  have hq : ∀ x : p.H5In, (unifFwdAnswerImpl (QueryImpl.ofFn g)) (Sum.inr x) =
      (pure (g x) : ProbComp H5Out) := fun x => rfl
  have hk : ∀ x : p.H5In,
      p.keyEncoding.enc sec ⟨p.maskTail sec x.1, p.size_maskTail sec x.2⟩ = x :=
    fun x => Subtype.ext (p.maskTail_maskTail sec x.2)
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    SecretEncoding.deriveImpl_apply, hq, simulateQ_map, pure_bind, map_pure, cast_eq]
  rw [p.gateHashWith_hash5Of g hiv, p.gateHashWith_hash5Of g hiv]
  have hO : ∀ l, g (p.keyEncoding.enc sec ⟨p.maskTail sec (p.h5Point iv e l),
      p.size_maskTail sec (p.size_h5Point hiv e l)⟩) =
        g ⟨p.h5Point iv e l, p.size_h5Point hiv e l⟩ :=
    fun l => congrArg g (hk ⟨p.h5Point iv e l, p.size_h5Point hiv e l⟩)
  rw [hO]
  unfold ParamSet.gateKey
  split
  · simp [Nat.xor_assoc]
  · simp

/-- **Against a table, with the derivations read at their encodings, the queries are
`gateValues`.** -/
theorem ParamSet.simulateQ_gateQueries (t : Crt.Tables) (sec : ℕ) (g : p.H5In → H5Out)
    (iv chall3 : ByteArray) (sv : Array ℕ × Array ℕ) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
        (simulateQ (p.keyEncoding.deriveImpl sec) (p.gateQueries t sec iv chall3 sv)) =
      pure (p.gateValues (p.hash5Of g) t iv sv) := by
  unfold ParamSet.gateQueries
  split_ifs with hiv
  · simp only [simulateQ_map, simulateQ_list_mapM, p.simulateQ_gateQuery t sec g hiv chall3 sv]
    rw [List.mapM_pure, map_pure]
    simp only [ParamSet.gateValues]
    rw [← List.toArray_range, List.map_toArray]
  · simp only [simulateQ_pure]
    congr 1
    have hne : ∀ e l, ¬(iv ++ u32le e ++ bytesOf l (p.lambda / 8)).size = ivBytes + 4 + p.lambda / 8 := by
      intro e l h
      simp [ByteArray.size_append, size_u32le, bytesOf, Assay.size_toLE] at h
      exact hiv h
    simp only [ParamSet.gateValues, ParamSet.gateHashWith, ParamSet.hash5Of, hne, ↓reduceDIte]

/-- The witness key of a secret key, as a number: the bits of `sk`'s key bytes. -/
def ParamSet.skKey (sk : ByteArray) : ℕ :=
  bitsOf (sk.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))

/-- **The finish of the tree-sampling signer, with `H5` as queries**: the gate hashes from
`gateQueries` under the witness key, then `treeSignerFinishGv`. -/
noncomputable def ParamSet.treeWorldFinish (t : Crt.Tables) (sk : ByteArray)
    (s : p.TreeSignerState) (V : TreeView p.TreeKey ByteArray) :
    OracleComp p.h5World (ByteArray × p.cmaSpec.QueryCache) := do
  let gv ← p.gateQueries t (p.skKey sk) s.2.2.2.1 ((s.1.1.map Prod.fst).getD ByteArray.empty)
    (p.smallVolesOf (p.viewExps s.2.2.2.1 (p.grindHidden s.1.1) V))
  liftM (p.treeSignerFinishGv t sk s V gv)

/-- **The tree-sampling signer at hybrid depth `D`, with `H5` as queries.** -/
noncomputable def ParamSet.treeWorldSigner (t : Crt.Tables) (D : ℕ) (sk msg : ByteArray)
    (c : p.cmaSpec.QueryCache) : OracleComp p.h5World (ByteArray × p.cmaSpec.QueryCache) := do
  let a ← liftM (p.treeSignerStart sk msg c)
  let V ← liftM (p.treeViewHybrid D a.1)
  p.treeWorldFinish t sk a.2 V

/-- **Against a table, the signer's `H5` queries are the tree-sampling signer with `hash5Of`.** -/
theorem ParamSet.simulateQ_treeWorldSigner (t : Crt.Tables) (D : ℕ) (g : p.H5In → H5Out)
    (pk sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
        (simulateQ (p.keyEncoding.deriveImpl (p.skKey sk)) (p.treeWorldSigner t D sk msg c)) =
      samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
        (fun _ sk _ s V => p.treeSignerFinish (p.hash5Of g) t sk s V) (p.treeViewHybrid D)
        pk sk msg c := by
  -- Strategy: the lifted parts run unchanged; the gate queries are `gateValues` of the table.
  unfold ParamSet.treeWorldSigner ParamSet.treeWorldFinish samplingSigner
    ParamSet.treeSignerFinish
  simp only [simulateQ_bind, SecretEncoding.simulateQ_deriveImpl_liftM,
    simulateQ_unifFwdAnswerImpl_liftM]
  refine bind_congr fun a => bind_congr fun V => ?_
  rw [p.simulateQ_gateQueries, pure_bind]

end FAEST
