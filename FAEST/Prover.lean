/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.UniversalHash
public import FAEST.Owf

/-!
# The QuickSilver prover for the one-way function

The prover's degree-7 QuickSilver proof that the extended witness encrypts the public input
to the public output (specification Section 6, Algorithms 6.4–6.12), as the reference computes
it (`faest_aes_{128,192,256}.c`, `aes_*_prover` at tag `v3.0.0`).

## Polynomial semantics

The reference tracks every value as the coefficients of a polynomial in the verifier's `Δ`:
a committed bit `w` with tag `v` is `v + w·Δ`, a public constant `c` is `c·Δ` (tag zero), and a
constraint of degree `d` is a polynomial whose coefficient of `Δ^d` vanishes on a valid
witness. This file computes with those polynomials directly (`Poly`, coefficients from degree
`0`): the reference's hand-unrolled products are polynomial products, so the coefficients agree
whatever order the reference multiplies in. Constraints of degree `7` are hashed with their
coefficients `0, …, 6`; constraints of degree `2` with their coefficients `0` and `1`, raised to
degree `7` (`ZkHash.raiseAndUpdate`).

Bits are kept as *wires*: the bits' values and tags side by side, where an `F₂`-linear map acts
on both, and a constant only on the values.

## Main definitions

* `FAEST.ParamSet.proveOwf` — the prover's `ã_0, …, ã_6`.
-/

@[expose] public section

namespace FAEST

open Assay

/-- A polynomial in `Δ` over `F_{2^λ}`: its coefficients, from degree `0`. -/
abbrev Poly := Array Nat

/-- The sum of two polynomials. -/
def Poly.add (a b : Poly) : Poly :=
  (Array.range (max a.size b.size)).map fun i => a.getD i 0 ^^^ b.getD i 0

/-- The product of two polynomials. -/
def Poly.mul (F : BinaryField) (a b : Poly) : Poly := Id.run do
  if a.isEmpty || b.isEmpty then return #[]
  let mut out := Array.replicate (a.size + b.size - 1) 0
  for i in [0:a.size] do
    for j in [0:b.size] do
      out := out.modify (i + j) (· ^^^ F.mul a[i]! b[j]!)
  return out

/-- A polynomial times a field element. -/
def Poly.scale (F : BinaryField) (c : Nat) (a : Poly) : Poly := a.map (F.mul c)

/-- A polynomial times `Δ^k`. -/
def Poly.shift (k : Nat) (a : Poly) : Poly := Array.replicate k 0 ++ a

/-- Bits as wires: their values (`0` or `1`) and their tags. -/
structure Wires where
  /-- The values. -/
  val : Array Nat
  /-- The tags. -/
  tag : Array Nat
  deriving Inhabited

namespace Wires

/-- Public constant bits: tag zero. -/
def const (bits : Array Nat) : Wires := ⟨bits, Array.replicate bits.size 0⟩

/-- The bits of a byte string, as public constants. -/
def ofBytes (b : ByteArray) : Wires :=
  const ((Array.range (8 * b.size)).map fun i => (b.get! (i / 8)).toNat >>> (i % 8) % 2)

/-- Wires `off` to `off + n - 1`. -/
def extract (w : Wires) (off n : Nat) : Wires := ⟨w.val.extract off (off + n),
  w.tag.extract off (off + n)⟩

/-- The concatenation of wires. -/
def append (a b : Wires) : Wires := ⟨a.val ++ b.val, a.tag ++ b.tag⟩

/-- The sum of two wire vectors. -/
def xor (a b : Wires) : Wires :=
  ⟨(Array.range a.val.size).map fun i => a.val[i]! ^^^ b.val[i]!,
   (Array.range a.tag.size).map fun i => a.tag[i]! ^^^ b.tag[i]!⟩

/-- Add a public constant to the values. -/
def addConst (w : Wires) (bits : Array Nat) : Wires :=
  ⟨(Array.range w.val.size).map fun i => w.val[i]! ^^^ bits.getD i 0, w.tag⟩

/-- The polynomial `v + w·Δ` of wire `i`. -/
def poly (w : Wires) (i : Nat) : Poly := #[w.tag[i]!, w.val[i]!]

/-- An `F₂`-linear map given by the input wires of each output wire. -/
def linear (w : Wires) (rows : Array (List Nat)) : Wires :=
  ⟨rows.map fun r => r.foldl (fun acc i => acc ^^^ w.val[i]!) 0,
   rows.map fun r => r.foldl (fun acc i => acc ^^^ w.tag[i]!) 0⟩

/-- Permute the bytes: output byte `j` is input byte `perm j`. -/
def permuteBytes (w : Wires) (n : Nat) (perm : Nat → Nat) : Wires :=
  w.linear ((Array.range (8 * n)).map fun i => [8 * perm (i / 8) + i % 8])

end Wires

/-- The bits of a byte as a list (least significant first). -/
def byteBits (b : Nat) : Array Nat := (Array.range 8).map fun i => (b >>> i) % 2

/-- The context of the prover: the field, `β^0, …, β^7` and the S-box constants. -/
structure ProverCtx where
  /-- The field `F_{2^λ}`. -/
  F : BinaryField
  /-- `β^0, …, β^7`. -/
  pw : Array Nat
  /-- The S-box polynomial's constants `c_0, …, c_8`. -/
  c : Array Nat

/-- The S-box constants of the reference (`bfSSS_c`) for each `λ`. -/
def ParamSet.sboxConstants (p : ParamSet) : Array Nat :=
  if p.lambda = 128 then
    #[0x4cf4b7439cbfbb84ec7759ca3488aee0, 0x35ad604f7d51d2c6bfcf02ae363946a9,
      0xb32fd29a04c0be084c3607bab51b5aca, 0x186ca7a286376521c95c10ed4f932c54,
      0xca760596e52ed74a1f8e5cdeb7aab282, 0x1, 0x1cf7a0fe8922c83fd8a5ae31928b4da1,
      0x7534634307ce7cbe88fd3d5cb6e7dff9, 0x872430dcdf135bcc433f53640b5ab39a]
  else if p.lambda = 192 then
    #[0xda933726d491db347bf61f19d5633f26b233619e7cf450ba,
      0xc3b0d703c754ef68232e37706328d199c6d2c13f5398a0c,
      0x7170a38d85840211638227a707652828fb039539490f3262,
      0xcee234c9f37ab7173e093aeb2bd81a26ae66d7cf63a7b42,
      0xa7d899db6d6097d39a46dbc9d4349a17d55dd8b4c0c2e8d5, 0x1,
      0x8e7e2484040c7d9069ac2c678be3ba5f425244c22e17096e,
      0x20dfa416e90867107fb8d6607c39e6061702b39a83f3c8a5,
      0xced061212ca1ac641d99ac75ae672326831233410b235d20]
  else
    #[0x64e4d699c5b4af1d14a0d376c00b0ea2ba5c48d2c42072fa95af52ad52289c0,
      0x6195e3db7011f68dfb96573fad3fac101771831e533b0f5755dab3833f809d1c,
      0xc6737a464da16302214b28089e99af958748a24b4ab3a892372f5a920b67efff,
      0x24694604ed0c050dfef404a31149196b30611f596cb383ad319800033ca8b976,
      0xa1a8d4f4a1ebdf7e0b9772005fa6b36fbb9ce5d835caa0eacbaf1c3be1c5fb22, 0x1,
      0x6195e3db7011f68dfb96573fad3fac111771831e533b0f5655dab3823f819c28,
      0x702cec741ee89ff7da9be967cd26e8d5d0350e7dfa862912d0547873524e02b1,
      0xe6d3948d80643e3c009db4ee7721579509ff302a864765599020d2d23c10a95b]

/-- The prover's context of a parameter set. -/
def ParamSet.proverCtx (p : ParamSet) : ProverCtx := ⟨p.field, p.betaPowers, p.sboxConstants⟩

namespace ProverCtx

variable (ctx : ProverCtx)

/-- `Σ xᵢ β^i`. -/
def bc (xs : Array Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc ^^^ ctx.F.mul xs[i]! ctx.pw[i]!) 0

/-- The conjugates `x, x^2, …, x^{128}` of the byte `j` of the wires, as polynomials of degree
one (`f256_f2_conjugates`). -/
def conjugates (w : Wires) (j : Nat) : Array Poly := Id.run do
  let mut tags := w.tag.extract (8 * j) (8 * j + 8)
  let mut v := ctx.bc (w.val.extract (8 * j) (8 * j + 8))
  let mut out : Array Poly := #[]
  for _ in [0:8] do
    out := out.push #[ctx.bc tags, v]
    tags := sqBits tags
    v := ctx.F.mul v v
  return out

/-- The S-box of byte `j` as the degree-7 polynomial of the reference (`sbox_eval`). -/
def sbox (w : Wires) (j : Nat) : Poly :=
  let F := ctx.F
  let y := ctx.conjugates w j
  let c := ctx.c
  let p1 := (Array.range 4).map fun i => Poly.mul F y[2 * i]! y[2 * i + 1]!
  let f1 := (Array.range 4).map fun i =>
    (Poly.scale F c[2 * i]! y[2 * i + 1]!).add (Poly.scale F c[2 * i + 1]! y[2 * i]!)
  let p2 := (Array.range 2).map fun i => Poly.mul F p1[2 * i]! p1[2 * i + 1]!
  let f2 := (Array.range 2).map fun i =>
    (Poly.mul F f1[2 * i]! p1[2 * i + 1]!).add (Poly.mul F f1[2 * i + 1]! p1[2 * i]!)
  ((Poly.mul F f2[0]! p2[1]!).add (Poly.mul F f2[1]! p2[0]!)).add (Poly.shift 7 #[c[8]!])

/-- The inverse S-box's degree-7 polynomial of byte `j` (`inverse_sbox_eval`): the product of
the conjugates `x^2, …, x^{128}` of the inverse affine image. -/
def invSbox (s : Wires) (j : Nat) : Poly :=
  let y := ctx.conjugates s j
  (List.range' 2 6).foldl (fun b i => Poly.mul ctx.F b y[i]!) y[1]!

/-- MixColumns on byte polynomials (`mix_column`, with `bc_2 = β`). -/
def mixColumns (st : Array Poly) (nst : Nat) : Array Poly :=
  (Array.range (4 * nst)).map fun i =>
    let c := 4 * (i / 4)
    let r := i % 4
    let a (k : Nat) := st[c + (r + k) % 4]!
    let sum := ((a 0).add (a 1)).add ((a 2).add (a 3))
    ((a 0).add sum).add (Poly.scale ctx.F ctx.pw[1]! ((a 0).add (a 1)))

end ProverCtx

/-- The inverse affine map of the S-box on every byte, with its constant `0x05`. -/
def invAffine (w : Wires) (n : Nat) : Wires :=
  let rows := (Array.range (8 * n)).map fun i =>
    let b := 8 * (i / 8)
    let k := i % 8
    [b + (k + 7) % 8, b + (k + 5) % 8, b + (k + 2) % 8]
  (w.linear rows).addConst ((Array.range (8 * n)).map fun i => (5 >>> (i % 8)) % 2)

/-- The ShiftRows source of byte `4c + r` (blocks of eight columns shift rows 2 and 3 by one
more). -/
def shiftSource (nst c r : Nat) : Nat :=
  let extra := if nst = 8 && r ≥ 2 then 1 else 0
  4 * ((c + r + extra) % nst) + r

/-- The inverse ShiftRows source of byte `4c + r`. -/
def invShiftSource (nst c r : Nat) : Nat :=
  let extra := if nst = 8 && r ≥ 2 then 1 else 0
  4 * ((c + 2 * nst - r - extra) % nst) + r

/-- MixColumns on bits (`bitwise_mix_column`). -/
def bitwiseMixColumns (w : Wires) (nst : Nat) : Wires :=
  let xt (col r k : Nat) : List Nat :=
    let a (i : Nat) := 32 * col + 8 * r + i
    match k with
    | 0 => [a 7] | 1 => [a 0, a 7] | 2 => [a 1] | 3 => [a 2, a 7] | 4 => [a 3, a 7]
    | k => [a (k - 1)]
  let rows := (Array.range (32 * nst)).map fun i =>
    let col := i / 32
    let r := (i / 8) % 4
    let k := i % 8
    let a (rr : Nat) := 32 * col + 8 * rr + k
    [a r, a 0, a 1, a 2, a 3] ++ xt col r k ++ xt col ((r + 1) % 4) k
  w.linear rows

/-- The round constants of the key schedule. -/
def rcon (i : Nat) : Nat :=
  ((List.range i).foldl (fun r _ => VCVio.Algorithms.Rijndael.xtime r) (1 : UInt8)).toNat

/-- Hash a constraint of degree two: its coefficients `0` and `1`, raised to degree `7`. -/
def ZkHash.addDeg2 (z : ZkHash) (c : Poly) : ZkHash := z.raiseAndUpdate (c.getD 0 0) (c.getD 1 0)

/-- Hash a constraint of degree seven: its coefficients `0` to `6`. -/
def ZkHash.addDeg7 (z : ZkHash) (c : Poly) : ZkHash :=
  z.update ((Array.range 7).map fun d => c.getD d 0)

/-- Where the constraints go: the prover hashes the coefficients of each constraint polynomial,
the verifier its value at `Δ`. `deg2` takes a constraint of degree two, `deg7` one of degree
seven. -/
structure ConstraintSink (σ : Type) where
  /-- Take a constraint of degree two. -/
  deg2 : σ → Poly → σ
  /-- Take a constraint of degree seven. -/
  deg7 : σ → Poly → σ

/-- The prover's sink: the ZK hash of the coefficients. -/
def ConstraintSink.prover : ConstraintSink ZkHash := ⟨ZkHash.addDeg2, ZkHash.addDeg7⟩

namespace ParamSet

variable (p : ParamSet)

/-- The words `N_k` of the AES key. -/
def nk : Nat := p.lambda / 32

/-- The key schedule's words from the witness (`keyexp_forward`): the key, then each word that
leaves an S-box taken from the witness, and every other word `w_{j - N_k} ⊕ w_{j - 1}`. -/
def keyexpForward (w : Wires) : Wires := Id.run do
  let nk := p.nk
  let mut y := w.extract 0 p.lambda
  let mut iwd := p.lambda
  for j in [nk:4 * (p.rounds + 1)] do
    if j % nk = 0 || (nk > 6 && j % nk = 4) then
      y := y.append (w.extract iwd 32)
      iwd := iwd + 32
    else
      y := y.append ((y.extract (32 * (j - nk)) 32).xor (y.extract (32 * (j - 1)) 32))
  return y

/-- `IWD_INC`: the bit stride between the key-schedule words that enter the S-box. -/
def iwdInc : Nat := if p.lambda = 192 then 192 else 128

/-- `RCON_EVERY`: S-box bytes per round constant. -/
def rconEvery : Nat := 4 * (p.lambda / 128)

/-- The S-box inputs of the key schedule, through the inverse affine map
(`keyexp_backward`): the witness byte plus the key byte it was derived from, plus the round
constant every `RCON_EVERY` bytes. -/
def keyexpBackward (x k : Wires) : Wires := Id.run do
  let mut out : Wires := ⟨#[], #[]⟩
  let mut iwd := 0
  for j in [0:p.ske] do
    let mut xt := (x.extract (8 * j) 8).xor (k.extract (iwd + (j % 4) * 8) 8)
    if j % p.rconEvery = 0 then xt := xt.addConst (byteBits (rcon (j / p.rconEvery)))
    out := out.append (invAffine xt 1)
    if j % 4 = 3 then iwd := iwd + p.iwdInc
  return out

/-- The key schedule's constraints (`expkey_constraints`): two of degree two per S-box of the
key schedule. Returns the round keys' wires. -/
def expkeyConstraints {σ : Type} (ctx : ProverCtx) (sink : ConstraintSink σ) (z : σ) (w : Wires) :
    σ × Wires := Id.run do
  let F := ctx.F
  let k := p.keyexpForward w
  let wFlat := p.keyexpBackward (w.extract p.lambda (8 * p.ske)) k
  let mut z := z
  let mut iwd := 32 * (p.nk - 1)
  for jj in [0:p.ske / 4] do
    let j := 4 * jj
    for r in [0:4] do
      let r' := if p.lambda = 256 && j % 8 ≠ 0 then r else (r + 1) % 4
      let kc := ctx.conjugates k ((iwd + 8 * r') / 8)
      let wc := ctx.conjugates wFlat (j + r)
      z := sink.deg2 z ((Poly.mul F kc[1]! wc[0]!).add (Poly.shift 1 kc[0]!))
      z := sink.deg2 z ((Poly.mul F kc[0]! wc[1]!).add (Poly.shift 1 wc[0]!))
    iwd := iwd + p.iwdInc
  return (z, k)

/-- The encryption constraints of one block (`enc_constraints`): one of degree seven per
S-box. -/
def encConstraints {σ : Type} (ctx : ProverCtx) (sink : ConstraintSink σ) (z : σ)
    (input output w k : Wires) : σ :=
  Id.run do
    let nst := p.nst
    let nb := 4 * nst
    let bits := 32 * nst
    let rk (i : Nat) := k.extract (bits * i) bits
    let mut z := z
    let mut state := input.xor (rk 0)
    for r in [0:p.rounds / 2] do
      let sb := (Array.range nb).map fun j => ctx.sbox state j
      let sr := (Array.range nb).map fun i => sb[shiftSource nst (i / 4) (i % 4)]!
      let mc := ctx.mixColumns sr nst
      let kr := rk (2 * r + 1)
      let st7 := (Array.range nb).map fun j =>
        mc[j]!.add (Poly.shift 6 (ctx.conjugates kr j)[0]!)
      let last := r = p.rounds / 2 - 1
      let sTilde := if last then output.xor (rk p.rounds) else w.extract (bits * r) bits
      let sdd := sTilde.permuteBytes nb fun i => invShiftSource nst (i / 4) (i % 4)
      let s := invAffine sdd nb
      for j in [0:nb] do
        z := sink.deg7 z ((ctx.invSbox s j).add st7[j]!)
      if !last then
        state := (bitwiseMixColumns sTilde nst).xor (rk (2 * r + 2))
    return z

/-- The one-way function's constraints (`constraints_prover`), after the bit constraints. -/
def owfConstraints {σ : Type} (ctx : ProverCtx) (sink : ConstraintSink σ) (z : σ) (w : Wires)
    (owfIn owfOut : ByteArray) : σ := Id.run do
  let F := ctx.F
  let blockBits := 32 * p.nst
  -- the key's two low bits are not both set
  let mut z := sink.deg2 z (Poly.mul F (w.poly 0) (w.poly 1))
  let mut input : Wires := default
  let mut output : Wires := default
  let mut k : Wires := default
  if p.em then
    let sched := VCVio.Algorithms.Rijndael.expandKey p.cipher owfIn
    k := Wires.ofBytes ⟨sched.extract 0 ((p.rounds + 1) * (blockBits / 8))⟩
    input := w.extract 0 blockBits
    output := input.addConst (Wires.ofBytes owfOut).val
  else
    input := Wires.ofBytes owfIn
    output := Wires.ofBytes owfOut
    let (z', k') := p.expkeyConstraints ctx sink z w
    z := z'
    k := k'
  for b in [0:p.beta] do
    if b = 1 then input := input.addConst #[1]
    z := p.encConstraints ctx sink z input (output.extract (b * blockBits) blockBits)
      (w.extract (p.lke + b * p.lenc) p.lenc) k
  return z

/-- The prover's `ã_0, …, ã_6` for the extended witness `witness` (with the tags `tags`, the
rows of `V`), the masks `u_bar`, `v_bar` and the challenge `chall_2`. -/
def proveOwf (witness : ByteArray) (tags uBar vBar : Array Nat) (owfIn owfOut chall2 : ByteArray) :
    Array Nat := Id.run do
  let ctx := p.proverCtx
  let F := ctx.F
  let w : Wires := ⟨(Wires.ofBytes witness).val.extract 0 p.ell, tags.extract 0 p.ell⟩
  let mut z := p.zkHashInit chall2
  for i in [0:p.ell] do
    z := z.addDeg2 (Poly.mul F (w.poly i) ((w.poly i).add #[0, 1]))
  z := p.owfConstraints ctx .prover z w owfIn owfOut
  let x1 := (Array.range 7).map fun j =>
    (if j < 6 then vBar[j]! else 0) ^^^ (if j ≥ 1 then uBar[j - 1]! else 0)
  return z.finalize x1

end ParamSet

end FAEST
