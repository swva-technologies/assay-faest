/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Parameters
public import Assay.BinaryField.Basic

/-!
# Fields and bit vectors

The fields of FAEST (Section 2 of the specification), on Assay's binary-field arithmetic:
`F_{2^λ}` with the moduli `x^128 + x^7 + x^2 + x + 1`, `x^192 + x^7 + x^2 + x + 1` and
`x^256 + x^10 + x^5 + x^2 + 1`, and the wide fields `F_{2^{3λ}}` of the leaf commitments
(`x^384 + x^12 + x^3 + x^2 + 1`, `x^576 + x^13 + x^4 + x^3 + 1`,
`x^768 + x^19 + x^17 + x^4 + 1`). Elements and bit vectors are natural numbers: bit `i` is the
coefficient of `x^i`, and byte strings are read little-endian (bit `i` is bit `i mod 8` of byte
`i / 8`), as the reference loads them.

The embedding of `F_{2^8}` (the AES field) sends `x` to the reference's root `β` of
`x^8 + x^4 + x^3 + x + 1` (`ParamSet.beta`); `byteCombine` is the embedding.

## Main definitions

* `FAEST.ParamSet.field`, `FAEST.ParamSet.wideField` — `F_{2^λ}` and `F_{2^{3λ}}`.
* `FAEST.ParamSet.byteCombine`, `byteCombineSq` — the embedding of bytes and its square.
* `FAEST.bitsOf`, `FAEST.bytesOf` — bit vectors from and to byte strings.
-/

@[expose] public section

namespace FAEST

open Assay

/-- `F_{2^λ}`. -/
def ParamSet.field (p : ParamSet) : BinaryField :=
  if p.lambda = 256 then ⟨256, 0x425⟩ else ⟨p.lambda, 0x87⟩

/-- `F_{2^{3λ}}`, the field of the leaf commitments' universal hash. -/
def ParamSet.wideField (p : ParamSet) : BinaryField :=
  if p.lambda = 128 then ⟨384, 0x100d⟩
  else if p.lambda = 192 then ⟨576, 0x2019⟩ else ⟨768, 0xa0011⟩

/-- A byte string as a bit vector (little-endian). -/
def bitsOf (b : ByteArray) : Nat := ofLE b

/-- The first `len` bytes of a bit vector (little-endian). -/
def bytesOf (x len : Nat) : ByteArray := toLE x len

/-- Bit `i` of a bit vector. -/
def bit (x i : Nat) : Bool := (x >>> i) % 2 = 1

/-- Bits `off` to `off + width - 1` of a bit vector. -/
def slice (x off width : Nat) : Nat := (x >>> off) % 2 ^ width

/-- The reference's root `β` of `x^8 + x^4 + x^3 + x + 1` in `F_{2^λ}`: `byteCombine` sends the
AES field's `x` to it. -/
def ParamSet.betaRoot (p : ParamSet) : Nat :=
  if p.lambda = 128 then 0x053d8555a9979a1ca13fe8ac5560ce0d
  else if p.lambda = 192 then 0x310bc8140e6b3662e665d76c966ebdeaccc8a3d56f389763
  else 0x04c9a8cf20c95833df229845f8f1e16abed68d38a0474e67969788420bdefee7

/-- `a^n` by `n` products (structural, so the kernel evaluates it). -/
def mulPow (F : BinaryField) (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => F.mul (mulPow F a n) a

/-- `β^0, …, β^7`. -/
def ParamSet.betaPowers (p : ParamSet) : Array Nat :=
  (Array.range 8).map fun i => mulPow p.field p.betaRoot i

/-- `Σ xᵢ β^i` for eight elements `xᵢ` (the embedding of a byte when the `xᵢ` are its bits). -/
def ParamSet.byteCombine (p : ParamSet) (xs : Array Nat) : Nat :=
  let pw := p.betaPowers
  (List.range 8).foldl (fun acc i => acc ^^^ p.field.mul xs[i]! pw[i]!) 0

/-- The eight bits of a byte, as elements `0` and `1`. -/
def byteBits (b : Nat) : Array Nat :=
  #[b % 2, (b >>> 1) % 2, (b >>> 2) % 2, (b >>> 3) % 2, (b >>> 4) % 2, (b >>> 5) % 2,
    (b >>> 6) % 2, (b >>> 7) % 2]

/-- The embedding of a byte. -/
def ParamSet.byteCombineBits (p : ParamSet) (b : Nat) : Nat := p.byteCombine (byteBits b)

/-- The linear map on the eight bit coordinates that squares the embedded byte:
`byteCombine (sqBits x) = byteCombine x ^ 2` for bits. -/
def sqBits (t : Array Nat) : Array Nat :=
  let t7 := t[6]! ^^^ t[7]!
  let t1 := t[4]! ^^^ t7
  #[t[0]! ^^^ t[4]! ^^^ t[6]!, t1, t[1]! ^^^ t[5]!, t1 ^^^ t[5]!, t[2]! ^^^ t[4]! ^^^ t[7]!,
    t[5]! ^^^ t[6]!, t[3]! ^^^ t[5]!, t7]

/-- The embedding of the square: `byteCombine ∘ sqBits`. -/
def ParamSet.byteCombineSq (p : ParamSet) (xs : Array Nat) : Nat := p.byteCombine (sqBits xs)

end FAEST
