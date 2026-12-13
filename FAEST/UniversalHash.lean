/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Field

/-!
# The universal hashes

The two universal hashes of the specification (Section 2.4), as the reference computes them
(`universal_hashing.c` at tag `v3.0.0`), on elements of `F_{2^λ}`:

* `voleHash`: the VOLE hash of `ℓ' + 4` elements (`ℓ' = ℓ + d_zk - 1`) under the challenge
  `sd = chall_1`: with `s_0, …, s_3` the elements at `sd[4]`, …, `sd[7]` and `s_4` the 64-bit
  word after them, `y_j` is the polynomial of `x_0, …, x_{ℓ'-1}` evaluated at `s_j`
  (Horner, `x_0` the leading coefficient), and `h_i = sd_i · y_0 + y_{i+1} + x_{ℓ'+i}`;
* `ZkHash`: the hash of the QuickSilver constraints of degree up to `7` under
  `sd = chall_2`: two Horner accumulators per coefficient, at `s = sd[2]` and at the 64-bit
  `t` at `sd[3]`, combined as `sd_0 · h0 + sd_1 · h1 + x1`.

## Main definitions

* `FAEST.ParamSet.voleHash` — the VOLE hash.
* `FAEST.ZkHash` — the ZK hash's state, `update`, `raiseAndUpdate`, `finalize`.
-/

@[expose] public section

namespace FAEST

/-- Element `i` of a byte string of `λ/8`-byte elements. -/
def ParamSet.elemAt (p : ParamSet) (b : ByteArray) (i : Nat) : Nat :=
  bitsOf (b.extract (i * (p.lambda / 8)) ((i + 1) * (p.lambda / 8)))

/-- The VOLE hash of the elements `xs` (`ℓ' + 4` of them) under the challenge `sd`. -/
def ParamSet.voleHash (p : ParamSet) (sd : ByteArray) (xs : Array Nat) : Array Nat :=
  let F := p.field
  let ellP := xs.size - 4
  let s : Array Nat := (Array.range 4).map (fun i => p.elemAt sd (4 + i)) |>.push
    (bitsOf (sd.extract (8 * (p.lambda / 8)) (8 * (p.lambda / 8) + 8)))
  let y := (List.range' 1 (ellP - 1)).foldl
    (fun (y : Array Nat) i => (Array.range 5).map fun j => F.mul y[j]! s[j]! ^^^ xs[i]!)
    (Array.replicate 5 xs[0]!)
  (Array.range 4).map fun i => F.mul (p.elemAt sd i) y[0]! ^^^ y[i + 1]! ^^^ xs[ellP + i]!

/-- The state of the ZK hash: the accumulators at `s` and at `t` for each of the seven
coefficients. -/
structure ZkHash where
  /-- The field. -/
  field : Assay.BinaryField
  /-- The accumulators at `s`. -/
  h0 : Array Nat
  /-- The accumulators at `t`. -/
  h1 : Array Nat
  /-- The point `s`. -/
  s : Nat
  /-- The point `t` (64 bits). -/
  t : Nat
  /-- The weights `r_0`, `r_1`. -/
  r0 : Nat
  /-- The second weight. -/
  r1 : Nat

/-- The ZK hash's initial state under the challenge `sd`. -/
def ParamSet.zkHashInit (p : ParamSet) (sd : ByteArray) : ZkHash :=
  let lb := p.lambda / 8
  ⟨p.field, Array.replicate 7 0, Array.replicate 7 0, p.elemAt sd 2,
    bitsOf (sd.extract (3 * lb) (3 * lb + 8)), p.elemAt sd 0, p.elemAt sd 1⟩

/-- Hash one constraint's seven coefficients. -/
def ZkHash.update (z : ZkHash) (v : Array Nat) : ZkHash :=
  { z with
    h0 := (Array.range 7).map fun d => z.field.mul z.h0[d]! z.s ^^^ v[d]!
    h1 := (Array.range 7).map fun d => z.field.mul z.h1[d]! z.t ^^^ v[d]! }

/-- Hash a constraint of degree two raised to degree seven: its coefficients `v1`, `v2` land
on the coefficients `5` and `6`. -/
def ZkHash.raiseAndUpdate (z : ZkHash) (v1 v2 : Nat) : ZkHash :=
  let add (h : Array Nat) := (h.modify 5 (· ^^^ v1)).modify 6 (· ^^^ v2)
  { z with
    h0 := add (z.h0.map fun h => z.field.mul h z.s)
    h1 := add (z.h1.map fun h => z.field.mul h z.t) }

/-- The seven hash values `a_d = r_0 · h0_d + r_1 · h1_d + x1_d`. -/
def ZkHash.finalize (z : ZkHash) (x1 : Array Nat) : Array Nat :=
  (Array.range 7).map fun d =>
    z.field.mul z.r0 z.h0[d]! ^^^ z.field.mul z.r1 z.h1[d]! ^^^ x1[d]!

end FAEST
