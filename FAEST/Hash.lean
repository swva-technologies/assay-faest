/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Owf
public import FAEST.Field
public import VCVio.Algorithms.Keccak

/-!
# Hashes and the PRG

The random oracles `H0`, …, `H5` and the pseudorandom generator of the specification
(Section 2.3), as the reference computes them (`random_oracle.c`, `aes.c` at tag `v3.0.0`):

* every oracle is SHAKE128 for `λ = 128` and SHAKE256 otherwise, on the input followed by a
  one-byte domain separator (`H0`: 0, `H1`: 1, `H2_i`: 8 + i, `H3`: 3, `H4`: 4, `H5`: 5);
* the PRG is AES-λ in counter mode: the 16-byte IV with the tweak added to its last
  little-endian 32-bit word, and only the first little-endian 32-bit word incremented between
  blocks.

Also the tree layout of the batch vector commitment: `k`, `τ₁`, `L` and the depth and width of
tree `i`.

## Main definitions

* `FAEST.ParamSet.hash` — SHAKE with a domain separator.
* `FAEST.ParamSet.prg` — the PRG.
* `FAEST.ParamSet.depth`, `width`, `leaves` — the tree layout.
-/

@[expose] public section

namespace FAEST

open VCVio.Algorithms VCVio.Algorithms.Rijndael

/-- The IV length in bytes. -/
def ivBytes : Nat := 16

/-- SHAKE128 for `λ = 128`, SHAKE256 otherwise, of `input ‖ sep`, to `len` bytes. -/
def ParamSet.hash (p : ParamSet) (input : ByteArray) (sep len : Nat) : ByteArray :=
  let data := input.push sep.toUInt8
  if p.lambda = 128 then Keccak.shake128 data len else Keccak.shake256 data len

/-- The output length of the hash `H_sep` that signing and verification call. -/
def ParamSet.hashLen (p : ParamSet) : ℕ → ℕ
  | 0 => 3 * p.lambda / 8
  | 1 => 2 * (p.lambda / 8)
  | 3 => p.lambda / 8 + ivBytes
  | 4 => ivBytes
  | 5 => 2
  | 8 => 2 * (p.lambda / 8)
  | 9 => 8 * (p.lambda / 8) + 8
  | 10 => 3 * (p.lambda / 8) + 8
  | 11 => p.lambda / 8
  | _ => 0

/-- The hash `H_sep` with SHAKE, at its length `hashLen sep`. -/
def ParamSet.shakeHash (p : ParamSet) (sep : ℕ) (x : ByteArray) : ByteArray :=
  p.hash x sep (p.hashLen sep)

/-- The little-endian bytes of a 32-bit word. -/
def u32le (x : Nat) : ByteArray := bytesOf (x % 2 ^ 32) 4

/-- Add `t` modulo `2^32` to the little-endian word at byte `off` of a 16-byte block. -/
def addWord (iv : ByteArray) (off t : Nat) : ByteArray :=
  let w := (bitsOf (iv.extract off (off + 4)) + t) % 2 ^ 32
  (iv.extract 0 off) ++ u32le w ++ iv.extract (off + 4) 16

/-- The AES shape of the PRG: AES-λ, also for the EM sets. -/
def ParamSet.prgCipher (p : ParamSet) : Shape :=
  if p.lambda = 128 then Shape.aes128 else if p.lambda = 192 then Shape.aes192
  else Shape.aes256

/-- The PRG: `len` bytes of AES-λ in counter mode under `key`, from the IV with `tweak` added
to its last word. -/
def ParamSet.prg (p : ParamSet) (key iv : ByteArray) (tweak len : Nat) : ByteArray := Id.run do
  let sched := expandKey p.prgCipher key
  let mut ctr := addWord iv 12 tweak
  let mut out := ByteArray.emptyWithCapacity (len + 16)
  for _ in [0:(len + 15) / 16] do
    out := out ++ encryptWithSchedule p.prgCipher sched ctr
    ctr := addWord ctr 0 1
  return out.extract 0 len

/-! ## The tree layout -/

/-- `k`: the depth of the deeper trees, `⌊(λ - w_grind) / τ⌋ + 1`. -/
def ParamSet.k (p : ParamSet) : Nat := (p.lambda - p.wGrind) / p.tau + 1

/-- `τ₁`: the number of trees of depth `k`. -/
def ParamSet.tau1 (p : ParamSet) : Nat := (p.lambda - p.wGrind) % p.tau

/-- The depth of tree `i`: `k` for the first `τ₁` trees, `k - 1` for the rest. -/
def ParamSet.depth (p : ParamSet) (i : Nat) : Nat := if i < p.tau1 then p.k else p.k - 1

/-- The number of leaves of tree `i`. -/
def ParamSet.width (p : ParamSet) (i : Nat) : Nat := 2 ^ p.depth i

/-- `L`: the number of leaves of all trees. -/
def ParamSet.leaves (p : ParamSet) : Nat :=
  p.tau1 * 2 ^ p.k + (p.tau - p.tau1) * 2 ^ (p.k - 1)

/-- The first leaf (in the order of the trees) of tree `i`. -/
def ParamSet.leafOffset (p : ParamSet) (i : Nat) : Nat :=
  (List.range i).foldl (fun acc t => acc + p.width t) 0

end FAEST
