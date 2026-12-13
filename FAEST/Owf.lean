/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Parameters
public import VCVio.Algorithms.Rijndael

/-!
# The one-way function

FAEST's one-way function `F(k, x) = y` (Section 3.2 of the specification), as the reference
computes it (`owf.c` at tag `v3.0.0`).

* FAEST-λ: AES-λ under the key `k` (`λ / 8` bytes) on the 16-byte input `x`; for `λ > 128`
  a second block `x ⊕ 1` (the first byte's low bit flipped) is encrypted too, and `y` is the
  two ciphertexts.
* FAEST-EM-λ: the Even–Mansour construction `y = E_x(k) ⊕ k`, with the public input `x` as
  the cipher key and the secret `k` as the block: AES-128 for `λ = 128`, Rijndael with 24-byte
  blocks and keys for `λ = 192`, and Rijndael-256-256 for `λ = 256`.

## Main definitions

* `FAEST.ParamSet.cipher` — the Rijndael shape of a parameter set.
* `FAEST.owf` — the one-way function on byte arrays.

## Main results

* `FAEST.size_owf` — the output has `owfOutputBytes` bytes when the key and input have the
  parameter set's sizes.
-/

@[expose] public section

namespace FAEST

open VCVio.Algorithms.Rijndael

/-- Rijndael with 24-byte blocks and 24-byte keys (`Nb = Nk = 6`), the cipher of
FAEST-EM-192. -/
def rijndael192 : Shape := ⟨6, 6⟩

/-- The Rijndael shape of a parameter set's one-way function: AES-λ for FAEST-λ, and the
Rijndael whose block and key both have `λ` bits for FAEST-EM-λ. -/
def ParamSet.cipher (p : ParamSet) : Shape :=
  if p.em then
    if p.lambda = 128 then Shape.aes128 else if p.lambda = 192 then rijndael192
    else Shape.rijndael256
  else
    if p.lambda = 128 then Shape.aes128 else if p.lambda = 192 then Shape.aes192
    else Shape.aes256

/-- The input blocks of FAEST-λ's one-way function: `x`, and for two blocks also `x` with the
low bit of its first byte flipped. -/
def owfBlocks (p : ParamSet) (input : ByteArray) : List ByteArray :=
  if p.beta = 1 then [input] else [input, input.set! 0 (input.get! 0 ^^^ 1)]

/-- FAEST-EM's one-way function `E_input(key) ⊕ key`, byte by byte. -/
def owfEm (p : ParamSet) (key input : ByteArray) : ByteArray :=
  ⟨((encryptBlock p.cipher input key).data.zip key.data).map fun (u, v) => u ^^^ v⟩

/-- The one-way function `F(key, input)`: AES-λ of the input blocks under the key for
FAEST-λ, and `E_input(key) ⊕ key` for FAEST-EM-λ. -/
def owf (p : ParamSet) (key input : ByteArray) : ByteArray :=
  if p.em then
    owfEm p key input
  else
    let w := expandKey p.cipher key
    (owfBlocks p input).foldl (fun acc b => acc ++ encryptWithSchedule p.cipher w b)
      ByteArray.empty

/-- FAEST-EM's output has the length of the shorter of the ciphertext and the key. -/
theorem size_owfEm (p : ParamSet) (key input : ByteArray) :
    (owfEm p key input).size = min p.cipher.blockBytes key.size := by
  -- `Array.zip` has the shorter length, `map` keeps it, and the ciphertext is one block.
  change ((_ : Array UInt8).zip key.data |>.map _).size = _
  rw [Array.size_map, Array.size_zip]
  exact congrArg (min · _) (size_encryptBlock p.cipher input key)

/-- The cipher's block has `owfInputBytes` bytes in FAEST-EM (the input is the key there, and
the key and block lengths agree) and 16 bytes in FAEST. -/
theorem blockBytes_cipher (p : ParamSet) (hp : p ∈ allParamSets) :
    p.cipher.blockBytes = if p.em then p.lambda / 8 else 16 := by
  -- A check of each parameter set.
  simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The one-way function's output has `owfOutputBytes` bytes when the key has `λ / 8`
bytes. -/
theorem size_owf (p : ParamSet) (hp : p ∈ allParamSets) (key input : ByteArray)
    (hkey : key.size = p.lambda / 8) :
    (owf p key input).size = p.owfOutputBytes := by
  -- EM: the ciphertext and the key both have `λ / 8` bytes. AES: `β` blocks of 16 bytes.
  have hb := blockBytes_cipher p hp
  unfold owf ParamSet.owfOutputBytes
  split
  · rename_i hem
    simp [size_owfEm, hkey, hb, hem]
  · rename_i hem
    simp only [hem] at hb ⊢
    have hβ : p.beta = 1 ∨ p.beta = 2 := by
      simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl
    rcases hβ with h | h <;> simp [owfBlocks, h, hb]

end FAEST
