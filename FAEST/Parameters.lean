/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

/-!
# Parameter sets

The twelve parameter sets of FAEST version 3.0 (NIST round 3): FAEST-λ and FAEST-EM-λ for
`λ ∈ {128, 192, 256}`, each in a small (`s`) and a fast (`f`) variant.

A parameter set records the main parameters of Table 3.2 of the specification
(`λ, τ, w_grind, T_open, n_leafcom, ℓ` through the one-way function, `n_mult`) and the
one-way function's block size, rounds, key-schedule S-boxes and blocks (Table 3.3). The rest
is derived by the specification's formulas: the witness length
`ℓ = ℓ_ke + β ℓ_enc`, the number of constraints, the key and signature sizes, with

`size = τ ℓ + n_mask · n̄_mult + 4λ + (d_zk - 1) λ + T_open λ + n_leafcom λ τ + λ + 128 + 32`

bits for the signature (Section 3.1).

## Main results

* `FAEST.ell_eq_table`, `FAEST.sizes_eq_table` — the derived witness lengths and key and
  signature sizes equal Table 3.2 of the specification.
* `FAEST.owf_eq_reference` — the derived one-way-function parameters and sizes equal the
  parameters of the reference implementation (`meson.build` at tag `v3.0.0`).
* `FAEST.constraints_eq_table` — the number of constraints equals Table 3.3.
-/

@[expose] public section

namespace FAEST

/-- One parameter set of FAEST version 3.0. -/
structure ParamSet where
  /-- The parameter set's name, as in the reference's KAT directory (`faest_128s`, …). -/
  name : String
  /-- Whether this is FAEST-EM (the Even–Mansour one-way function). -/
  em : Bool
  /-- The security parameter `λ`. -/
  lambda : Nat
  /-- The number of small-VOLE instances `τ`. -/
  tau : Nat
  /-- The grinding parameter `w_grind`. -/
  wGrind : Nat
  /-- The threshold `T_open` on the size of the GGM tree opening. -/
  tOpen : Nat
  /-- The number of AND gates `n_mult` in the CRT multiplication circuit. -/
  nMult : Nat
  /-- The one-way function's block size `N_st` in 32-bit words. -/
  nst : Nat
  /-- The number of encryption rounds `R`. -/
  rounds : Nat
  /-- The number of S-boxes `S_ke` in the key schedule (zero for FAEST-EM). -/
  ske : Nat
  /-- The number of blocks `β` the one-way function encrypts. -/
  beta : Nat
  deriving DecidableEq, Repr

namespace ParamSet

variable (p : ParamSet)

/-- The maximal degree `d_zk = 7` of the QuickSilver constraints. -/
def dzk : Nat := 7

/-- The number `n_leafcom` of `λ`-bit blocks in a leaf commitment: three for FAEST, two for
FAEST-EM. -/
def nLeafCom : Nat := if p.em then 2 else 3

/-- The block size in bits, `32 N_st`. -/
def nstBits : Nat := 32 * p.nst

/-- The number of S-boxes in the encryption, `4 N_st R`. -/
def senc : Nat := 4 * p.nst * p.rounds

/-- The number of witness bits for the key schedule, `ℓ_ke = λ + 8 S_ke`. -/
def lke : Nat := p.lambda + 8 * p.ske

/-- The number of witness bits for one encryption, `ℓ_enc = (R/2 - 1) · N_st-bits`. -/
def lenc : Nat := (p.rounds / 2 - 1) * p.nstBits

/-- The witness length `ℓ = ℓ_ke + β ℓ_enc`. -/
def ell : Nat := p.lke + p.beta * p.lenc

/-- The number of constraints, `C = ℓ + 2 S_ke + β S_enc / 2 + 1`. -/
def constraints : Nat := p.ell + 2 * p.ske + p.beta * (p.senc / 2) + 1

/-- The number of VOLE masks, `n_mask = d_zk + 3`. -/
def nMask : Nat := dzk + 3

/-- The row length of the gate corrections, `n̄_mult = 8 ⌈n_mult / 8⌉`. -/
def nMultBar : Nat := 8 * ((p.nMult + 7) / 8)

/-- The signature size in bits (Section 3.1). -/
def sigBits : Nat :=
  p.tau * p.ell + nMask * p.nMultBar + 4 * p.lambda + (dzk - 1) * p.lambda +
    p.tOpen * p.lambda + p.nLeafCom * p.lambda * p.tau + p.lambda + 128 + 32

/-- The signature size in bytes. -/
def sigBytes : Nat := p.sigBits / 8

/-- The one-way function's input `x` in bytes: one AES block, or a `λ`-bit Rijndael key for
FAEST-EM. -/
def owfInputBytes : Nat := if p.em then p.lambda / 8 else 16

/-- The one-way function's output `y` in bytes: `β` AES blocks, or one `λ`-bit block for
FAEST-EM. -/
def owfOutputBytes : Nat := if p.em then p.lambda / 8 else 16 * p.beta

/-- The public key `x ‖ y` in bytes. -/
def pkBytes : Nat := p.owfInputBytes + p.owfOutputBytes

/-- The secret key `x ‖ k` in bytes. -/
def skBytes : Nat := p.owfInputBytes + p.lambda / 8

end ParamSet

/-- FAEST-128s. -/
def faest128s : ParamSet := ⟨"faest_128s", false, 128, 11, 7, 102, 312, 4, 10, 40, 1⟩
/-- FAEST-128f. -/
def faest128f : ParamSet := ⟨"faest_128f", false, 128, 17, 8, 108, 312, 4, 10, 40, 1⟩
/-- FAEST-192s. -/
def faest192s : ParamSet := ⟨"faest_192s", false, 192, 16, 12, 162, 504, 4, 12, 32, 2⟩
/-- FAEST-192f. -/
def faest192f : ParamSet := ⟨"faest_192f", false, 192, 24, 8, 163, 504, 4, 12, 32, 2⟩
/-- FAEST-256s. -/
def faest256s : ParamSet := ⟨"faest_256s", false, 256, 22, 6, 225, 696, 4, 14, 52, 2⟩
/-- FAEST-256f. -/
def faest256f : ParamSet := ⟨"faest_256f", false, 256, 33, 8, 229, 704, 4, 14, 52, 2⟩
/-- FAEST-EM-128s. -/
def faestEm128s : ParamSet := ⟨"faest_em_128s", true, 128, 11, 7, 103, 312, 4, 10, 0, 1⟩
/-- FAEST-EM-128f. -/
def faestEm128f : ParamSet := ⟨"faest_em_128f", true, 128, 17, 8, 105, 312, 4, 10, 0, 1⟩
/-- FAEST-EM-192s. -/
def faestEm192s : ParamSet := ⟨"faest_em_192s", true, 192, 16, 8, 162, 504, 6, 12, 0, 1⟩
/-- FAEST-EM-192f. -/
def faestEm192f : ParamSet := ⟨"faest_em_192f", true, 192, 25, 8, 171, 504, 6, 12, 0, 1⟩
/-- FAEST-EM-256s. -/
def faestEm256s : ParamSet := ⟨"faest_em_256s", true, 256, 22, 6, 218, 696, 8, 14, 0, 1⟩
/-- FAEST-EM-256f. -/
def faestEm256f : ParamSet := ⟨"faest_em_256f", true, 256, 33, 8, 229, 704, 8, 14, 0, 1⟩

/-- Every parameter set of the specification, in the order of Table 3.2. -/
def allParamSets : List ParamSet :=
  [faest128s, faest128f, faest192s, faest192f, faest256s, faest256f,
   faestEm128s, faestEm128f, faestEm192s, faestEm192f, faestEm256s, faestEm256f]

/-- Table 3.2 of the specification, per parameter set: `ℓ`, `n_leafcom`, the public-key and
the signature sizes in bytes. -/
def table32 : List (Nat × Nat × Nat × Nat) :=
  [(960, 3, 32, 4066), (960, 3, 32, 5170), (1728, 3, 48, 9410), (1728, 3, 48, 11738),
   (2208, 3, 48, 16626), (2208, 3, 48, 20856),
   (640, 2, 32, 3466), (640, 2, 32, 4170), (1152, 2, 48, 7874), (1152, 2, 48, 9818),
   (1792, 2, 64, 14554), (1792, 2, 64, 18084)]

/-- The derived witness lengths and leaf-commitment sizes equal Table 3.2. -/
theorem ell_eq_table :
    allParamSets.map (fun p => (p.ell, p.nLeafCom)) = table32.map fun t => (t.1, t.2.1) := by
  -- Evaluation.
  rfl

/-- The derived public-key and signature sizes equal Table 3.2, and every signature size in
bits is a multiple of 8. -/
theorem sizes_eq_table :
    allParamSets.map (fun p => (p.pkBytes, p.sigBytes)) = table32.map (fun t => t.2.2) ∧
      ∀ p ∈ allParamSets, p.sigBits % 8 = 0 := by
  -- Evaluation, and a check of each parameter set.
  refine ⟨rfl, ?_⟩
  simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- The reference implementation's parameters (`meson.build` at tag `v3.0.0`), per parameter
set: `ℓ`, `ℓ_ke`, `ℓ_enc`, the OWF input and output sizes, and the public-key, secret-key and
signature sizes, in bytes. -/
def referenceSizes : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(960, 448, 512, 16, 16, 32, 32, 4066), (960, 448, 512, 16, 16, 32, 32, 5170),
   (1728, 448, 640, 16, 32, 48, 40, 9410), (1728, 448, 640, 16, 32, 48, 40, 11738),
   (2208, 672, 768, 16, 32, 48, 48, 16626), (2208, 672, 768, 16, 32, 48, 48, 20856),
   (640, 128, 512, 16, 16, 32, 32, 3466), (640, 128, 512, 16, 16, 32, 32, 4170),
   (1152, 192, 960, 24, 24, 48, 48, 7874), (1152, 192, 960, 24, 24, 48, 48, 9818),
   (1792, 256, 1536, 32, 32, 64, 64, 14554), (1792, 256, 1536, 32, 32, 64, 64, 18084)]

/-- The derived one-way-function parameters and sizes equal the reference implementation's. -/
theorem owf_eq_reference :
    allParamSets.map (fun p => (p.ell, p.lke, p.lenc, p.owfInputBytes, p.owfOutputBytes,
      p.pkBytes, p.skBytes, p.sigBytes)) = referenceSizes := by
  -- Evaluation.
  rfl

/-- The number of constraints `C` equals Table 3.3 for each security level and variant. -/
theorem constraints_eq_table :
    allParamSets.map ParamSet.constraints =
      [1121, 1121, 1985, 1985, 2537, 2537, 721, 721, 1297, 1297, 2017, 2017] := by
  -- Evaluation.
  rfl

end FAEST
