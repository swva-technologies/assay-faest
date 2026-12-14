/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ProverAlgebra
public import Assay.BinaryField.Algebra

/-!
# The S-box polynomials on bytes

scratch
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Polynomial VCVio.Algorithms.Rijndael

/-- `mulBits` stays below `2^bits`. -/
theorem mulBits_lt {F : BinaryField} (hF : F.WellFormed) {a b : ℕ} (ha : a < 2 ^ F.bits)
    (hb : b < 2 ^ F.bits) : F.mulBits a b < 2 ^ F.bits := (F.mulBits_spec hF ha hb).1

/-- The S-box value with `mulBits`. -/
def sboxValueK (F : BinaryField) (c : Array ℕ) (y : ℕ → ℕ) : ℕ :=
  let p1 (k : ℕ) := F.mulBits (y (2 * k)) (y (2 * k + 1))
  let f1 (k : ℕ) := F.mulBits c[2 * k]! (y (2 * k + 1)) ^^^ F.mulBits c[2 * k + 1]! (y (2 * k))
  let p2 (k : ℕ) := F.mulBits (p1 (2 * k)) (p1 (2 * k + 1))
  let f2 (k : ℕ) := F.mulBits (f1 (2 * k)) (p1 (2 * k + 1)) ^^^
    F.mulBits (f1 (2 * k + 1)) (p1 (2 * k))
  (F.mulBits (f2 0) (p2 1) ^^^ F.mulBits (f2 1) (p2 0)) ^^^ c[8]!

theorem sboxValue_eq_K {F : BinaryField} (hF : F.WellFormed) (c : Array ℕ) (y : ℕ → ℕ)
    (hc : ∀ k : ℕ, c[k]! < 2 ^ F.bits) (hy : ∀ i, y i < 2 ^ F.bits) :
    sboxValue F c y = sboxValueK F c y := by
  have hm : ∀ {a b : ℕ}, a < 2 ^ F.bits → b < 2 ^ F.bits → F.mul a b = F.mulBits a b :=
    fun ha hb => F.mul_eq_mulBits hF ha hb
  have hl : ∀ {a b : ℕ}, a < 2 ^ F.bits → b < 2 ^ F.bits → F.mulBits a b < 2 ^ F.bits :=
    fun ha hb => mulBits_lt hF ha hb
  have hx : ∀ {a b : ℕ}, a < 2 ^ F.bits → b < 2 ^ F.bits → a ^^^ b < 2 ^ F.bits :=
    fun ha hb => Nat.xor_lt_two_pow ha hb
  unfold sboxValue sboxValueK
  simp (maxDischargeDepth := 8) only [hm, hl, hx, hy, hc]


/-! ## Structural versions of VCVio's `GF(2^8)` arithmetic

The kernel cannot unfold `for` loops of other modules, so the checks below run on structural
folds proved equal to VCVio's loops. -/

/-- `gmul` as a fold. -/
def gmulK (a b : UInt8) : UInt8 :=
  ((List.range' 0 8).foldl (fun (s : UInt8 × UInt8 × UInt8) _ =>
    if s.2.2 &&& 1 != 0 then (s.1 ^^^ s.2.1, xtime s.2.1, s.2.2 >>> 1)
    else (s.1, xtime s.2.1, s.2.2 >>> 1)) (0, a, b)).1

/-- `ginv` as a fold. -/
def ginvK (b : UInt8) : UInt8 := (List.range' 0 254).foldl (fun acc _ => gmulK acc b) 1

/-- `sboxEntry` on `ginvK`. -/
def sboxEntryK (b : UInt8) : UInt8 :=
  let s := ginvK b
  s ^^^ rotl8 s 1 ^^^ rotl8 s 2 ^^^ rotl8 s 3 ^^^ rotl8 s 4 ^^^ 0x63

theorem gmul_eq_K (a b : UInt8) : gmul a b = gmulK a b := by
  unfold gmul gmulK
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, Assay.ite_pure_yield]
  rfl

theorem ginv_eq_K (b : UInt8) : ginv b = ginvK b := by
  unfold ginv ginvK
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, gmul_eq_K]
  rfl

theorem sub_eq_K (b : UInt8) : sub b = sboxEntryK b := by
  unfold sub sbox
  rw [getElem!_pos _ b.toNat (by simpa using b.toNat_lt), Array.getElem_map, Array.getElem_range]
  simp [sboxEntry, sboxEntryK, ginv_eq_K]

/-! ## Structural versions of the field computations -/

theorem foldl_congr_mem {α β : Type} {f g : α → β → α} :
    ∀ (l : List β) (init : α), (∀ b ∈ l, ∀ a, f a b = g a b) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | b :: l, init, h => by
    rw [List.foldl_cons, List.foldl_cons, h b (by simp) init]
    exact foldl_congr_mem l _ fun b' hb' a => h b' (by simp [hb']) a

/-- `mulPow` on `mulBits`. -/
def mulPowK (F : BinaryField) (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => F.mulBits (mulPowK F a n) a

/-- The conjugate values on `mulBits`. -/
def conjK (F : BinaryField) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | n + 1 => let w := conjK F v n; F.mulBits w w

/-- The byte embedding on `mulBits`. -/
def byteCombineK (p : ParamSet) (b : ℕ) : ℕ :=
  (List.range 32).foldl (fun acc i =>
    acc ^^^ p.field.mulBits ((b >>> i) % 2) (mulPowK p.field p.betaRoot i)) 0

theorem one_lt_two_pow {F : BinaryField} (hF : F.WellFormed) : 1 < 2 ^ F.bits :=
  Nat.one_lt_two_pow (by have := hF.1; omega)

theorem mulPow_eq_K {F : BinaryField} (hF : F.WellFormed) {a : ℕ} (ha : a < 2 ^ F.bits) :
    ∀ n, mulPow F a n < 2 ^ F.bits ∧ mulPow F a n = mulPowK F a n
  | 0 => ⟨one_lt_two_pow hF, rfl⟩
  | n + 1 => by
    obtain ⟨hl, he⟩ := mulPow_eq_K hF ha n
    exact ⟨F.mul_lt hF _ _, by rw [mulPow, mulPowK, F.mul_eq_mulBits hF hl ha, he]⟩

theorem conjValue_eq_K {F : BinaryField} (hF : F.WellFormed) {v : ℕ} (hv : v < 2 ^ F.bits) :
    ∀ n, conjValue F v n < 2 ^ F.bits ∧ conjValue F v n = conjK F v n
  | 0 => ⟨hv, rfl⟩
  | n + 1 => by
    obtain ⟨hl, he⟩ := conjValue_eq_K hF hv n
    refine ⟨?_, ?_⟩
    · simp only [conjValue, Function.iterate_succ_apply']; exact F.mul_lt hF _ _
    · simp only [conjValue] at hl he
      simp only [conjValue, Function.iterate_succ_apply']
      rw [F.mul_eq_mulBits hF hl hl, he]; rfl

theorem bit_lt {F : BinaryField} (hF : F.WellFormed) (b i : ℕ) : (b >>> i) % 2 < 2 ^ F.bits :=
  lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by have := one_lt_two_pow hF; omega)

theorem foldl_xor_lt {N : ℕ} (g : ℕ → ℕ) (hg : ∀ i, g i < 2 ^ N) :
    ∀ (l : List ℕ) (a : ℕ), a < 2 ^ N → l.foldl (fun acc i => acc ^^^ g i) a < 2 ^ N
  | [], _, ha => ha
  | i :: l, a, ha => foldl_xor_lt g hg l _ (Nat.xor_lt_two_pow ha (hg i))

theorem byteCombineBits_eq_K {p : ParamSet} (hp : p ∈ allParamSets) (b : ℕ) :
    p.byteCombineBits b < 2 ^ p.field.bits ∧ p.byteCombineBits b = byteCombineK p b := by
  have hF := field_wellFormed hp
  have hβ := (aesModulusAt_betaRoot p hp).1
  refine ⟨foldl_xor_lt _ (fun i => p.field.mul_lt hF _ _) _ _ (by simp), ?_⟩
  unfold ParamSet.byteCombineBits ParamSet.byteCombine byteCombineK
  refine foldl_congr_mem _ _ fun i hi _ => ?_
  have hi : i < 8 := List.mem_range.1 hi
  rw [getElem!_byteBits b hi, ParamSet.betaPowers, getElem!_map_range _ hi,
    p.field.mul_eq_mulBits hF (bit_lt hF b i) (mulPow_eq_K hF hβ i).1, (mulPow_eq_K hF hβ i).2]

end FAEST

namespace FAEST
/-- The S-box check of one byte: the S-box polynomial at the embedded byte is the embedded
S-box output. -/
def sboxByteOk (p : ParamSet) (x : ℕ) : Bool :=
  sboxValueK p.field p.sboxConstants (conjK p.field (byteCombineK p x)) ==
    byteCombineK p (sboxEntryK x.toUInt8).toNat

end FAEST
