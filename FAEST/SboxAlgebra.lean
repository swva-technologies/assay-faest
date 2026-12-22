/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ProverAlgebra
public import Assay.BinaryField.Algebra
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

/-!
# The S-box polynomials on bytes

The prover's degree-7 polynomials for the AES S-box, evaluated on embedded bytes: structural
mirrors of VCVio's byte multiplication and inversion (`gmulK`, `ginvK`) that the kernel can
evaluate; the S-box polynomial's value is the embedded `S(x)` (`elem_sboxValue`, checked on a basis
of the affine map's linear part); the inverse S-box polynomial's value is the embedded `t` exactly
when its input is the inverse-affine image of `S(t)` (`elem_invSboxValue_eq_iff`).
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

/-- `sboxValue` equals its structural mirror `sboxValueK` on reduced inputs. -/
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

/-- VCVio's byte multiplication equals its structural mirror `gmulK`. -/
theorem gmul_eq_K (a b : UInt8) : gmul a b = gmulK a b := by
  unfold gmul gmulK
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, Assay.ite_pure_yield]
  rfl

/-- VCVio's byte inversion equals its structural mirror `ginvK`. -/
theorem ginv_eq_K (b : UInt8) : ginv b = ginvK b := by
  unfold ginv ginvK
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, gmul_eq_K]
  rfl

/-- VCVio's S-box equals its structural mirror `sboxEntryK`. -/
theorem sub_eq_K (b : UInt8) : sub b = sboxEntryK b := by
  unfold sub sbox
  rw [getElem!_pos _ b.toNat (by simpa using b.toNat_lt), Array.getElem_map, Array.getElem_range]
  simp [sboxEntry, sboxEntryK, ginv_eq_K]

/-! ## `gmul` and `ginv` are multiplication and inversion in `F_{2^8}` -/

/-- `xtime` is multiplication by `x` in `F_{2^8}` on every byte (checked on every byte). -/
theorem xtime_all : (List.range 256).all
    (fun x => (xtime x.toUInt8).toNat == field8.mulBits x 2) = true := by decide +kernel

/-- `xtime` as multiplication by `2` in `field8`. -/
theorem toNat_xtime (b : UInt8) : (xtime b).toNat = field8.mulBits b.toNat 2 := by
  have h := List.all_eq_true.1 xtime_all b.toNat (List.mem_range.2 b.toNat_lt)
  simpa using h

/-- A byte lies below `2 ^ 8`. -/
theorem lt_field8 (b : UInt8) : b.toNat < 2 ^ field8.bits := b.toNat_lt

/-- `xtime` is multiplication by the image of `2` in `F_{2^8}`. -/
theorem elem_xtime (b : UInt8) :
    field8.elem (xtime b).toNat = field8.elem b.toNat * field8.elem 2 := by
  rw [toNat_xtime, ← field8.mul_eq_mulBits field8_wellFormed (lt_field8 b) (by decide),
    field8.elem_mul field8_wellFormed]

/-- The low bit of a byte, as a decision. -/
theorem and_one_ne_zero (y : UInt8) : (y &&& 1 != 0) = decide (y.toNat % 2 = 1) := by
  have : (y &&& 1).toNat = y.toNat % 2 := by simp [UInt8.toNat_and, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one y.toNat with h | h
  · have : y &&& 1 = 0 := UInt8.toNat_inj.1 (by simp [this, h])
    simp [this, h]
  · have : y &&& 1 ≠ 0 := fun h0 => by
      have := congrArg UInt8.toNat h0; simp_all
    simp [this, h]

/-- The embedding of the low `k + 1` bits splits off bit `k`. -/
theorem elem_mod_two_pow_succ (F : BinaryField) (b k : ℕ) :
    F.elem (b % 2 ^ (k + 1)) = F.elem (b % 2 ^ k) + F.elem ((b >>> k) % 2) * F.elem 2 ^ k := by
  have h1 : b % 2 ^ (k + 1) % 2 ^ k = b % 2 ^ k :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k))
  have h2 : (b % 2 ^ (k + 1)) >>> k = (b >>> k) % 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ, Nat.mod_mul_right_div_self]
  have := toPoly_split (b % 2 ^ (k + 1)) k
  rw [h1, h2] at this
  simp only [elem, this, toPoly_two, map_add, map_mul, map_pow]
  ring

/-- One step of `gmulK`. -/
def gmulStep (s : UInt8 × UInt8 × UInt8) : UInt8 × UInt8 × UInt8 :=
  if s.2.2 &&& 1 != 0 then (s.1 ^^^ s.2.1, xtime s.2.1, s.2.2 >>> 1)
  else (s.1, xtime s.2.1, s.2.2 >>> 1)

/-- The invariant of `gmulK`'s loop: after `k` steps the multiplier is shifted by `k` and the
accumulated product is the product with its low `k` bits. -/
theorem gmulK_invariant (a b : UInt8) (k : ℕ) :
    ((List.range' 0 k).foldl (fun s _ => gmulStep s) (0, a, b)).2.2.toNat = b.toNat >>> k ∧
    field8.elem ((List.range' 0 k).foldl (fun s _ => gmulStep s) (0, a, b)).2.1.toNat =
      field8.elem a.toNat * field8.elem 2 ^ k ∧
    field8.elem ((List.range' 0 k).foldl (fun s _ => gmulStep s) (0, a, b)).1.toNat =
      field8.elem a.toNat * field8.elem (b.toNat % 2 ^ k) := by
  induction k with
  | zero => simp [field8.elem_zero, Nat.mod_one]
  | succ k ih =>
    obtain ⟨hy, hx, hacc⟩ := ih
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range' 0 k).foldl (fun s _ => gmulStep s) (0, a, b) = s at hy hx hacc
    obtain ⟨acc, x, y⟩ := s
    simp only at hy hx hacc
    have hy' : (y >>> 1).toNat = b.toNat >>> (k + 1) := by
      simp [UInt8.toNat_shiftRight, hy, Nat.shiftRight_add]
    rw [elem_mod_two_pow_succ, mul_add]
    unfold gmulStep
    simp only [and_one_ne_zero, hy]
    rcases Nat.mod_two_eq_zero_or_one (b.toNat >>> k) with h | h
    · simp [h, hy', elem_xtime, hx, hacc, field8.elem_zero, pow_succ, mul_assoc]
    · simp [h, hy', elem_xtime, hx, hacc, field8.elem_one, pow_succ, mul_assoc,
        UInt8.toNat_xor, field8.elem_xor]

/-- **`gmulK` is multiplication in `F_{2^8}`.** -/
theorem elem_gmulK (a b : UInt8) :
    field8.elem (gmulK a b).toNat = field8.elem a.toNat * field8.elem b.toNat := by
  have := (gmulK_invariant a b 8).2.2
  rw [Nat.mod_eq_of_lt b.toNat_lt] at this
  rw [← this]
  rfl

/-- `ginvK` is the 254th power in `F_{2^8}`. -/
theorem elem_ginvK_pow (b : UInt8) :
    field8.elem (ginvK b).toNat = field8.elem b.toNat ^ 254 := by
  have key : ∀ n, field8.elem ((List.range' 0 n).foldl (fun acc _ => gmulK acc b) 1).toNat =
      field8.elem b.toNat ^ n := by
    intro n
    induction n with
    | zero => simp [field8.elem_one]
    | succ n ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, elem_gmulK, ih,
        pow_succ]
  exact key 254

/-- `F_{2^8}`'s modulus is irreducible, so its quotient is a field. -/
instance fact_irreducible_field8 : Fact (Irreducible field8.modulus) := ⟨irreducible_field8⟩

/-- **`ginvK` is inversion in `F_{2^8}`** (zero to zero). -/
theorem elem_ginvK (b : UInt8) : field8.elem (ginvK b).toNat = (field8.elem b.toNat)⁻¹ := by
  have := (AdjoinRoot.powerBasis' (field8.modulus_monic field8_wellFormed)).finite
  have : Finite (AdjoinRoot field8.modulus) := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite (AdjoinRoot field8.modulus)
  have hcard : Fintype.card (AdjoinRoot field8.modulus) = 256 := by
    rw [← Nat.card_eq_fintype_card, field8.natCard_quotient field8_wellFormed]; rfl
  rw [elem_ginvK_pow]
  by_cases h : field8.elem b.toNat = 0
  · simp [h]
  · have h1 := FiniteField.pow_card_sub_one_eq_one _ h
    rw [hcard] at h1
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact h1


/-! ## Structural versions of the field computations -/

/-- Two folds agree when their step functions agree on the list's elements. -/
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
  (List.range 8).foldl (fun acc i =>
    acc ^^^ p.field.mulBits ((b >>> i) % 2) (mulPowK p.field p.betaRoot i)) 0

/-- A well-formed field has more than one element. -/
theorem one_lt_two_pow {F : BinaryField} (hF : F.WellFormed) : 1 < 2 ^ F.bits :=
  Nat.one_lt_two_pow (by have := hF.1; omega)

/-- `mulPow` stays reduced and equals its structural mirror `mulPowK`. -/
theorem mulPow_eq_K {F : BinaryField} (hF : F.WellFormed) {a : ℕ} (ha : a < 2 ^ F.bits) :
    ∀ n, mulPow F a n < 2 ^ F.bits ∧ mulPow F a n = mulPowK F a n
  | 0 => ⟨one_lt_two_pow hF, rfl⟩
  | n + 1 => by
    obtain ⟨hl, he⟩ := mulPow_eq_K hF ha n
    exact ⟨F.mul_lt hF _ _, by rw [mulPow, mulPowK, F.mul_eq_mulBits hF hl ha, he]⟩

/-- `conjValue` stays reduced and equals its structural mirror `conjK`. -/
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

/-- A bit lies below the field's size. -/
theorem bit_lt {F : BinaryField} (hF : F.WellFormed) (b i : ℕ) : (b >>> i) % 2 < 2 ^ F.bits :=
  lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by have := one_lt_two_pow hF; omega)

/-- A fold of XORs of reduced values stays reduced. -/
theorem foldl_xor_lt {N : ℕ} (g : ℕ → ℕ) (hg : ∀ i, g i < 2 ^ N) :
    ∀ (l : List ℕ) (a : ℕ), a < 2 ^ N → l.foldl (fun acc i => acc ^^^ g i) a < 2 ^ N
  | [], _, ha => ha
  | i :: l, _, ha => foldl_xor_lt g hg l _ (Nat.xor_lt_two_pow ha (hg i))

/-- `byteCombineBits` stays reduced and equals its structural mirror `byteCombineK`. -/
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

/-! ## The S-box on a basis -/

/-- The linear part of the S-box's affine map: `s` XOR its rotations by 1 to 4. -/
def affineLin (s : UInt8) : UInt8 := s ^^^ rotl8 s 1 ^^^ rotl8 s 2 ^^^ rotl8 s 3 ^^^ rotl8 s 4

/-- The linearized polynomial of the S-box constants, on field elements as naturals. -/
def linK (p : ParamSet) (v : ℕ) : ℕ :=
  (List.range 8).foldl (fun acc i => acc ^^^ p.field.mulBits p.sboxConstants[i]! (conjK p.field v i)) 0

/-- The S-box polynomial's basis check: the linearized polynomial maps the embedded `2^k` to the
embedded affine image of `2^k`, and the constant term is the embedded `0x63`. -/
def sboxBasisOk (p : ParamSet) : Bool :=
  (List.range 8).all (fun k => linK p (byteCombineK p (2 ^ k)) ==
      byteCombineK p (affineLin (2 ^ k : ℕ).toUInt8).toNat) &&
    p.sboxConstants[8]! == byteCombineK p 0x63 &&
    (List.range 9).all (fun i => decide (p.sboxConstants[i]! < 2 ^ p.field.bits))

/-- The basis check depends only on `λ`. -/
theorem sboxBasisOk_congr {p q : ParamSet} (h : p.lambda = q.lambda) :
    sboxBasisOk p = sboxBasisOk q := by
  unfold sboxBasisOk linK byteCombineK ParamSet.field ParamSet.betaRoot ParamSet.sboxConstants
  rw [h]

/-- The basis check holds for `λ = 128, 192, 256` (checked by the kernel). -/
theorem sboxBasisOk_three : ∀ p ∈ [faest128s, faest192s, faest256s],
    sboxBasisOk p = true := by decide +kernel

/-- The basis check holds for every parameter set. -/
theorem sboxBasisOk_all {p : ParamSet} (hp : p ∈ allParamSets) : sboxBasisOk p = true := by
  rcases lambda_cases p hp with h | h | h
  · rw [sboxBasisOk_congr (q := faest128s) (h.trans rfl)]
    exact sboxBasisOk_three _ (by simp)
  · rw [sboxBasisOk_congr (q := faest192s) (h.trans rfl)]
    exact sboxBasisOk_three _ (by simp)
  · rw [sboxBasisOk_congr (q := faest256s) (h.trans rfl)]
    exact sboxBasisOk_three _ (by simp)

/-! ## The S-box polynomial computes the S-box -/

/-- Every byte is the XOR of its bits times powers of two (checked by the kernel). -/
theorem byte_bits_all : (List.range 256).all (fun g =>
    g == (List.range 8).foldl (fun acc k => acc ^^^ (g >>> k) % 2 * 2 ^ k) 0) = true := by
  decide +kernel

/-- `affineLin` is the XOR of its values on the bits (checked by the kernel). -/
theorem affineLin_bits_all : (List.range 256).all (fun g =>
    (affineLin g.toUInt8).toNat == (List.range 8).foldl
      (fun acc k => acc ^^^ (g >>> k) % 2 * (affineLin (2 ^ k : ℕ).toUInt8).toNat) 0) = true := by
  decide +kernel

/-- The embedding of a bit times `A` is the product of the embeddings. -/
theorem elem_bit_mul (F : BinaryField) (b k A : ℕ) :
    F.elem ((b >>> k) % 2 * A) = F.elem ((b >>> k) % 2) * F.elem A := by
  rcases Nat.mod_two_eq_zero_or_one (b >>> k) with h | h <;> simp [h, F.elem_zero, F.elem_one]

/-- A byte embedded in `F_{2^8}` is the sum of its bits times the powers of `2`. -/
theorem elem_byte_bits (g : UInt8) :
    field8.elem g.toNat = ∑ k ∈ Finset.range 8,
      field8.elem ((g.toNat >>> k) % 2) * field8.elem (2 ^ k) := by
  have h := List.all_eq_true.1 byte_bits_all g.toNat (List.mem_range.2 g.toNat_lt)
  have h' : g.toNat = (List.range 8).foldl (fun acc k => acc ^^^ (g.toNat >>> k) % 2 * 2 ^ k) 0 := by
    simpa using h
  conv_lhs => rw [h']
  rw [field8.elem_foldl_xor, field8.elem_zero, zero_add]
  simp only [elem_bit_mul]

/-- The affine map's linear part is `F_2`-linear on bytes, as a sum over the bits. -/
theorem elem_affineLin (g : UInt8) :
    field8.elem (affineLin g).toNat = ∑ k ∈ Finset.range 8,
      field8.elem ((g.toNat >>> k) % 2) * field8.elem (affineLin (2 ^ k : ℕ).toUInt8).toNat := by
  have h := List.all_eq_true.1 affineLin_bits_all g.toNat (List.mem_range.2 g.toNat_lt)
  simp only [beq_iff_eq] at h
  rw [show g.toNat.toUInt8 = g by simp] at h
  rw [h, field8.elem_foldl_xor, field8.elem_zero, zero_add]
  simp only [elem_bit_mul]

/-- The byte embedding maps a bit to the same bit. -/
theorem byteEmbedding_bit {p : ParamSet} (hp : p ∈ allParamSets) (b k : ℕ) :
    byteEmbedding hp (field8.elem ((b >>> k) % 2)) = p.field.elem ((b >>> k) % 2) := by
  rcases Nat.mod_two_eq_zero_or_one (b >>> k) with h | h <;>
    simp [h, BinaryField.elem_zero, BinaryField.elem_one]

/-- The conjugate values, read in the quotient, are the powers `v ^ 2^i`. -/
theorem elem_conjValue {F : BinaryField} (hF : F.WellFormed) (v i : ℕ) :
    F.elem (conjValue F v i) = F.elem v ^ 2 ^ i := by
  induction i with
  | zero => simp [conjValue]
  | succ i ih =>
    simp only [conjValue, Function.iterate_succ_apply'] at ih ⊢
    rw [F.elem_mul hF, ih, ← sq, ← pow_mul, pow_succ]

/-- The S-box polynomial's value, read in the quotient: `Σ cᵢ v^(255 - 2^i) + c₈`. -/
theorem elem_sboxValue_conj {F : BinaryField} (hF : F.WellFormed) (c : Array ℕ) (v : ℕ) :
    F.elem (sboxValue F c (conjValue F v)) =
      ∑ i ∈ Finset.range 8, F.elem c[i]! * F.elem v ^ (255 - 2 ^ i) + F.elem c[8]! := by
  unfold sboxValue
  simp only [F.elem_xor, F.elem_mul hF, elem_conjValue hF, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  ring


/-- A byte lies below 256. -/
theorem toNat_lt_256 (b : UInt8) : b.toNat < 256 := b.toNat_lt

/-- The basis check, as statements about `linK`, `byteCombineK` and the S-box constants. -/
theorem sboxBasisOk_spec {p : ParamSet} (hp : p ∈ allParamSets) :
    (∀ k < 8, linK p (byteCombineK p (2 ^ k)) =
      byteCombineK p (affineLin (2 ^ k : ℕ).toUInt8).toNat) ∧
    p.sboxConstants[8]! = byteCombineK p 0x63 ∧
    ∀ i < 9, p.sboxConstants[i]! < 2 ^ p.field.bits := by
  have h := sboxBasisOk_all hp
  simp only [sboxBasisOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `linK` is the linearized polynomial `∑ c_i v^{2^i}` in the field. -/
theorem elem_linK {p : ParamSet} (hp : p ∈ allParamSets) {v : ℕ} (hv : v < 2 ^ p.field.bits) :
    p.field.elem (linK p v) =
      ∑ i ∈ Finset.range 8, p.field.elem p.sboxConstants[i]! * p.field.elem v ^ 2 ^ i := by
  have hF := field_wellFormed hp
  have hc := (sboxBasisOk_spec hp).2.2
  unfold linK
  rw [p.field.elem_foldl_xor, p.field.elem_zero, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨hl, he⟩ := conjValue_eq_K hF hv i
  rw [← he, (p.field.mulBits_spec hF (hc i (by omega)) hl).2, elem_conjValue hF]

/-- The linearized polynomial maps the embedded `2^k` to the embedded affine image of `2^k`. -/
theorem sbox_basis {p : ParamSet} (hp : p ∈ allParamSets) {k : ℕ} (hk : k < 8) :
    ∑ i ∈ Finset.range 8, p.field.elem p.sboxConstants[i]! *
        byteEmbedding hp (field8.elem (2 ^ k)) ^ 2 ^ i =
      byteEmbedding hp (field8.elem (affineLin (2 ^ k : ℕ).toUInt8).toNat) := by
  have h2k : 2 ^ k < 256 := by interval_cases k <;> decide
  obtain ⟨hlt, heq⟩ := byteCombineBits_eq_K hp (2 ^ k)
  rw [← elem_byteCombineBits hp h2k, ← elem_byteCombineBits hp (toNat_lt_256 _), ← elem_linK hp hlt,
    heq, (sboxBasisOk_spec hp).1 k hk, (byteCombineBits_eq_K hp _).2]

/-- Every nonzero element of `F_{2^8}` has order dividing 255. -/
theorem pow_255_field8 (e : AdjoinRoot field8.modulus) (he : e ≠ 0) : e ^ 255 = 1 := by
  have := (AdjoinRoot.powerBasis' (field8.modulus_monic field8_wellFormed)).finite
  have : Finite (AdjoinRoot field8.modulus) := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite (AdjoinRoot field8.modulus)
  have hcard : Fintype.card (AdjoinRoot field8.modulus) = 256 := by
    rw [← Nat.card_eq_fintype_card, field8.natCard_quotient field8_wellFormed]; rfl
  have h1 := FiniteField.pow_card_sub_one_eq_one _ he
  rwa [hcard] at h1

/-- `e^(255 - 2^i) = (e^254)^(2^i)` in `F_{2^8}`. -/
theorem pow_field8 (e : AdjoinRoot field8.modulus) {i : ℕ} (hi : i < 8) :
    e ^ (255 - 2 ^ i) = (e ^ 254) ^ 2 ^ i := by
  by_cases he : e = 0
  · subst he
    rw [zero_pow (by interval_cases i <;> decide), zero_pow (by decide), zero_pow (by positivity)]
  · rw [← pow_mul, show 254 * 2 ^ i = 255 * (2 ^ i - 1) + (255 - 2 ^ i) by
      interval_cases i <;> rfl, pow_add, pow_mul, pow_255_field8 e he, one_pow, one_mul]

/-- In characteristic two, a sum of `c_i` times the `2^i`-th power of a sum of bits times `z_k`
distributes over the bits. -/
theorem sum_mul_sum_pow_two_pow {K : Type} [CommRing K] [CharP K 2] (c b z : ℕ → K)
    (hb : ∀ k, b k = 0 ∨ b k = 1) (n m : ℕ) :
    ∑ i ∈ Finset.range n, c i * (∑ k ∈ Finset.range m, b k * z k) ^ 2 ^ i =
      ∑ k ∈ Finset.range m, b k * ∑ i ∈ Finset.range n, c i * z k ^ 2 ^ i := by
  simp_rw [sum_pow_char_pow, mul_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rcases hb k with h | h <;> simp [h]

/-- **The S-box polynomial's value is the embedded `S(x)`** at the conjugates of the embedded byte
`x`. -/
theorem elem_sboxValue {p : ParamSet} (hp : p ∈ allParamSets) (x : UInt8) :
    p.field.elem (sboxValue p.field p.sboxConstants (conjValue p.field (p.byteCombineBits x.toNat))) =
      p.field.elem (p.byteCombineBits (sub x).toNat) := by
  have hF := field_wellFormed hp
  let := Fact.mk (irreducible_field hp)
  have : CharP (AdjoinRoot p.field.modulus) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  rw [elem_sboxValue_conj hF, elem_byteCombineBits hp (toNat_lt_256 x),
    elem_byteCombineBits hp (toNat_lt_256 _)]
  have h1 : ∀ i ∈ Finset.range 8, p.field.elem p.sboxConstants[i]! *
      byteEmbedding hp (field8.elem x.toNat) ^ (255 - 2 ^ i) =
      p.field.elem p.sboxConstants[i]! * byteEmbedding hp (field8.elem (ginvK x).toNat) ^ 2 ^ i := by
    intro i hi
    rw [← map_pow, ← map_pow, elem_ginvK_pow, pow_field8 _ (Finset.mem_range.1 hi)]
  rw [Finset.sum_congr rfl h1, elem_byte_bits (ginvK x), map_sum]
  simp only [map_mul, byteEmbedding_bit hp]
  rw [sum_mul_sum_pow_two_pow _ _ _ (fun k => by
    rcases Nat.mod_two_eq_zero_or_one ((ginvK x).toNat >>> k) with h | h <;>
      simp [h, BinaryField.elem_zero, BinaryField.elem_one])]
  rw [Finset.sum_congr rfl fun k hk => by rw [sbox_basis hp (Finset.mem_range.1 hk)]]
  have h63 : p.field.elem p.sboxConstants[8]! = byteEmbedding hp (field8.elem 0x63) := by
    rw [(sboxBasisOk_spec hp).2.1, ← (byteCombineBits_eq_K hp _).2, elem_byteCombineBits hp (by decide)]
  rw [h63, sub_eq_K, show sboxEntryK x = affineLin (ginvK x) ^^^ 0x63 from rfl, UInt8.toNat_xor,
    field8.elem_xor, map_add, elem_affineLin, map_sum]
  simp only [map_mul, byteEmbedding_bit hp]
  rfl

/-! ## The inverse S-box polynomial -/

/-- The inverse of the AES affine map: `s ↦ rotl s 1 ⊕ rotl s 3 ⊕ rotl s 6 ⊕ 0x05`. -/
def invAffineByte (s : UInt8) : UInt8 := rotl8 s 1 ^^^ rotl8 s 3 ^^^ rotl8 s 6 ^^^ 0x05

/-- `invAffineByte` inverts the affine map on every byte (checked by the kernel). -/
theorem invAffineByte_all : (List.range 256).all (fun g =>
    invAffineByte (affineLin g.toUInt8 ^^^ 0x63) == g.toUInt8) = true := by decide +kernel

/-- The inverse affine image of `S(t)` is the inverse of `t`. -/
theorem invAffineByte_sub (t : UInt8) : invAffineByte (sub t) = ginvK t := by
  have h := List.all_eq_true.1 invAffineByte_all (ginvK t).toNat (List.mem_range.2 (ginvK t).toNat_lt)
  simp only [beq_iff_eq] at h
  rw [sub_eq_K, show sboxEntryK t = affineLin (ginvK t) ^^^ 0x63 from rfl]
  simpa using h

/-- The inverse S-box polynomial at the conjugates of `v` is `v ^ 254`. -/
theorem elem_invSboxValue_conj {F : BinaryField} (hF : F.WellFormed) (v : ℕ) :
    F.elem (invSboxValue F (conjValue F v)) = F.elem v ^ 254 := by
  simp only [invSboxValue, List.range', List.foldl, F.elem_mul hF, elem_conjValue hF]
  ring

/-- `(e^254)^254 = e` in `F_{2^8}`. -/
theorem pow_254_pow_254_field8 (e : AdjoinRoot field8.modulus) : (e ^ 254) ^ 254 = e := by
  by_cases he : e = 0
  · subst he; simp
  · rw [← pow_mul, show 254 * 254 = 255 * 253 + 1 by rfl, pow_add, pow_mul, pow_255_field8 e he,
      one_pow, one_mul, pow_one]

/-- The inverse S-box polynomial at the embedded inverse-affine image of `S(t)` is `t`. -/
theorem elem_invSboxValue {p : ParamSet} (hp : p ∈ allParamSets) (t : UInt8) :
    p.field.elem (invSboxValue p.field
        (conjValue p.field (p.byteCombineBits (invAffineByte (sub t)).toNat))) =
      p.field.elem (p.byteCombineBits t.toNat) := by
  rw [elem_invSboxValue_conj (field_wellFormed hp), elem_byteCombineBits hp (toNat_lt_256 _),
    elem_byteCombineBits hp (toNat_lt_256 _), ← map_pow, invAffineByte_sub, elem_ginvK_pow,
    pow_254_pow_254_field8]

/-- `invAffineByte` inverts the S-box's affine map on every byte (checked by the kernel). -/
theorem affine_invAffineByte_all : (List.range 256).all (fun s =>
    affineLin (invAffineByte s.toUInt8) ^^^ 0x63 == s.toUInt8) = true := by decide +kernel

/-- The inverse affine map is injective. -/
theorem invAffineByte_injective : Function.Injective invAffineByte := by
  -- It has the affine map as a left inverse.
  have h : ∀ s : UInt8, affineLin (invAffineByte s) ^^^ 0x63 = s := fun s => by
    have := List.all_eq_true.1 affine_invAffineByte_all s.toNat (List.mem_range.2 s.toNat_lt)
    simpa using this
  intro a b hab
  rw [← h a, ← h b, hab]

/-- A byte lies below the size of `F_{2^8}`. -/
theorem toNat_lt_field8 (b : UInt8) : b.toNat < 2 ^ field8.bits := b.toNat_lt

/-- `ginvK` is an involution. -/
theorem ginvK_ginvK (b : UInt8) : ginvK (ginvK b) = b := by
  -- Its image is `x ↦ x^254`, and `(x^254)^254 = x` in `F_{2^8}`.
  apply UInt8.toNat_inj.1
  refine field8.elem_inj field8_wellFormed (toNat_lt_field8 _) (toNat_lt_field8 _) ?_
  rw [elem_ginvK_pow, elem_ginvK_pow, pow_254_pow_254_field8]

/-- **The inverse S-box polynomial's value is the embedded `t` exactly when its input is the
inverse-affine image of `S(t)`**: the soundness of one S-box constraint. -/
theorem elem_invSboxValue_eq_iff {p : ParamSet} (hp : p ∈ allParamSets) (y t : UInt8) :
    p.field.elem (invSboxValue p.field (conjValue p.field (p.byteCombineBits y.toNat))) =
        p.field.elem (p.byteCombineBits t.toNat) ↔ y = invAffineByte (sub t) := by
  -- Both sides through the embedding: `y^254 = t` in `F_{2^8}`, that is `y = t^254`.
  rw [elem_invSboxValue_conj (field_wellFormed hp), elem_byteCombineBits hp (toNat_lt_256 _),
    elem_byteCombineBits hp (toNat_lt_256 _), ← map_pow, invAffineByte_sub, ← elem_ginvK_pow]
  constructor
  · intro h
    have h' := field8.elem_inj field8_wellFormed (toNat_lt_field8 _) (toNat_lt_field8 _)
      (byteEmbedding_injective hp h)
    rw [← UInt8.toNat_inj.1 h', ginvK_ginvK]
  · rintro rfl
    rw [ginvK_ginvK]

end FAEST
