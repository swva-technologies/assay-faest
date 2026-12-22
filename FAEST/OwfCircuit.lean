/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.SboxAlgebra
public import FAEST.Witness
public import FAEST.Prover

/-!
# The encryption constraints are AES rounds

The one-way function's encryption constraints (`encConstraints`) read on bytes, for one block:
the bit-level wire operations (XOR, extraction, byte permutation, the inverse affine map, the
bitwise MixColumns) compute their byte-level counterparts; a round's S-box constraint holds
exactly when the witness's state is the AES state (`round_holds_iff`); the constraints hold on the
honest states (`encConstraints_holds`) and, conversely, force the output to be AES of the input
(`encConstraints_sound`). It also records the witness's states (`data_recordedStates`) and the AES
key schedule's recurrence (`expandKey_spec_aux`).
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Polynomial VCVio.Algorithms.Rijndael


/-- The constraints of byte `j` of one round pair. -/
def encSboxes {σ : Type} (ctx : ProverCtx) (sink : ConstraintSink σ) (z : σ) (s : Wires)
    (st7 : Array Poly) (nb : ℕ) : σ :=
  (List.range' 0 nb).foldl (fun z j => sink.deg7 z ((ctx.invSbox s j).add st7[j]!)) z

/-- One round pair of `encConstraints`. -/
def encStep {σ : Type} (p : ParamSet) (ctx : ProverCtx) (sink : ConstraintSink σ)
    (output w k : Wires) (zs : σ × Wires) (r : ℕ) : σ × Wires :=
  let nst := p.nst
  let nb := 4 * nst
  let bits := 32 * nst
  let rk (i : Nat) := k.extract (bits * i) bits
  let state := zs.2
  let sb := (Array.range nb).map fun j => ctx.sbox state j
  let sr := (Array.range nb).map fun i => sb[shiftSource nst (i / 4) (i % 4)]!
  let mc := ctx.mixColumns sr nst
  let kr := rk (2 * r + 1)
  let st7 := (Array.range nb).map fun j => mc[j]!.add (Poly.shift 6 (ctx.conjugates kr j)[0]!)
  let last := r = p.rounds / 2 - 1
  let sTilde := if last then output.xor (rk p.rounds) else w.extract (bits * r) bits
  let sdd := sTilde.permuteBytes nb fun i => invShiftSource nst (i / 4) (i % 4)
  let s := invAffine sdd nb
  let z := encSboxes ctx sink zs.1 s st7 nb
  if !last then (z, (bitwiseMixColumns sTilde nst).xor (rk (2 * r + 2))) else (z, state)

/-- The encryption constraints as a fold of `encStep` over the round pairs, after the S-boxes of
the last state. -/
theorem encConstraints_eq {σ : Type} (p : ParamSet) (ctx : ProverCtx) (sink : ConstraintSink σ)
    (z : σ) (input output w k : Wires) :
    p.encConstraints ctx sink z input output w k =
      ((List.range' 0 (p.rounds / 2)).foldl (encStep p ctx sink output w k)
        (z, input.xor (k.extract 0 (32 * p.nst)))).1 := by
  unfold ParamSet.encConstraints encStep encSboxes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, Nat.mul_zero]
  rfl


/-- The bits of a byte array, eight per byte, least significant first. -/
def bytesBits (B : Array UInt8) : Array ℕ :=
  (Array.range (8 * B.size)).map fun i => (B[i / 8]!.toNat >>> (i % 8)) % 2

/-- Bit `i` of an XOR is the XOR of the bits `i`. -/
theorem bit_xor (a b i : ℕ) : ((a ^^^ b) >>> i) % 2 = (a >>> i) % 2 ^^^ (b >>> i) % 2 := by
  rw [Nat.shiftRight_xor_distrib, show (2 : ℕ) = 2 ^ 1 from rfl, Nat.xor_mod_two_pow]

/-- `bytesBits B` has eight bits per byte. -/
theorem size_bytesBits (B : Array UInt8) : (bytesBits B).size = 8 * B.size := by
  simp [bytesBits]

/-- Bit `i` of `bytesBits B` is bit `i % 8` of byte `i / 8`. -/
theorem getElem!_bytesBits (B : Array UInt8) {i : ℕ} (hi : i < 8 * B.size) :
    (bytesBits B)[i]! = (B[i / 8]!.toNat >>> (i % 8)) % 2 := by
  rw [bytesBits, getElem!_map_range _ hi]

/-- Two arrays of naturals of the same size that agree under `getElem!` below it are equal. -/
theorem getElem!_eq_of_ext {a b : Array ℕ} (hs : a.size = b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

/-- The eight bits of byte `j` are `byteBits` of that byte. -/
theorem extract_bytesBits_byte (B : Array UInt8) {j : ℕ} (hj : j < B.size) :
    (bytesBits B).extract (8 * j) (8 * j + 8) = byteBits B[j]!.toNat := by
  apply getElem!_eq_of_ext (by simp [size_bytesBits, byteBits]; omega)
  intro i hi
  have hi : i < 8 := by simp [size_bytesBits] at hi; omega
  rw [getElem!_byteBits _ hi, getElem!_pos _ i (by simp [size_bytesBits]; omega),
    Array.getElem_extract, ← getElem!_pos, getElem!_bytesBits _ (by omega)]
  rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

/-- The bits of a byte range, when it lies within `B`. -/
theorem extract_bytesBits (B : Array UInt8) {o n : ℕ} (h : o + n ≤ B.size) :
    (bytesBits B).extract (8 * o) (8 * o + 8 * n) = bytesBits (B.extract o (o + n)) := by
  apply getElem!_eq_of_ext (by simp [size_bytesBits]; omega)
  intro i hi
  have hi : i < 8 * n := by simp [size_bytesBits] at hi; omega
  rw [getElem!_pos _ i (by simp [size_bytesBits]; omega), Array.getElem_extract, ← getElem!_pos,
    getElem!_bytesBits _ (by omega), getElem!_bytesBits _ (by simp; omega),
    getElem!_pos _ ((8 * o + i) / 8) (by omega), getElem!_pos (B.extract o (o + n)) (i / 8) (by simp; omega),
    Array.getElem_extract]
  simp only [show (8 * o + i) / 8 = o + i / 8 by omega, show (8 * o + i) % 8 = i % 8 by omega]

/-- The bytewise XOR. -/
def xorBytes (A B : Array UInt8) : Array UInt8 := (Array.range A.size).map fun i => A[i]! ^^^ B[i]!

/-- The bitwise XOR of the bits of `A` and `B` is the bits of `xorBytes A B`. -/
theorem xor_bytesBits (A B : Array UInt8) (h : A.size = B.size) :
    (Array.range (bytesBits A).size).map (fun i => (bytesBits A)[i]! ^^^ (bytesBits B)[i]!) =
      bytesBits (xorBytes A B) := by
  apply getElem!_eq_of_ext (by simp [size_bytesBits, xorBytes])
  intro i hi
  have hi : i < 8 * A.size := by simpa [size_bytesBits] using hi
  rw [getElem!_map_range _ (by simpa [size_bytesBits] using hi), getElem!_bytesBits _ hi,
    getElem!_bytesBits _ (by omega), getElem!_bytesBits _ (by simpa [xorBytes] using hi),
    xorBytes, getElem!_map_range _ (by omega), UInt8.toNat_xor, bit_xor]

/-! ## Wire operations on byte encodings -/

/-- The wires of a byte array carry its bits. -/
theorem val_ofBytes (b : ByteArray) : (Wires.ofBytes b).val = bytesBits b.data := by
  unfold Wires.ofBytes Wires.const bytesBits
  rfl

/-- The XOR of wires carrying the bits of byte arrays of the same size carries the bits of their
XOR. -/
theorem val_xor {a b : Wires} {A B : Array UInt8} (ha : a.val = bytesBits A)
    (hb : b.val = bytesBits B) (h : A.size = B.size) :
    (a.xor b).val = bytesBits (xorBytes A B) := by
  simp only [Wires.xor, ha, hb]; exact xor_bytesBits A B h

/-- Adding the bits of `C` to wires carrying the bits of `A` gives the bits of `xorBytes A C`. -/
theorem val_addConst {a : Wires} {A C : Array UInt8} (ha : a.val = bytesBits A)
    (h : A.size = C.size) :
    (a.addConst (bytesBits C)).val = bytesBits (xorBytes A C) := by
  rw [← xor_bytesBits A C h]
  simp only [Wires.addConst, ha]
  refine Array.map_congr_left fun i hi => ?_
  rw [Array.mem_range] at hi
  rw [Array.getD_eq_getD_getElem?, getElem!_pos (bytesBits C) i (by simp [size_bytesBits, size_bytesBits] at hi ⊢; omega)]
  simp [getElem?_pos (bytesBits C) i (by simp [size_bytesBits] at hi ⊢; omega)]

/-- Wires carrying the bits of `A`, restricted to whole bytes within `A`, carry the bits of those
bytes. -/
theorem val_extract {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) {o n : ℕ}
    (h : o + n ≤ A.size) :
    (a.extract (8 * o) (8 * n)).val = bytesBits (A.extract o (o + n)) := by
  simp only [Wires.extract, ha]; exact extract_bytesBits A h

/-- The bytes `perm 0, …, perm (n - 1)` of `A`. -/
def permBytes (A : Array UInt8) (n : ℕ) (perm : ℕ → ℕ) : Array UInt8 :=
  (Array.range n).map fun j => A[perm j]!

/-- Permuting the bytes of wires that carry the bits of `A` carries the bits of the permuted
bytes. -/
theorem val_permuteBytes {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) {n : ℕ}
    {perm : ℕ → ℕ} (hp : ∀ j < n, perm j < A.size) :
    (a.permuteBytes n perm).val = bytesBits (permBytes A n perm) := by
  apply getElem!_eq_of_ext (by simp [Wires.permuteBytes, Wires.linear, size_bytesBits, permBytes])
  intro i hi
  have hi : i < 8 * n := by simpa [Wires.permuteBytes, Wires.linear] using hi
  simp only [Wires.permuteBytes, Wires.linear]
  rw [getElem!_pos _ i (by simpa using hi)]
  simp only [Array.getElem_map, Array.getElem_range, List.foldl_cons, List.foldl_nil,
    Nat.zero_xor, ha]
  rw [getElem!_bytesBits _ (by have := hp (i / 8) (by omega); omega),
    getElem!_bytesBits _ (by simpa [permBytes] using hi), permBytes,
    getElem!_map_range _ (by omega)]
  simp only [show (8 * perm (i / 8) + i % 8) / 8 = perm (i / 8) by omega,
    show (8 * perm (i / 8) + i % 8) % 8 = i % 8 by omega]


/-- The bitwise inverse affine map agrees with `invAffineByte` on every byte (checked by the
kernel). -/
theorem invAffine_bits_all : (List.range 256).all (fun b => (List.range 8).all fun k =>
    (((0 ^^^ (b >>> ((k + 7) % 8)) % 2) ^^^ (b >>> ((k + 5) % 8)) % 2) ^^^
      (b >>> ((k + 2) % 8)) % 2) ^^^ (5 >>> k) % 2 ==
      ((invAffineByte b.toUInt8).toNat >>> k) % 2) = true := by
  decide +kernel

/-- Bit `k` of `invAffineByte b`, as the circuit computes it. -/
theorem invAffine_bits (b : UInt8) {k : ℕ} (hk : k < 8) :
    (((0 ^^^ (b.toNat >>> ((k + 7) % 8)) % 2) ^^^ (b.toNat >>> ((k + 5) % 8)) % 2) ^^^
      (b.toNat >>> ((k + 2) % 8)) % 2) ^^^ (5 >>> k) % 2 = ((invAffineByte b).toNat >>> k) % 2 := by
  have h := List.all_eq_true.1 invAffine_bits_all b.toNat (List.mem_range.2 b.toNat_lt)
  have h' := List.all_eq_true.1 h k (List.mem_range.2 hk)
  simpa using h'

/-- `invAffine` on wires carrying the bits of `A` carries the bits of `A.map invAffineByte`. -/
theorem val_invAffine {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) {n : ℕ}
    (hn : A.size = n) : (invAffine a n).val = bytesBits (A.map invAffineByte) := by
  apply getElem!_eq_of_ext (by simp [invAffine, Wires.addConst, Wires.linear, size_bytesBits, hn])
  intro i hi
  have hi : i < 8 * n := by simpa [invAffine, Wires.addConst, Wires.linear] using hi
  simp only [invAffine, Wires.addConst, Wires.linear, Array.map_map]
  rw [getElem!_pos _ i (by simpa using hi)]
  simp only [Array.getElem_map, Array.getElem_range]
  rw [getElem!_map_range _ hi, Array.getD_eq_getD_getElem?, getElem?_pos _ i (by simpa using hi)]
  simp only [Function.comp, Array.getElem_map, Array.getElem_range, Option.getD_some,
    List.foldl_cons, List.foldl_nil, ha]
  have hb : i / 8 < A.size := by omega
  rw [getElem!_bytesBits _ (by omega), getElem!_bytesBits _ (by omega),
    getElem!_bytesBits _ (by omega), getElem!_bytesBits _ (by simpa [hn] using hi),
    getElem!_pos (A.map invAffineByte) (i / 8) (by simpa using hb), Array.getElem_map,
    ← getElem!_pos A (i / 8) hb, ← invAffine_bits _ (Nat.mod_lt i (by omega))]
  simp only [show ∀ t < 8, (8 * (i / 8) + t) / 8 = i / 8 from fun t ht => by omega,
    show ∀ t < 8, (8 * (i / 8) + t) % 8 = t from fun t ht => by omega,
    Nat.mod_lt _ (show 8 > 0 by omega)]


/-- The bits of `b` whose XOR is bit `k` of `xtime b`. -/
def xtList : ℕ → List ℕ
  | 0 => [7]
  | 1 => [0, 7]
  | 2 => [1]
  | 3 => [2, 7]
  | 4 => [3, 7]
  | k => [k - 1]

/-- Each bit of `xtime b` is the XOR of the bits of `b` listed by `xtList` (checked on every
byte). -/
theorem xtime_bits_all : (List.range 256).all (fun b => (List.range 8).all fun k =>
    ((xtime b.toUInt8).toNat >>> k) % 2 ==
      (xtList k).foldl (fun acc t => acc ^^^ (b >>> t) % 2) 0) = true := by
  decide +kernel

/-- Bit `k` of `xtime b` as the XOR of the bits of `b` that `xtList k` lists. -/
theorem xtime_bits (b : UInt8) {k : ℕ} (hk : k < 8) :
    (xtList k).foldl (fun acc t => acc ^^^ (b.toNat >>> t) % 2) 0 = ((xtime b).toNat >>> k) % 2 := by
  have h := List.all_eq_true.1 xtime_bits_all b.toNat (List.mem_range.2 b.toNat_lt)
  have h' := List.all_eq_true.1 h k (List.mem_range.2 hk)
  simp only [beq_iff_eq] at h'
  rw [show b.toNat.toUInt8 = b by simp] at h'
  exact h'.symm

/-- The rows of `bitwiseMixColumns`, with `xtList`. -/
def mixRows (nst : ℕ) : Array (List ℕ) :=
  (Array.range (32 * nst)).map fun i =>
    let col := i / 32
    let r := (i / 8) % 4
    let k := i % 8
    let a (rr : ℕ) := 32 * col + 8 * rr + k
    [a r, a 0, a 1, a 2, a 3] ++ (xtList k).map (fun t => 32 * col + 8 * r + t) ++
      (xtList k).map (fun t => 32 * col + 8 * ((r + 1) % 4) + t)

/-- `bitwiseMixColumns` is the linear map of the rows `mixRows`. -/
theorem bitwiseMixColumns_eq (w : Wires) (nst : ℕ) :
    bitwiseMixColumns w nst = w.linear (mixRows nst) := by
  unfold bitwiseMixColumns mixRows
  dsimp only
  congr 1
  refine Array.map_congr_left fun i _ => ?_
  generalize i % 8 = k
  rcases k with _ | _ | _ | _ | _ | k <;> rfl

/-- XOR with the same number twice cancels. -/
theorem xor_xor_cancel_left (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- A fold of XORs from `a` is `a` XOR the fold from `0`. -/
theorem foldl_xor_init (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun x y => x ^^^ f y) a = a ^^^ l.foldl (fun x y => x ^^^ f y) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 ^^^ f t), Nat.zero_xor,
      Nat.xor_assoc]

/-- `xtList k` lists bit positions below 8. -/
theorem lt_of_mem_xtList {k t : ℕ} (hk : k < 8) (ht : t ∈ xtList k) : t < 8 := by
  interval_cases k <;> simp [xtList] at ht <;> omega

/-- `bitwiseMixColumns` on wires carrying the bits of a state carries the bits of `mixColumns` of
it. -/
theorem val_bitwiseMixColumns {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) {nst : ℕ}
    (hn : A.size = 4 * nst) : (bitwiseMixColumns a nst).val = bytesBits (mixColumns A) := by
  rw [bitwiseMixColumns_eq]
  apply getElem!_eq_of_ext (by simp [Wires.linear, mixRows, size_bytesBits, mixColumns, hn]; omega)
  intro i hi
  have hi : i < 32 * nst := by simpa [Wires.linear, mixRows] using hi
  simp only [Wires.linear, mixRows, Array.map_map]
  rw [getElem!_map_range _ hi]
  simp only [Function.comp, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil, ha]
  obtain ⟨c, r, k, rfl, hr, hk⟩ : ∃ c r k, i = 32 * c + 8 * r + k ∧ r < 4 ∧ k < 8 :=
    ⟨i / 32, i / 8 % 4, i % 8, by omega, by omega, by omega⟩
  have hc : c < nst := by omega
  simp only [show (32 * c + 8 * r + k) / 32 = c by omega, show (32 * c + 8 * r + k) / 8 % 4 = r by omega,
    show (32 * c + 8 * r + k) % 8 = k by omega]
  have hbit : ∀ q < 4, ∀ t < 8, (bytesBits A)[32 * c + 8 * q + t]! = (A[4 * c + q]!.toNat >>> t) % 2 :=
    fun q hq t ht => by
      rw [getElem!_bytesBits _ (by omega)]
      simp only [show (32 * c + 8 * q + t) / 8 = 4 * c + q by omega,
        show (32 * c + 8 * q + t) % 8 = t by omega]
  have hxt : ∀ q < 4, ∀ a, (xtList k).foldl (fun x y => x ^^^ (bytesBits A)[32 * c + 8 * q + y]!) a =
      a ^^^ ((xtime A[4 * c + q]!).toNat >>> k) % 2 := fun q hq a => by
    rw [foldl_xor_init, ← xtime_bits _ hk]
    congr 1
    exact foldl_congr_mem _ _ fun t ht _ => by rw [hbit q hq t (lt_of_mem_xtList hk ht)]
  rw [hxt _ (by omega), hxt _ hr, hbit r hr k hk, hbit 0 (by omega) k hk, hbit 1 (by omega) k hk,
    hbit 2 (by omega) k hk, hbit 3 (by omega) k hk, getElem!_bytesBits _ (by simp [mixColumns, hn]; omega)]
  simp only [show (32 * c + 8 * r + k) / 8 = 4 * c + r by omega,
    show (32 * c + 8 * r + k) % 8 = k by omega]
  rw [mixColumns, getElem!_map_range _ (by omega)]
  simp only [show (4 * c + r) / 4 = c by omega, show (4 * c + r) % 4 = r by omega, UInt8.toNat_xor,
    bit_xor]
  interval_cases r
  all_goals
    simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero, Nat.zero_xor]
    ac_nf
    simp only [xor_xor_cancel_left, Nat.xor_self, Nat.xor_zero]

/-! ## One round pair's constraints -/

/-- `Poly.Top` depends on the top value only through its field element. -/
theorem Poly.Top.congr {F : BinaryField} {e : ℕ} {p : Poly} {v v' : ℕ} (h : F.elem v = F.elem v')
    (hp : p.Top F e v) : p.Top F e v' := ⟨hp.1, hp.2.trans h⟩

/-- The index of the state byte that ShiftRows moves to position `i`. -/
def shiftRowsIndex (s : Shape) (i : ℕ) : ℕ := i % 4 + 4 * ((i / 4 + s.shiftOffset (i % 4)) % s.nb)

/-- The cipher's shape for every parameter set: `N_b = N_st`, its rounds, and the ShiftRows index
facts the circuit uses. -/
theorem cipher_facts : ∀ p ∈ allParamSets, p.cipher.nb = p.nst ∧ p.cipher.rounds = p.rounds ∧
    (∀ i < 4 * p.nst, shiftSource p.nst (i / 4) (i % 4) = shiftRowsIndex p.cipher i ∧
      shiftRowsIndex p.cipher i < 4 * p.nst ∧
      invShiftSource p.nst (i / 4) (i % 4) < 4 * p.nst ∧
      shiftRowsIndex p.cipher (invShiftSource p.nst (i / 4) (i % 4)) = i) := by
  decide +kernel

/-- Byte `i` of `shiftRows` reads byte `shiftRowsIndex s i` of the state. -/
theorem getElem!_shiftRows (s : Shape) (st : Array UInt8) {i : ℕ} (hi : i < s.blockBytes) :
    (shiftRows s st)[i]! = st[shiftRowsIndex s i]! := by
  rw [shiftRows, getElem!_map_range _ hi]; rfl

/-- The byte combination of the eight bits of byte `j` is `byteCombineBits` of that byte. -/
theorem bc_extract {p : ParamSet} {v : Array ℕ} {B : Array UInt8} (hv : v = bytesBits B) {j : ℕ}
    (hj : j < B.size) : p.proverCtx.bc (v.extract (8 * j) (8 * j + 8)) = p.byteCombineBits B[j]!.toNat := by
  rw [hv, extract_bytesBits_byte B hj]; rfl

/-- The byte embedding is additive. -/
theorem elem_bcb_xor {p : ParamSet} (hp : p ∈ allParamSets) (a b : UInt8) :
    p.field.elem (p.byteCombineBits (a ^^^ b).toNat) =
      p.field.elem (p.byteCombineBits a.toNat) + p.field.elem (p.byteCombineBits b.toNat) := by
  rw [elem_byteCombineBits hp (toNat_lt_256 _), elem_byteCombineBits hp (toNat_lt_256 _),
    elem_byteCombineBits hp (toNat_lt_256 _), UInt8.toNat_xor, field8.elem_xor, map_add]

/-- The byte embedding maps `xtime` to multiplication by the image of `2`. -/
theorem elem_bcb_xtime {p : ParamSet} (hp : p ∈ allParamSets) (a : UInt8) :
    p.field.elem (p.byteCombineBits (xtime a).toNat) =
      p.field.elem (p.byteCombineBits a.toNat) * p.field.elem (p.byteCombineBits 2) := by
  rw [elem_byteCombineBits hp (toNat_lt_256 _), elem_byteCombineBits hp (toNat_lt_256 _),
    elem_byteCombineBits hp (by decide), elem_xtime, map_mul]

/-- The prover's power `pw[1]` is the image of the byte `2`. -/
theorem elem_pw_one {p : ParamSet} (hp : p ∈ allParamSets) :
    p.field.elem p.proverCtx.pw[1]! = p.field.elem (p.byteCombineBits 2) := by
  have hF := field_wellFormed hp
  rw [ParamSet.byteCombineBits, ParamSet.byteCombine, BinaryField.elem_foldl_xor]
  simp [Finset.sum_range_succ, byteBits, p.field.elem_mul hF, BinaryField.elem_zero,
    BinaryField.elem_one, ParamSet.proverCtx]


/-- The field has characteristic two. -/
theorem two_eq_zero_field (p : ParamSet) : (2 : AdjoinRoot p.field.modulus) = 0 := by
  have h : ((2 : ZMod 2) : ZMod 2) = 0 := rfl
  have := congrArg (algebraMap (ZMod 2) (AdjoinRoot p.field.modulus)) h
  rw [map_ofNat, map_zero] at this
  exact this

/-- **The MixColumns polynomial's value** is the embedded byte of `mixColumns` when its inputs are
the embedded bytes of the state. -/
theorem elem_mixValue {p : ParamSet} (hp : p ∈ allParamSets) (sv : ℕ → ℕ) (SR : Array UInt8)
    (hsv : ∀ i, i < SR.size → p.field.elem (sv i) = p.field.elem (p.byteCombineBits SR[i]!.toNat))
    (hs : SR.size % 4 = 0) {j : ℕ} (hj : j < SR.size) :
    p.field.elem (mixValue p.field p.proverCtx.pw[1]! sv j) =
      p.field.elem (p.byteCombineBits (mixColumns SR)[j]!.toNat) := by
  have hF := field_wellFormed hp
  have hi : ∀ t, 4 * (j / 4) + (j % 4 + t) % 4 < SR.size := fun t => by omega
  rw [mixColumns, getElem!_map_range _ hj]
  simp only [mixValue, BinaryField.elem_xor, p.field.elem_mul hF, elem_pw_one hp, elem_bcb_xor hp,
    elem_bcb_xtime hp, hsv _ (hi _)]
  linear_combination (p.field.elem (p.byteCombineBits SR[4 * (j / 4) + (j % 4 + 0) % 4]!.toNat)) *
    two_eq_zero_field p


/-- Byte `i` of `subBytes` is the S-box of byte `i`. -/
theorem getElem!_subBytes (st : Array UInt8) {i : ℕ} (hi : i < st.size) :
    (subBytes st)[i]! = sub st[i]! := by
  rw [subBytes, getElem!_pos _ i (by simpa using hi), Array.getElem_map, getElem!_pos st i hi]

/-- Byte `i` of `addRoundKey` is the state's byte XOR the round key's. -/
theorem getElem!_addRoundKey (s : Shape) (w st : Array UInt8) (r : ℕ) {i : ℕ}
    (hi : i < s.blockBytes) : (addRoundKey s w r st)[i]! = st[i]! ^^^ w[s.blockBytes * r + i]! := by
  rw [addRoundKey, getElem!_map_range _ hi]

/-- The constraint of byte `j` in round pair `r` vanishes: the inverse S-box of the recorded
state, minus MixColumns of the S-boxes of the state and the round key. -/
theorem round_constraint {p : ParamSet} (hp : p ∈ allParamSets) {state k sTilde : Wires}
    {ST W : Array UInt8} {r : ℕ} (hST : state.val = bytesBits ST) (hSTs : ST.size = 4 * p.nst)
    (hk : k.val = bytesBits W) (hW : 4 * p.nst * (2 * r + 2) ≤ W.size)
    (hS : sTilde.val = bytesBits (shiftRows p.cipher (subBytes (addRoundKey p.cipher W (2 * r + 1)
      (mixColumns (shiftRows p.cipher (subBytes ST)))))))
    {j : ℕ} (hj : j < 4 * p.nst) :
    Poly.Top p.field 7
      ((p.proverCtx.invSbox (invAffine (sTilde.permuteBytes (4 * p.nst)
          fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)) j).add
        ((p.proverCtx.mixColumns ((Array.range (4 * p.nst)).map fun i =>
            ((Array.range (4 * p.nst)).map fun j => p.proverCtx.sbox state j)[
              shiftSource p.nst (i / 4) (i % 4)]!) p.nst)[j]!.add
          (Poly.shift 6 (p.proverCtx.conjugates (k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst))
            j)[0]!))) 0 := by
  obtain ⟨hnb, hR, hidx⟩ := cipher_facts p hp
  have hF := field_wellFormed hp
  have hbb : p.cipher.blockBytes = 4 * p.nst := by rw [Shape.blockBytes, hnb]
  set ctx := p.proverCtx
  set SB := subBytes ST
  set SR := shiftRows p.cipher SB
  set MC := mixColumns SR
  set ST' := addRoundKey p.cipher W (2 * r + 1) MC
  have hSRs : SR.size = 4 * p.nst := by simp [SR, shiftRows, hbb]
  have hSTs' : ST'.size = 4 * p.nst := by simp [ST', addRoundKey, hbb]
  -- the inverse S-box term
  have h1 := top_invSbox ctx hF (invAffine (sTilde.permuteBytes (4 * p.nst)
    fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)) j
  have hS' : (invAffine (sTilde.permuteBytes (4 * p.nst)
      fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)).val =
      bytesBits ((permBytes (shiftRows p.cipher (subBytes ST')) (4 * p.nst)
        fun i => invShiftSource p.nst (i / 4) (i % 4)).map invAffineByte) :=
    val_invAffine (val_permuteBytes hS fun i hi => by simpa [shiftRows, hbb] using (hidx i hi).2.2.1)
      (by simp [permBytes])
  have hv1 : ctx.bc ((invAffine (sTilde.permuteBytes (4 * p.nst)
      fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)).val.extract (8 * j) (8 * j + 8)) =
      p.byteCombineBits (invAffineByte (sub ST'[j]!)).toNat := by
    rw [bc_extract hS' (by simpa [permBytes] using hj)]
    rw [getElem!_pos _ j (by simpa [permBytes] using hj), Array.getElem_map]
    simp only [permBytes, Array.getElem_map, Array.getElem_range]
    rw [getElem!_shiftRows _ _ (by rw [hbb]; exact (hidx j hj).2.2.1),
      (hidx j hj).2.2.2, getElem!_subBytes _ (by rw [hSTs']; exact hj)]
  -- the S-box terms of the state, after ShiftRows
  set sv : ℕ → ℕ := fun i => sboxValue ctx.F ctx.c (conjValue ctx.F
    (ctx.bc (state.val.extract (8 * shiftSource p.nst (i / 4) (i % 4))
      (8 * shiftSource p.nst (i / 4) (i % 4) + 8)))) with hsvdef
  have hst : ∀ i < 4 * p.nst, Poly.Top ctx.F 7 ((Array.range (4 * p.nst)).map fun i =>
      ((Array.range (4 * p.nst)).map fun j => ctx.sbox state j)[
        shiftSource p.nst (i / 4) (i % 4)]!)[i]! (sv i) := fun i hi => by
    rw [getElem!_map_range _ hi, getElem!_map_range _ (by rw [(hidx i hi).1]; exact (hidx i hi).2.1)]
    exact top_sbox ctx hF state _
  have h2 := top_mixColumns ctx hF hst hj
  have hsv : ∀ i, i < SR.size → p.field.elem (sv i) = p.field.elem (p.byteCombineBits SR[i]!.toNat) :=
    fun i hi => by
      rw [hSRs] at hi
      have hsrc := (hidx i hi).2.1
      simp only [hsvdef]
      rw [bc_extract hST (by rw [hSTs, (hidx i hi).1]; exact hsrc), (hidx i hi).1]
      rw [show ctx.F = p.field from rfl, show ctx.c = p.sboxConstants from rfl, elem_sboxValue hp,
        getElem!_shiftRows _ _ (by rw [hbb]; exact hi), getElem!_subBytes _ (by rw [hSTs]; exact hsrc)]
  have hmc := elem_mixValue hp sv SR hsv (by rw [hSRs]; omega) (by rw [hSRs]; exact hj)
  -- the round key
  have hk' : (k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst)).val =
      bytesBits (W.extract (4 * p.nst * (2 * r + 1)) (4 * p.nst * (2 * r + 1) + 4 * p.nst)) := by
    rw [show 32 * p.nst * (2 * r + 1) = 8 * (4 * p.nst * (2 * r + 1)) by ring,
      show 32 * p.nst = 8 * (4 * p.nst) by ring]
    exact val_extract hk (by nlinarith)
  have h3 := top_conjugates ctx (k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst)) j
    (show 0 < 8 by omega)
  have hWle : 4 * p.nst * (2 * r + 1) + 4 * p.nst ≤ W.size := by
    have : 4 * p.nst * (2 * r + 2) = 4 * p.nst * (2 * r + 1) + 4 * p.nst := by ring
    omega
  have hv3 : ctx.bc ((k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst)).val.extract (8 * j)
      (8 * j + 8)) = p.byteCombineBits W[4 * p.nst * (2 * r + 1) + j]!.toNat := by
    rw [bc_extract hk' (by simp; omega), getElem!_pos _ j (by simp; omega), Array.getElem_extract,
      ← getElem!_pos]
  refine ((h1.add (h2.add (h3.shift 6))).congr ?_)
  simp only [conjValue, Function.iterate_zero, id] at hv3 ⊢
  rw [BinaryField.elem_xor, BinaryField.elem_xor, hv1, hv3, show ctx.F = p.field from rfl,
    elem_invSboxValue hp, hmc, BinaryField.elem_zero]
  have hST'j : ST'[j]! = MC[j]! ^^^ W[4 * p.nst * (2 * r + 1) + j]! := by
    rw [getElem!_addRoundKey _ _ _ _ (by rw [hbb]; exact hj), hbb]
  rw [hST'j, elem_bcb_xor hp]
  linear_combination (p.field.elem (p.byteCombineBits MC[j]!.toNat) +
    p.field.elem (p.byteCombineBits W[4 * p.nst * (2 * r + 1) + j]!.toNat)) * two_eq_zero_field p

/-- A polynomial of degree at most `e` with top value `v` has top value `0` exactly when
`v` embeds to zero. -/
theorem Poly.Top.zero_iff {F : BinaryField} {e : ℕ} {c : Poly} {v : ℕ} (h : c.Top F e v) :
    c.Top F e 0 ↔ F.elem v = 0 := by
  rw [show (0 : AdjoinRoot F.modulus) = F.elem 0 from F.elem_zero.symm]
  exact ⟨fun h0 => h.2.symm.trans h0.2, fun hv => ⟨h.1, h.2.trans hv⟩⟩

/-- In characteristic two, `a + b = 0` exactly when `a = b`. -/
theorem add_eq_zero_iff_field {p : ParamSet} (a b : AdjoinRoot p.field.modulus) :
    a + b = 0 ↔ a = b := by
  constructor
  · intro h; linear_combination h - b * two_eq_zero_field p
  · rintro rfl; linear_combination a * two_eq_zero_field p

/-- **A round's S-box constraint holds exactly when the witness's state is the AES state**:
for any bytes `S` on the wires `sTilde`, the constraint of byte `j` holds iff byte `j` of
`S` before ShiftRows is `S(·)` of the state after the round's AddRoundKey. -/
theorem round_holds_iff {p : ParamSet} (hp : p ∈ allParamSets) {state k sTilde : Wires}
    {ST W S : Array UInt8} {r : ℕ} (hST : state.val = bytesBits ST) (hSTs : ST.size = 4 * p.nst)
    (hk : k.val = bytesBits W) (hW : 4 * p.nst * (2 * r + 2) ≤ W.size)
    (hS : sTilde.val = bytesBits S) (hSs : S.size = 4 * p.nst) {j : ℕ} (hj : j < 4 * p.nst) :
    Poly.Top p.field 7
      ((p.proverCtx.invSbox (invAffine (sTilde.permuteBytes (4 * p.nst)
          fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)) j).add
        ((p.proverCtx.mixColumns ((Array.range (4 * p.nst)).map fun i =>
            ((Array.range (4 * p.nst)).map fun j => p.proverCtx.sbox state j)[
              shiftSource p.nst (i / 4) (i % 4)]!) p.nst)[j]!.add
          (Poly.shift 6 (p.proverCtx.conjugates (k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst))
            j)[0]!))) 0 ↔
      S[invShiftSource p.nst (j / 4) (j % 4)]! =
        sub (addRoundKey p.cipher W (2 * r + 1) (mixColumns (shiftRows p.cipher (subBytes ST))))[j]! := by
  -- The constraint's top value is `ỹ^254 + ST'_j` with `ỹ` the inverse-affine image of the
  -- witness byte; it vanishes iff `ỹ = A⁻¹(S(ST'_j))`, and `A⁻¹` is injective.
  obtain ⟨hnb, hR, hidx⟩ := cipher_facts p hp
  have hF := field_wellFormed hp
  have hbb : p.cipher.blockBytes = 4 * p.nst := by rw [Shape.blockBytes, hnb]
  set ctx := p.proverCtx
  set SB := subBytes ST
  set SR := shiftRows p.cipher SB
  set MC := mixColumns SR
  set ST' := addRoundKey p.cipher W (2 * r + 1) MC
  have hSRs : SR.size = 4 * p.nst := by simp [SR, shiftRows, hbb]
  set y := invAffineByte S[invShiftSource p.nst (j / 4) (j % 4)]! with hy
  -- the inverse S-box term
  have h1 := top_invSbox ctx hF (invAffine (sTilde.permuteBytes (4 * p.nst)
    fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)) j
  have hS' : (invAffine (sTilde.permuteBytes (4 * p.nst)
      fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)).val =
      bytesBits ((permBytes S (4 * p.nst)
        fun i => invShiftSource p.nst (i / 4) (i % 4)).map invAffineByte) :=
    val_invAffine (val_permuteBytes hS fun i hi => by rw [hSs]; exact (hidx i hi).2.2.1)
      (by simp [permBytes])
  have hv1 : ctx.bc ((invAffine (sTilde.permuteBytes (4 * p.nst)
      fun i => invShiftSource p.nst (i / 4) (i % 4)) (4 * p.nst)).val.extract (8 * j) (8 * j + 8)) =
      p.byteCombineBits y.toNat := by
    rw [bc_extract hS' (by simpa [permBytes] using hj)]
    rw [getElem!_pos _ j (by simpa [permBytes] using hj), Array.getElem_map]
    simp only [permBytes, Array.getElem_map, Array.getElem_range, hy]
  -- the S-box terms of the state, after ShiftRows
  set sv : ℕ → ℕ := fun i => sboxValue ctx.F ctx.c (conjValue ctx.F
    (ctx.bc (state.val.extract (8 * shiftSource p.nst (i / 4) (i % 4))
      (8 * shiftSource p.nst (i / 4) (i % 4) + 8)))) with hsvdef
  have hst : ∀ i < 4 * p.nst, Poly.Top ctx.F 7 ((Array.range (4 * p.nst)).map fun i =>
      ((Array.range (4 * p.nst)).map fun j => ctx.sbox state j)[
        shiftSource p.nst (i / 4) (i % 4)]!)[i]! (sv i) := fun i hi => by
    rw [getElem!_map_range _ hi, getElem!_map_range _ (by rw [(hidx i hi).1]; exact (hidx i hi).2.1)]
    exact top_sbox ctx hF state _
  have h2 := top_mixColumns ctx hF hst hj
  have hsv : ∀ i, i < SR.size → p.field.elem (sv i) = p.field.elem (p.byteCombineBits SR[i]!.toNat) :=
    fun i hi => by
      rw [hSRs] at hi
      have hsrc := (hidx i hi).2.1
      simp only [hsvdef]
      rw [bc_extract hST (by rw [hSTs, (hidx i hi).1]; exact hsrc), (hidx i hi).1]
      rw [show ctx.F = p.field from rfl, show ctx.c = p.sboxConstants from rfl, elem_sboxValue hp,
        getElem!_shiftRows _ _ (by rw [hbb]; exact hi), getElem!_subBytes _ (by rw [hSTs]; exact hsrc)]
  have hmc := elem_mixValue hp sv SR hsv (by rw [hSRs]; omega) (by rw [hSRs]; exact hj)
  -- the round key
  have hk' : (k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst)).val =
      bytesBits (W.extract (4 * p.nst * (2 * r + 1)) (4 * p.nst * (2 * r + 1) + 4 * p.nst)) := by
    rw [show 32 * p.nst * (2 * r + 1) = 8 * (4 * p.nst * (2 * r + 1)) by ring,
      show 32 * p.nst = 8 * (4 * p.nst) by ring]
    exact val_extract hk (by nlinarith)
  have h3 := top_conjugates ctx (k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst)) j
    (show 0 < 8 by omega)
  have hWle : 4 * p.nst * (2 * r + 1) + 4 * p.nst ≤ W.size := by
    have : 4 * p.nst * (2 * r + 2) = 4 * p.nst * (2 * r + 1) + 4 * p.nst := by ring
    omega
  have hv3 : ctx.bc ((k.extract (32 * p.nst * (2 * r + 1)) (32 * p.nst)).val.extract (8 * j)
      (8 * j + 8)) = p.byteCombineBits W[4 * p.nst * (2 * r + 1) + j]!.toNat := by
    rw [bc_extract hk' (by simp; omega), getElem!_pos _ j (by simp; omega), Array.getElem_extract,
      ← getElem!_pos]
  refine (h1.add (h2.add (h3.shift 6))).zero_iff.trans ?_
  simp only [conjValue, Function.iterate_zero, id] at hv3 ⊢
  rw [BinaryField.elem_xor, BinaryField.elem_xor, hv3, show ctx.F = p.field from rfl, hmc]
  have hST'j : ST'[j]! = MC[j]! ^^^ W[4 * p.nst * (2 * r + 1) + j]! := by
    rw [getElem!_addRoundKey _ _ _ _ (by rw [hbb]; exact hj), hbb]
  rw [← elem_bcb_xor hp, ← hST'j, add_eq_zero_iff_field, hv1]
  rw [elem_invSboxValue_eq_iff hp, hy]
  exact invAffineByte_injective.eq_iff

/-! ## The constraints of one block -/

/-- The sink that records whether every constraint vanishes: its polynomial has degree at most
its degree `d` and a zero coefficient of `Δ^d`. -/
def holdsSink (F : BinaryField) : ConstraintSink Prop :=
  ⟨fun z c => z ∧ Poly.Top F 2 c 0, fun z c => z ∧ Poly.Top F 7 c 0⟩

/-- The S-box constraints of a state hold when each S-box polynomial plus its witness term has
zero top coefficient. -/
theorem encSboxes_holds {ctx : ProverCtx} {z : Prop} {s : Wires} {st7 : Array Poly} {nb : ℕ}
    (hz : z) (h : ∀ j < nb, Poly.Top ctx.F 7 ((ctx.invSbox s j).add st7[j]!) 0) :
    encSboxes ctx (holdsSink ctx.F) z s st7 nb := by
  unfold encSboxes
  suffices ∀ (l : List ℕ) (z : Prop), z → (∀ j ∈ l, j < nb) →
      l.foldl (fun z j => (holdsSink ctx.F).deg7 z ((ctx.invSbox s j).add st7[j]!)) z by
    exact this _ z hz fun j hj => by simp at hj; omega
  intro l
  induction l with
  | nil => exact fun z hz _ => hz
  | cons j l ih =>
    intro z hz hl
    exact ih _ ⟨hz, h j (hl j (by simp))⟩ fun t ht => hl t (by simp [ht])

/-- The AES state before SubBytes of round `r + 1`: AddRoundKey of the input, then `r` full
rounds. -/
def aesState (s : Shape) (W x : Array UInt8) : ℕ → Array UInt8
  | 0 => addRoundKey s W 0 x
  | r + 1 => addRoundKey s W (r + 1) (mixColumns (shiftRows s (subBytes (aesState s W x r))))

/-- `aesState` has the cipher's block size. -/
theorem size_aesState (s : Shape) (W x : Array UInt8) (r : ℕ) :
    (aesState s W x r).size = s.blockBytes := by
  cases r <;> simp [aesState, addRoundKey]

/-- `encryptWithSchedule` as the last round applied to `aesState` before it. -/
theorem encryptWithSchedule_eq (s : Shape) (W : Array UInt8) (block : ByteArray) :
    encryptWithSchedule s W block = ⟨addRoundKey s W s.rounds (shiftRows s (subBytes
      (aesState s W ((Array.range s.blockBytes).map fun i => block.get! i) (s.rounds - 1))))⟩ := by
  have key : ∀ n, (List.range' 1 n).foldl
      (fun st r => addRoundKey s W r (mixColumns (shiftRows s (subBytes st))))
      (aesState s W ((Array.range s.blockBytes).map fun i => block.get! i) 0) =
      aesState s W ((Array.range s.blockBytes).map fun i => block.get! i) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range'_concat, List.foldl_append, ih]; simp [aesState, Nat.add_comm]
  unfold encryptWithSchedule
  rw [← key]
  rfl

/-- XOR with the round key extracted from the schedule is `addRoundKey`, on bytes. -/
theorem xorBytes_extract (s : Shape) {X W : Array UInt8} (hX : X.size = s.blockBytes) {r : ℕ}
    (hW : s.blockBytes * r + s.blockBytes ≤ W.size) :
    xorBytes X (W.extract (s.blockBytes * r) (s.blockBytes * r + s.blockBytes)) =
      addRoundKey s W r X := by
  apply Array.ext (by simp [xorBytes, addRoundKey, hX])
  intro i h1 h2
  have hd : i < s.blockBytes := by simpa [addRoundKey] using h2
  simp only [xorBytes, addRoundKey, Array.getElem_map, Array.getElem_range, hX]
  rw [getElem!_pos (W.extract _ _) i (by simp; omega), Array.getElem_extract,
    ← getElem!_pos]

/-- XOR of `addRoundKey` with the same round key cancels it. -/
theorem xorBytes_addRoundKey (s : Shape) {Y W : Array UInt8} (hY : Y.size = s.blockBytes) {r : ℕ}
    (hW : s.blockBytes * r + s.blockBytes ≤ W.size) :
    xorBytes (addRoundKey s W r Y) (W.extract (s.blockBytes * r) (s.blockBytes * r + s.blockBytes)) =
      Y := by
  rw [xorBytes_extract s (by simp [addRoundKey]) hW]
  apply Array.ext (by simp [addRoundKey, hY])
  intro i h1 h2
  simp only [addRoundKey, Array.getElem_map, Array.getElem_range]
  rw [getElem!_map_range _ (by simpa [addRoundKey] using h1), ← getElem!_pos Y i h2]
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]


/-- Every parameter set's number of rounds is even and at least 4. -/
theorem rounds_facts : ∀ p ∈ allParamSets, p.rounds % 2 = 0 ∧ 4 ≤ p.rounds := by decide

/-- The wires of round key `i` carry the bits of its bytes in the schedule. -/
theorem val_rk {k : Wires} {W : Array UInt8} (hk : k.val = bytesBits W) (p : ParamSet) {i : ℕ}
    (hW : 4 * p.nst * i + 4 * p.nst ≤ W.size) :
    (k.extract (32 * p.nst * i) (32 * p.nst)).val =
      bytesBits (W.extract (4 * p.nst * i) (4 * p.nst * i + 4 * p.nst)) := by
  rw [show 32 * p.nst * i = 8 * (4 * p.nst * i) by ring, show 32 * p.nst = 8 * (4 * p.nst) by ring]
  exact val_extract hk hW

/-- One round pair keeps the invariant: the constraints so far vanish, and the state wires
hold the AES state. -/
theorem encStep_holds {p : ParamSet} (hp : p ∈ allParamSets) {output w k : Wires}
    {W X : Array UInt8} (hk : k.val = bytesBits W)
    (hW : 4 * p.nst * (p.rounds + 1) ≤ W.size)
    (hwit : ∀ r < p.rounds / 2 - 1, (w.extract (32 * p.nst * r) (32 * p.nst)).val =
      bytesBits (shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * r + 1)))))
    (hout : output.val = bytesBits (addRoundKey p.cipher W p.rounds
      (shiftRows p.cipher (subBytes (aesState p.cipher W X (p.rounds - 1))))))
    {zs : Prop × Wires} {r : ℕ} (hr : r < p.rounds / 2) (hz : zs.1)
    (hs : zs.2.val = bytesBits (aesState p.cipher W X (2 * r))) :
    (encStep p p.proverCtx (holdsSink p.field) output w k zs r).1 ∧
      (r ≠ p.rounds / 2 - 1 → (encStep p p.proverCtx (holdsSink p.field) output w k zs r).2.val =
        bytesBits (aesState p.cipher W X (2 * r + 2))) := by
  obtain ⟨hnb, hR, hidx⟩ := cipher_facts p hp
  obtain ⟨hev, h4⟩ := rounds_facts p hp
  have hbb : p.cipher.blockBytes = 4 * p.nst := by rw [Shape.blockBytes, hnb]
  have hWr : ∀ i ≤ p.rounds, 4 * p.nst * i + 4 * p.nst ≤ W.size := fun i hi => by
    have : 4 * p.nst * i + 4 * p.nst = 4 * p.nst * (i + 1) := by ring
    rw [this]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hW
  have hSTs : (aesState p.cipher W X (2 * r)).size = 4 * p.nst := by rw [size_aesState, hbb]
  unfold encStep
  dsimp only
  by_cases hl : r = p.rounds / 2 - 1
  · simp only [hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ne_eq,
      not_true_eq_false, IsEmpty.forall_iff, and_true]
    have hS : (output.xor (k.extract (32 * p.nst * p.rounds) (32 * p.nst))).val =
        bytesBits (shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * r + 1)))) := by
      rw [val_xor hout (val_rk hk p (hWr _ le_rfl))
        (by have := hWr p.rounds le_rfl; simp [addRoundKey, hbb]; omega), ← hbb,
        xorBytes_addRoundKey _ (by simp [shiftRows]) (by rw [hbb]; exact hWr _ le_rfl),
        show 2 * r + 1 = p.rounds - 1 by omega]
    rw [← hl]
    refine encSboxes_holds (ctx := p.proverCtx) hz fun j hj => ?_
    rw [getElem!_map_range _ hj]
    exact round_constraint hp hs hSTs hk (by have := hWr (2 * r + 1) (by omega); nlinarith) hS hj
  · have hS : (w.extract (32 * p.nst * r) (32 * p.nst)).val =
        bytesBits (shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * r + 1)))) :=
      hwit r (by omega)
    simp only [hl, decide_false, Bool.not_false, ↓reduceIte, ne_eq, not_false_eq_true,
      forall_const]
    refine ⟨encSboxes_holds (ctx := p.proverCtx) hz fun j hj => ?_, ?_⟩
    · rw [getElem!_map_range _ hj]
      exact round_constraint hp hs hSTs hk (by have := hWr (2 * r + 1) (by omega); nlinarith) hS hj
    · rw [val_xor (val_bitwiseMixColumns hS (by simp [shiftRows, hbb, hnb]))
        (val_rk hk p (hWr _ (by omega)))
        (by have := hWr (2 * r + 2) (by omega); simp [mixColumns, shiftRows, hbb]; omega), ← hbb,
        xorBytes_extract _ (by simp [mixColumns, shiftRows]) (by rw [hbb]; exact hWr _ (by omega))]
      rfl


/-- **The encryption constraints of one block vanish** on wires that hold the AES computation:
the input block, the key schedule, the states after ShiftRows of the even rounds, and the
output. -/
theorem encConstraints_holds {p : ParamSet} (hp : p ∈ allParamSets) {z : Prop} (hz : z)
    {input output w k : Wires} {W X : Array UInt8} (hX : X.size = 4 * p.nst)
    (hin : input.val = bytesBits X) (hk : k.val = bytesBits W)
    (hW : 4 * p.nst * (p.rounds + 1) ≤ W.size)
    (hwit : ∀ r < p.rounds / 2 - 1, (w.extract (32 * p.nst * r) (32 * p.nst)).val =
      bytesBits (shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * r + 1)))))
    (hout : output.val = bytesBits (addRoundKey p.cipher W p.rounds
      (shiftRows p.cipher (subBytes (aesState p.cipher W X (p.rounds - 1)))))) :
    p.encConstraints p.proverCtx (holdsSink p.field) z input output w k := by
  obtain ⟨hnb, -, -⟩ := cipher_facts p hp
  have hbb : p.cipher.blockBytes = 4 * p.nst := by rw [Shape.blockBytes, hnb]
  have hb4 : 4 * p.nst ≤ W.size := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hW
  rw [encConstraints_eq]
  have key : ∀ n ≤ p.rounds / 2,
      ((List.range' 0 n).foldl (encStep p p.proverCtx (holdsSink p.field) output w k)
        (z, input.xor (k.extract 0 (32 * p.nst)))).1 ∧
      (n < p.rounds / 2 →
        ((List.range' 0 n).foldl (encStep p p.proverCtx (holdsSink p.field) output w k)
          (z, input.xor (k.extract 0 (32 * p.nst)))).2.val =
          bytesBits (aesState p.cipher W X (2 * n))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨hz, fun _ => ?_⟩
      have h0 := val_rk hk p (i := 0) (by nlinarith)
      simp only [Nat.mul_zero, Nat.zero_add] at h0
      simp only [List.range'_zero, List.foldl_nil]
      rw [val_xor hin h0 (by simp; omega), ← hbb]
      show _ = bytesBits (addRoundKey p.cipher W 0 X)
      exact congrArg bytesBits (by
        have := xorBytes_extract p.cipher (X := X) (W := W) (r := 0) (by rw [hX, hbb])
          (by rw [hbb]; nlinarith)
        simpa using this)
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        Nat.one_mul]
      have := encStep_holds hp hk hW hwit hout (show n < p.rounds / 2 by omega) h1 (h2 (by omega))
      refine ⟨this.1, fun hlt => ?_⟩
      rw [this.2 (by omega)]
      congr 2
  exact (key _ le_rfl).1

/-! ## Soundness of one block -/

/-- The S-box constraints of a state, when they hold, give the start and each S-box polynomial's
top coefficient zero. -/
theorem encSboxes_sound {ctx : ProverCtx} {z : Prop} {s : Wires} {st7 : Array Poly} {nb : ℕ}
    (h : encSboxes ctx (holdsSink ctx.F) z s st7 nb) :
    z ∧ ∀ j < nb, Poly.Top ctx.F 7 ((ctx.invSbox s j).add st7[j]!) 0 := by
  -- The sink's state is the conjunction of the constraints taken so far.
  unfold encSboxes at h
  suffices ∀ (l : List ℕ) (z : Prop),
      l.foldl (fun z j => (holdsSink ctx.F).deg7 z ((ctx.invSbox s j).add st7[j]!)) z →
        z ∧ ∀ j ∈ l, Poly.Top ctx.F 7 ((ctx.invSbox s j).add st7[j]!) 0 by
    obtain ⟨hz, hl⟩ := this _ z h
    exact ⟨hz, fun j hj => hl j (by simp [List.mem_range']; omega)⟩
  intro l
  induction l with
  | nil => exact fun z hz => ⟨hz, by simp⟩
  | cons j l ih =>
    intro z hz
    obtain ⟨⟨hz', hj⟩, hl⟩ := ih _ hz
    exact ⟨hz', fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hj
      · exact hl t ht⟩

/-- `invShiftSource` inverts `shiftRowsIndex` (checked for every parameter set). -/
theorem invShift_shiftRowsIndex : ∀ p ∈ allParamSets, ∀ i < 4 * p.nst,
    invShiftSource p.nst (shiftRowsIndex p.cipher i / 4) (shiftRowsIndex p.cipher i % 4) = i := by
  decide +kernel

/-- Bytes whose inverse-ShiftRows image is `S(·)` of `A` are ShiftRows of SubBytes of `A`. -/
theorem eq_shiftRows_subBytes {p : ParamSet} (hp : p ∈ allParamSets) {S A : Array UInt8}
    (hS : S.size = 4 * p.nst) (hA : A.size = 4 * p.nst)
    (h : ∀ j < 4 * p.nst, S[invShiftSource p.nst (j / 4) (j % 4)]! = sub A[j]!) :
    S = shiftRows p.cipher (subBytes A) := by
  -- Byte `i` of the right side is `S(A[shiftRowsIndex i])`, and `invShift ∘ shiftRowsIndex = id`.
  obtain ⟨hnb, -, hidx⟩ := cipher_facts p hp
  have hbb : p.cipher.blockBytes = 4 * p.nst := by rw [Shape.blockBytes, hnb]
  apply Array.ext (by simp [shiftRows, hbb, hS])
  intro i h1 h2
  rw [hS] at h1
  rw [← getElem!_pos S i (by omega), ← getElem!_pos (shiftRows p.cipher (subBytes A)) i h2,
    getElem!_shiftRows _ _ (by rw [hbb]; exact h1),
    getElem!_subBytes _ (by rw [hA]; exact (hidx i h1).2.1)]
  have := h _ (hidx i h1).2.1
  rwa [invShift_shiftRowsIndex p hp i h1] at this

/-- `addRoundKey` after XOR with the same round key is the identity. -/
theorem addRoundKey_xorBytes (s : Shape) {Y W : Array UInt8} (hY : Y.size = s.blockBytes) {r : ℕ}
    (hW : s.blockBytes * r + s.blockBytes ≤ W.size) :
    addRoundKey s W r (xorBytes Y (W.extract (s.blockBytes * r) (s.blockBytes * r + s.blockBytes))) =
      Y := by
  rw [← xorBytes_extract s (by simp [xorBytes, hY]) hW]
  apply Array.ext (by simp [xorBytes, hY])
  intro i h1 h2
  simp only [xorBytes, Array.getElem_map, Array.getElem_range]
  rw [getElem!_map_range _ (by simpa [xorBytes] using h1), ← getElem!_pos Y i (by simpa [xorBytes] using h1)]
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- One round pair, soundness: if its constraints vanish on state wires holding the AES state,
the witness holds the next recorded state (the output, in the last pair), and the next state
wires hold the AES state. -/
theorem encStep_sound {p : ParamSet} (hp : p ∈ allParamSets) {output w k : Wires}
    {W X Y : Array UInt8} {Ss : ℕ → Array UInt8} (hk : k.val = bytesBits W)
    (hW : 4 * p.nst * (p.rounds + 1) ≤ W.size)
    (hwit : ∀ r < p.rounds / 2 - 1, (w.extract (32 * p.nst * r) (32 * p.nst)).val = bytesBits (Ss r))
    (hSs : ∀ r, (Ss r).size = 4 * p.nst)
    (hout : output.val = bytesBits Y) (hY : Y.size = 4 * p.nst)
    {zs : Prop × Wires} {r : ℕ} (hr : r < p.rounds / 2)
    (hs : zs.2.val = bytesBits (aesState p.cipher W X (2 * r)))
    (h : (encStep p p.proverCtx (holdsSink p.field) output w k zs r).1) :
    zs.1 ∧ (r ≠ p.rounds / 2 - 1 →
        Ss r = shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * r + 1))) ∧
        (encStep p p.proverCtx (holdsSink p.field) output w k zs r).2.val =
          bytesBits (aesState p.cipher W X (2 * r + 2))) ∧
      (r = p.rounds / 2 - 1 → Y = addRoundKey p.cipher W p.rounds
        (shiftRows p.cipher (subBytes (aesState p.cipher W X (p.rounds - 1))))) := by
  obtain ⟨hnb, hR, hidx⟩ := cipher_facts p hp
  obtain ⟨hev, h4⟩ := rounds_facts p hp
  have hbb : p.cipher.blockBytes = 4 * p.nst := by rw [Shape.blockBytes, hnb]
  have hWr : ∀ i ≤ p.rounds, 4 * p.nst * i + 4 * p.nst ≤ W.size := fun i hi => by
    have : 4 * p.nst * i + 4 * p.nst = 4 * p.nst * (i + 1) := by ring
    rw [this]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hW
  have hSTs : (aesState p.cipher W X (2 * r)).size = 4 * p.nst := by rw [size_aesState, hbb]
  have hW2 : 4 * p.nst * (2 * r + 2) ≤ W.size := by
    have := hWr (2 * r + 1) (by omega); nlinarith
  have hA : (aesState p.cipher W X (2 * r + 1)).size = 4 * p.nst := by rw [size_aesState, hbb]
  unfold encStep at h ⊢
  dsimp only at h ⊢
  by_cases hl : r = p.rounds / 2 - 1
  · simp only [hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hS : (output.xor (k.extract (32 * p.nst * p.rounds) (32 * p.nst))).val =
        bytesBits (xorBytes Y (W.extract (4 * p.nst * p.rounds) (4 * p.nst * p.rounds + 4 * p.nst))) :=
      val_xor hout (val_rk hk p (hWr _ le_rfl))
        (by have := hWr p.rounds le_rfl; simp [hY]; omega)
    obtain ⟨hz, hj⟩ := encSboxes_sound h
    refine ⟨hz, fun hne => absurd rfl hne, fun _ => ?_⟩
    have hxs : (xorBytes Y (W.extract (4 * p.nst * p.rounds) (4 * p.nst * p.rounds + 4 * p.nst))).size =
        4 * p.nst := by simp only [xorBytes, Array.size_map, Array.size_range, hY]
    have heq := eq_shiftRows_subBytes hp hxs hA fun j hjl => by
      have := hj j hjl
      rw [getElem!_map_range _ hjl] at this
      rw [← hl] at this
      exact (round_holds_iff hp hs hSTs hk hW2 hS hxs hjl).1 this
    have e := addRoundKey_xorBytes p.cipher (Y := Y) (r := p.rounds) (by rw [hY, hbb])
      (by rw [hbb]; exact hWr _ le_rfl)
    rw [hbb] at e
    conv_lhs => rw [← e]
    rw [heq, show 2 * r + 1 = p.rounds - 1 by omega]
  · have hS := hwit r (by omega)
    simp only [hl, decide_false, Bool.not_false, ↓reduceIte] at h ⊢
    obtain ⟨hz, hj⟩ := encSboxes_sound h
    have heq := eq_shiftRows_subBytes hp (hSs r) hA fun j hjl => by
      have := hj j hjl
      rw [getElem!_map_range _ hjl] at this
      exact (round_holds_iff hp hs hSTs hk hW2 hS (hSs r) hjl).1 this
    refine ⟨hz, fun _ => ⟨heq, ?_⟩, fun h' => h'.elim⟩
    rw [heq] at hS
    rw [val_xor (val_bitwiseMixColumns hS (by simp [shiftRows, hbb, hnb]))
      (val_rk hk p (hWr _ (by omega)))
      (by have := hWr (2 * r + 2) (by omega); simp [mixColumns, shiftRows, hbb]; omega), ← hbb,
      xorBytes_extract _ (by simp [mixColumns, shiftRows]) (by rw [hbb]; exact hWr _ (by omega))]
    rfl

/-- A step of the encryption constraints that holds starts from a condition that holds. -/
theorem encStep_fst {p : ParamSet} {output w k : Wires} {zs : Prop × Wires} {r : ℕ}
    (h : (encStep p p.proverCtx (holdsSink p.field) output w k zs r).1) : zs.1 := by
  unfold encStep at h
  dsimp only at h
  by_cases hl : r = p.rounds / 2 - 1
  · simp only [hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    exact (encSboxes_sound h).1
  · simp only [hl, decide_false, Bool.not_false, ↓reduceIte] at h
    exact (encSboxes_sound h).1

/-- **Soundness of one block**: if the encryption constraints vanish on wires holding the input
block `X`, the key schedule `W`, any witness states `Ss` and any output `Y`, then the witness
states are the AES states and `Y` is the encryption of `X` under `W`. -/
theorem encConstraints_sound {p : ParamSet} (hp : p ∈ allParamSets) {z : Prop}
    {input output w k : Wires} {W X Y : Array UInt8} {Ss : ℕ → Array UInt8}
    (hX : X.size = 4 * p.nst) (hin : input.val = bytesBits X) (hk : k.val = bytesBits W)
    (hW : 4 * p.nst * (p.rounds + 1) ≤ W.size)
    (hwit : ∀ r < p.rounds / 2 - 1, (w.extract (32 * p.nst * r) (32 * p.nst)).val = bytesBits (Ss r))
    (hSs : ∀ r, (Ss r).size = 4 * p.nst)
    (hout : output.val = bytesBits Y) (hY : Y.size = 4 * p.nst)
    (h : p.encConstraints p.proverCtx (holdsSink p.field) z input output w k) :
    z ∧ (∀ r < p.rounds / 2 - 1, Ss r = shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * r + 1)))) ∧
      Y = addRoundKey p.cipher W p.rounds
        (shiftRows p.cipher (subBytes (aesState p.cipher W X (p.rounds - 1)))) := by
  -- Induction on the round pairs, as in `encConstraints_holds`, reading each step backwards.
  obtain ⟨hnb, -, -⟩ := cipher_facts p hp
  obtain ⟨hev, h4⟩ := rounds_facts p hp
  have hbb : p.cipher.blockBytes = 4 * p.nst := by rw [Shape.blockBytes, hnb]
  have hb4 : 4 * p.nst ≤ W.size := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hW
  rw [encConstraints_eq] at h
  set f := encStep p p.proverCtx (holdsSink p.field) output w k
  set z0 : Prop × Wires := (z, input.xor (k.extract 0 (32 * p.nst)))
  have key : ∀ n ≤ p.rounds / 2, ((List.range' 0 n).foldl f z0).1 →
      z ∧ (∀ r < n, r ≠ p.rounds / 2 - 1 →
        Ss r = shiftRows p.cipher (subBytes (aesState p.cipher W X (2 * r + 1)))) ∧
      (n < p.rounds / 2 → ((List.range' 0 n).foldl f z0).2.val =
        bytesBits (aesState p.cipher W X (2 * n))) ∧
      (n = p.rounds / 2 → Y = addRoundKey p.cipher W p.rounds
        (shiftRows p.cipher (subBytes (aesState p.cipher W X (p.rounds - 1))))) := by
    intro n
    induction n with
    | zero =>
      intro _ hz
      refine ⟨hz, fun r hr => absurd hr (by omega), fun _ => ?_, fun h0 => by omega⟩
      have h0 := val_rk hk p (i := 0) (by nlinarith)
      simp only [Nat.mul_zero, Nat.zero_add] at h0
      simp only [List.range'_zero, List.foldl_nil, z0]
      rw [val_xor hin h0 (by simp; omega), ← hbb]
      show _ = bytesBits (addRoundKey p.cipher W 0 X)
      exact congrArg bytesBits (by
        have := xorBytes_extract p.cipher (X := X) (W := W) (r := 0) (by rw [hX, hbb])
          (by rw [hbb]; nlinarith)
        simpa using this)
    | succ n ih =>
      intro hn hf
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        Nat.one_mul] at hf ⊢
      obtain ⟨hz, hS, hst, -⟩ := ih (by omega) (encStep_fst hf)
      obtain ⟨-, hnl, hl⟩ := encStep_sound hp hk hW hwit hSs hout hY (by omega) (hst (by omega)) hf
      refine ⟨hz, fun r hr hne => ?_, fun hlt => ?_, fun heq => hl (by omega)⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
        · exact hS r hr hne
        · exact (hnl hne).1
      · rw [(hnl (by omega)).2]
        congr 2
  obtain ⟨hz, hS, -, hY'⟩ := key _ le_rfl h
  exact ⟨hz, fun r hr => hS r (by omega) (by omega), hY' rfl⟩

/-! ## The recorded states -/

/-- One round of `recordedStates`. -/
def recordStep (s : Shape) (sched : Array UInt8) (acc : Array UInt8 × ByteArray) (round : ℕ) :
    Array UInt8 × ByteArray :=
  let sr := shiftRows s (subBytes acc.1)
  if round % 2 = 0 then (addRoundKey s sched round (mixColumns sr), acc.2 ++ ⟨sr⟩)
  else (addRoundKey s sched round (mixColumns sr), acc.2)

/-- `recordedStates` as a fold of `recordStep` over the rounds. -/
theorem recordedStates_eq (s : Shape) (sched : Array UInt8) (block : ByteArray) :
    recordedStates s sched block = ((List.range' 1 (s.rounds - 1)).foldl (recordStep s sched)
      (addRoundKey s sched 0 ((Array.range s.blockBytes).map fun i => block.get! i),
        ByteArray.empty)).2 := by
  unfold recordedStates recordStep
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  simp only [Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp]
  rfl


/-- The concatenation `f 0 ++ f 1 ++ … ++ f (n - 1)`. -/
def concatBlocks (f : ℕ → Array UInt8) : ℕ → Array UInt8
  | 0 => #[]
  | n + 1 => concatBlocks f n ++ f n

/-- The size of `concatBlocks` of blocks of size `b`. -/
theorem size_concatBlocks {f : ℕ → Array UInt8} {b : ℕ} (h : ∀ q, (f q).size = b) (n : ℕ) :
    (concatBlocks f n).size = b * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [concatBlocks, ih, h, Nat.mul_succ]

/-- Byte `i` of block `q` of `concatBlocks`. -/
theorem getElem!_concatBlocks {f : ℕ → Array UInt8} {b : ℕ} (h : ∀ q, (f q).size = b) {n q i : ℕ}
    (hq : q < n) (hi : i < b) : (concatBlocks f n)[b * q + i]! = (f q)[i]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [concatBlocks, getElem!_def]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · rw [Array.getElem?_append_left (by rw [size_concatBlocks h]; nlinarith)]
      have := ih hq
      simpa only [getElem!_def] using this
    · rw [Array.getElem?_append_right (by rw [size_concatBlocks h]; exact Nat.le_add_right _ _),
        size_concatBlocks h, Nat.add_sub_cancel_left]

/-- Block `q` of `concatBlocks`, extracted. -/
theorem extract_concatBlocks {f : ℕ → Array UInt8} {b : ℕ} (h : ∀ q, (f q).size = b) {n q : ℕ}
    (hq : q < n) : (concatBlocks f n).extract (b * q) (b * q + b) = f q := by
  have hle : b * q + b ≤ b * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq
  apply Array.ext (by simp [size_concatBlocks h, h]; omega)
  intro i h1 h2
  rw [h] at h2
  rw [Array.getElem_extract, ← getElem!_pos, ← getElem!_pos (f q) i, getElem!_concatBlocks h hq h2]

/-- The fold of `recordStep` over the first `m` rounds gives the state after them and the recorded
states before them. -/
theorem recordStep_foldl (s : Shape) (sched X : Array UInt8) (m : ℕ) :
    (List.range' 1 m).foldl (recordStep s sched) (aesState s sched X 0, ByteArray.empty) =
      (aesState s sched X m, ⟨concatBlocks
        (fun q => shiftRows s (subBytes (aesState s sched X (2 * q + 1)))) (m / 2)⟩) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    unfold recordStep
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [Nat.one_mul, Nat.add_comm 1 m]
      simp only [h1, ↓reduceIte, show (m + 1) / 2 = m / 2 by omega]
      rfl
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp only [Nat.one_mul, Nat.add_comm 1 m]
      simp only [h1, ↓reduceIte, show (m + 1) / 2 = m / 2 + 1 by omega]
      refine Prod.ext rfl (ByteArray.ext ?_)
      simp only [ByteArray.data_append, concatBlocks]
      rw [show 2 * (m / 2) + 1 = m by omega]

/-- The recorded states are the states after ShiftRows of rounds `2, 4, …, R - 2`. -/
theorem data_recordedStates (s : Shape) (sched : Array UInt8) (block : ByteArray) :
    (recordedStates s sched block).data = concatBlocks
      (fun q => shiftRows s (subBytes (aesState s sched
        ((Array.range s.blockBytes).map fun i => block.get! i) (2 * q + 1)))) ((s.rounds - 1) / 2) := by
  rw [recordedStates_eq, show addRoundKey s sched 0 ((Array.range s.blockBytes).map fun i => block.get! i) =
    aesState s sched ((Array.range s.blockBytes).map fun i => block.get! i) 0 from rfl, recordStep_foldl]

/-! ## The key schedule's recurrence -/

/-- The word that `expandKey` XORs into word `i - Nk` to make word `i`. -/
def keyWordU (s : Shape) (w : Array UInt8) (rcon : UInt8) (i : ℕ) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let t0 := w[4 * (i - 1)]!
  let t1 := w[4 * (i - 1) + 1]!
  let t2 := w[4 * (i - 1) + 2]!
  let t3 := w[4 * (i - 1) + 3]!
  if i % s.nk == 0 then (sub t1 ^^^ rcon, sub t2, sub t3, sub t0)
  else if s.nk > 6 && i % s.nk == 4 then (sub t0, sub t1, sub t2, sub t3)
  else (t0, t1, t2, t3)

/-- One word of `expandKey`. -/
def keyStep (s : Shape) (acc : Array UInt8 × UInt8) (i : ℕ) : Array UInt8 × UInt8 :=
  let w := acc.1
  let u := keyWordU s w acc.2 i
  let w := w.push (w[4 * (i - s.nk)]! ^^^ u.1)
  let w := w.push (w[4 * (i - s.nk) + 1]! ^^^ u.2.1)
  let w := w.push (w[4 * (i - s.nk) + 2]! ^^^ u.2.2.1)
  let w := w.push (w[4 * (i - s.nk) + 3]! ^^^ u.2.2.2)
  if i % s.nk == 0 then (w, xtime acc.2) else (w, acc.2)

/-- `expandKey` as a fold of `keyStep` over the words from `N_k`. -/
theorem expandKey_eq (s : Shape) (key : ByteArray) :
    expandKey s key = ((List.range' s.nk (s.nb * (s.rounds + 1) - s.nk)).foldl (keyStep s)
      ((Array.range (4 * s.nk)).map fun i => key.get! i, 1)).1 := by
  unfold expandKey
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  simp only [Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp]
  rfl


/-- Pushing a byte leaves the earlier bytes unchanged. -/
theorem getElem!_push_lt {A : Array UInt8} (a : UInt8) {x : ℕ} (h : x < A.size) :
    (A.push a)[x]! = A[x]! := by
  rw [getElem!_pos _ x (by simp; omega), Array.getElem_push_lt h, ← getElem!_pos]

/-- The pushed byte is at the old size. -/
theorem getElem!_push_size (A : Array UInt8) (a : UInt8) : (A.push a)[A.size]! = a := by
  rw [getElem!_pos _ A.size (by simp), Array.getElem_push_eq]

/-- The round constant `x^n` of the key schedule, as a byte. -/
def rconByte (n : ℕ) : UInt8 := (List.range n).foldl (fun r _ => xtime r) 1

/-- The next round constant is `xtime` of the previous one. -/
theorem rconByte_succ (n : ℕ) : rconByte (n + 1) = xtime (rconByte n) := by
  simp [rconByte, List.range_succ]

/-- `keyWordU` of word `i` reads only the words before it. -/
theorem keyWordU_congr (s : Shape) {A B : Array UInt8} (r : UInt8) {i : ℕ} (hi : 1 ≤ i)
    (h : ∀ x < 4 * i, A[x]! = B[x]!) : keyWordU s A r i = keyWordU s B r i := by
  unfold keyWordU
  rw [h _ (by omega), h (4 * (i - 1) + 1) (by omega), h (4 * (i - 1) + 2) (by omega),
    h (4 * (i - 1) + 3) (by omega)]

/-- `i / n` is `(i - 1) / n`, plus one when `n` divides `i`. -/
theorem div_eq_pred_div {n i : ℕ} (_hn : 0 < n) (hi : 1 ≤ i) :
    i / n = (i - 1) / n + if n ∣ i then 1 else 0 := by
  conv_lhs => rw [show i = (i - 1) + 1 by omega]
  rw [Nat.succ_div, show i - 1 + 1 = i by omega]

/-- The key schedule's array: its size, the key, and the recurrence of every later word. -/
theorem expandKey_spec_aux (s : Shape) (hk : 1 ≤ s.nk) (key : ByteArray) (m : ℕ) :
    let acc := (List.range' s.nk m).foldl (keyStep s)
      ((Array.range (4 * s.nk)).map fun i => key.get! i, 1)
    acc.1.size = 4 * (s.nk + m) ∧ acc.2 = rconByte ((s.nk + m - 1) / s.nk) ∧
      (∀ x < 4 * s.nk, acc.1[x]! = key.get! x) ∧
      ∀ i, s.nk ≤ i → i < s.nk + m → ∀ b < 4, acc.1[4 * i + b]! = acc.1[4 * (i - s.nk) + b]! ^^^
        [(keyWordU s acc.1 (rconByte ((i - 1) / s.nk)) i).1,
          (keyWordU s acc.1 (rconByte ((i - 1) / s.nk)) i).2.1,
          (keyWordU s acc.1 (rconByte ((i - 1) / s.nk)) i).2.2.1,
          (keyWordU s acc.1 (rconByte ((i - 1) / s.nk)) i).2.2.2][b]! := by
  induction m with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
    refine ⟨by simp, ?_, fun x hx => by rw [getElem!_map_range _ hx], fun i h1 h2 => by omega⟩
    rw [show (s.nk - 1) / s.nk = 0 from Nat.div_eq_of_lt (by omega)]; rfl
  | succ m ih =>
    simp only at ih ⊢
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    generalize hA : (List.range' s.nk m).foldl (keyStep s)
      ((Array.range (4 * s.nk)).map fun i => key.get! i, 1) = acc at ih
    obtain ⟨A, rc⟩ := acc
    obtain ⟨hsz, hrc, hkey, hrec⟩ := ih
    simp only at hsz hrc hkey hrec
    set i := s.nk + m with hi
    set u := keyWordU s A rc i
    have hB : (keyStep s (A, rc) i).1 = (((A.push (A[4 * (i - s.nk)]! ^^^ u.1)).push
        (A[4 * (i - s.nk) + 1]! ^^^ u.2.1)).push (A[4 * (i - s.nk) + 2]! ^^^ u.2.2.1)).push
        (A[4 * (i - s.nk) + 3]! ^^^ u.2.2.2) := by
      unfold keyStep; split <;> simp (disch := simp only [Array.size_push, hsz]; omega) only [u, getElem!_push_lt]
    have hpre : ∀ x < A.size, (keyStep s (A, rc) i).1[x]! = A[x]! := fun x hx => by
      rw [hB, getElem!_push_lt _ (by simp; omega), getElem!_push_lt _ (by simp; omega),
        getElem!_push_lt _ (by simp; omega), getElem!_push_lt _ hx]
    have hu : keyWordU s (keyStep s (A, rc) i).1 rc i = u :=
      keyWordU_congr s rc (by omega) fun x hx => hpre x (by omega)
    refine ⟨by rw [hB]; simp [hsz]; omega, ?_, fun x hx => by rw [hpre x (by omega), hkey x hx], ?_⟩
    · unfold keyStep
      simp only [beq_iff_eq]
      split
      · rw [hrc, ← rconByte_succ]
        rename_i h; rw [show s.nk + (m + 1) - 1 = i by omega,
          div_eq_pred_div (n := s.nk) (i := i) (by omega) (by rw [hi]; omega)]
        simp [Nat.dvd_of_mod_eq_zero (by simpa using h)]
      · rw [hrc]
        rename_i h; rw [show s.nk + (m + 1) - 1 = i by omega,
          div_eq_pred_div (n := s.nk) (i := i) (by omega) (by rw [hi]; omega)]
        have : ¬ s.nk ∣ i := fun hd => h (by simpa using Nat.mod_eq_zero_of_dvd hd)
        simp [this]
    · intro j h1 h2 b hb
      rw [hpre (4 * (j - s.nk) + b) (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < i + 1 by omega) with hj | rfl
      · rw [hpre (4 * j + b) (by omega), hrec j h1 hj b hb,
          keyWordU_congr s _ (by omega) fun x hx => (hpre x (by omega)).symm]
      · rw [show (i - 1) / s.nk = (s.nk + m - 1) / s.nk from rfl, ← hrc, hu, hB]
        interval_cases b
        · rw [getElem!_push_lt _ (by simp; omega), getElem!_push_lt _ (by simp; omega),
            getElem!_push_lt _ (by simp; omega), show 4 * i + 0 = A.size by omega,
            getElem!_push_size]; rfl
        · rw [getElem!_push_lt _ (by simp; omega), getElem!_push_lt _ (by simp; omega),
            show 4 * i + 1 = (A.push (A[4 * (i - s.nk)]! ^^^ u.1)).size by simp; omega,
            getElem!_push_size]; rfl
        · rw [getElem!_push_lt _ (by simp; omega),
            show 4 * i + 2 = ((A.push (A[4 * (i - s.nk)]! ^^^ u.1)).push
              (A[4 * (i - s.nk) + 1]! ^^^ u.2.1)).size by simp; omega,
            getElem!_push_size]; rfl
        · rw [show 4 * i + 3 = (((A.push (A[4 * (i - s.nk)]! ^^^ u.1)).push
              (A[4 * (i - s.nk) + 1]! ^^^ u.2.1)).push
              (A[4 * (i - s.nk) + 2]! ^^^ u.2.2.1)).size by simp; omega,
            getElem!_push_size]; rfl

end FAEST
