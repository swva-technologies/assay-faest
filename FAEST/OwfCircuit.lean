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
# The one-way function's constraints vanish on the honest witness

scratch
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

theorem bit_xor (a b i : ℕ) : ((a ^^^ b) >>> i) % 2 = (a >>> i) % 2 ^^^ (b >>> i) % 2 := by
  rw [Nat.shiftRight_xor_distrib, show (2 : ℕ) = 2 ^ 1 from rfl, Nat.xor_mod_two_pow]

theorem size_bytesBits (B : Array UInt8) : (bytesBits B).size = 8 * B.size := by
  simp [bytesBits]

theorem getElem!_bytesBits (B : Array UInt8) {i : ℕ} (hi : i < 8 * B.size) :
    (bytesBits B)[i]! = (B[i / 8]!.toNat >>> (i % 8)) % 2 := by
  rw [bytesBits, getElem!_map_range _ hi]

theorem getElem!_eq_of_ext {a b : Array ℕ} (hs : a.size = b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem extract_bytesBits_byte (B : Array UInt8) {j : ℕ} (hj : j < B.size) :
    (bytesBits B).extract (8 * j) (8 * j + 8) = byteBits B[j]!.toNat := by
  apply getElem!_eq_of_ext (by simp [size_bytesBits, byteBits]; omega)
  intro i hi
  have hi : i < 8 := by simp [size_bytesBits] at hi; omega
  rw [getElem!_byteBits _ hi, getElem!_pos _ i (by simp [size_bytesBits]; omega),
    Array.getElem_extract, ← getElem!_pos, getElem!_bytesBits _ (by omega)]
  rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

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

theorem val_ofBytes (b : ByteArray) : (Wires.ofBytes b).val = bytesBits b.data := by
  unfold Wires.ofBytes Wires.const bytesBits
  rfl

theorem val_xor {a b : Wires} {A B : Array UInt8} (ha : a.val = bytesBits A)
    (hb : b.val = bytesBits B) (h : A.size = B.size) :
    (a.xor b).val = bytesBits (xorBytes A B) := by
  simp only [Wires.xor, ha, hb]; exact xor_bytesBits A B h

theorem val_addConst {a : Wires} {A C : Array UInt8} (ha : a.val = bytesBits A)
    (h : A.size = C.size) :
    (a.addConst (bytesBits C)).val = bytesBits (xorBytes A C) := by
  rw [← xor_bytesBits A C h]
  simp only [Wires.addConst, ha]
  refine Array.map_congr_left fun i hi => ?_
  rw [Array.mem_range] at hi
  rw [Array.getD_eq_getD_getElem?, getElem!_pos (bytesBits C) i (by simp [size_bytesBits, size_bytesBits] at hi ⊢; omega)]
  simp [getElem?_pos (bytesBits C) i (by simp [size_bytesBits] at hi ⊢; omega)]

theorem val_extract {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) {o n : ℕ}
    (h : o + n ≤ A.size) :
    (a.extract (8 * o) (8 * n)).val = bytesBits (A.extract o (o + n)) := by
  simp only [Wires.extract, ha]; exact extract_bytesBits A h

/-- The bytes `perm 0, …, perm (n - 1)` of `A`. -/
def permBytes (A : Array UInt8) (n : ℕ) (perm : ℕ → ℕ) : Array UInt8 :=
  (Array.range n).map fun j => A[perm j]!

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


theorem invAffine_bits_all : (List.range 256).all (fun b => (List.range 8).all fun k =>
    (((0 ^^^ (b >>> ((k + 7) % 8)) % 2) ^^^ (b >>> ((k + 5) % 8)) % 2) ^^^
      (b >>> ((k + 2) % 8)) % 2) ^^^ (5 >>> k) % 2 ==
      ((invAffineByte b.toUInt8).toNat >>> k) % 2) = true := by
  decide +kernel

theorem invAffine_bits (b : UInt8) {k : ℕ} (hk : k < 8) :
    (((0 ^^^ (b.toNat >>> ((k + 7) % 8)) % 2) ^^^ (b.toNat >>> ((k + 5) % 8)) % 2) ^^^
      (b.toNat >>> ((k + 2) % 8)) % 2) ^^^ (5 >>> k) % 2 = ((invAffineByte b).toNat >>> k) % 2 := by
  have h := List.all_eq_true.1 invAffine_bits_all b.toNat (List.mem_range.2 b.toNat_lt)
  have h' := List.all_eq_true.1 h k (List.mem_range.2 hk)
  simpa using h'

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

theorem xtime_bits_all : (List.range 256).all (fun b => (List.range 8).all fun k =>
    ((xtime b.toUInt8).toNat >>> k) % 2 ==
      (xtList k).foldl (fun acc t => acc ^^^ (b >>> t) % 2) 0) = true := by
  decide +kernel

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

theorem bitwiseMixColumns_eq (w : Wires) (nst : ℕ) :
    bitwiseMixColumns w nst = w.linear (mixRows nst) := by
  unfold bitwiseMixColumns mixRows
  dsimp only
  congr 1
  refine Array.map_congr_left fun i _ => ?_
  generalize i % 8 = k
  rcases k with _ | _ | _ | _ | _ | k <;> rfl

theorem xor_xor_cancel_left (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem foldl_xor_init (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun x y => x ^^^ f y) a = a ^^^ l.foldl (fun x y => x ^^^ f y) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 ^^^ f t), Nat.zero_xor,
      Nat.xor_assoc]

theorem lt_of_mem_xtList {k t : ℕ} (hk : k < 8) (ht : t ∈ xtList k) : t < 8 := by
  interval_cases k <;> simp [xtList] at ht <;> omega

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

end FAEST
