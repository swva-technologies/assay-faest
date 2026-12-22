/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ConstraintList
public import FAEST.ProverAlgebra
public import Assay.Vole.QuickSilver

/-!
# The constraint system as multivariate polynomials

The executable constraints are polynomials in `Δ` whose coefficients come from the witness's VOLE
tags and bits. This file runs the same circuit on multivariate polynomials in the witness's bits
and shows, relation by relation (`GRel`, `LRel`, `WRel`, `PRel`, `CRel`), that each executable
constraint is QuickSilver's check polynomial (`Assay.Vole.checkPoly`) of a polynomial of degree at
most 2 or 7 in the bits. The result is `constraintPolys`, the one-way function's constraint
polynomials, and `toPolynomial_owfConstraintList`.
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Polynomial
open Assay.Vole (checkPoly line)

section Forms

variable {F : BinaryField} {σ : Type}

namespace SWires

/-- `Wires.extract` on forms. -/
noncomputable def extract (s : Array (MvPolynomial σ (AdjoinRoot F.modulus))) (off n : ℕ) : Array (MvPolynomial σ (AdjoinRoot F.modulus)) := s.extract off (off + n)

/-- `Wires.xor` on forms. -/
noncomputable def xor (a b : Array (MvPolynomial σ (AdjoinRoot F.modulus))) : Array (MvPolynomial σ (AdjoinRoot F.modulus)) := (Array.range a.size).map fun i => a[i]! + b[i]!

variable (F) in
/-- `Wires.addConst` on forms. -/
noncomputable def addConst (s : Array (MvPolynomial σ (AdjoinRoot F.modulus))) (bits : Array ℕ) : Array (MvPolynomial σ (AdjoinRoot F.modulus)) :=
  (Array.range s.size).map fun i => s[i]! + MvPolynomial.C (F.elem (bits.getD i 0))

/-- `Wires.linear` on forms. -/
noncomputable def linear (s : Array (MvPolynomial σ (AdjoinRoot F.modulus))) (rows : Array (List ℕ)) : Array (MvPolynomial σ (AdjoinRoot F.modulus)) :=
  rows.map fun r => r.foldl (fun acc i => acc + s[i]!) 0

variable (F σ) in
/-- `Wires.const` on forms. -/
noncomputable def const (bits : Array ℕ) : Array (MvPolynomial σ (AdjoinRoot F.modulus)) := bits.map fun b => MvPolynomial.C (F.elem b)

end SWires

namespace SWires

variable (F) in
/-- `invAffine` on forms. -/
noncomputable def invAffine (w : Array (MvPolynomial σ (AdjoinRoot F.modulus))) (n : ℕ) :
    Array (MvPolynomial σ (AdjoinRoot F.modulus)) :=
  let rows := (Array.range (8 * n)).map fun i =>
    let b := 8 * (i / 8)
    let k := i % 8
    [b + (k + 7) % 8, b + (k + 5) % 8, b + (k + 2) % 8]
  addConst F (linear w rows) ((Array.range (8 * n)).map fun i => (5 >>> (i % 8)) % 2)

/-- `Wires.permuteBytes` on forms. -/
noncomputable def permuteBytes (w : Array (MvPolynomial σ (AdjoinRoot F.modulus))) (n : ℕ)
    (perm : ℕ → ℕ) : Array (MvPolynomial σ (AdjoinRoot F.modulus)) :=
  linear w ((Array.range (8 * n)).map fun i => [8 * perm (i / 8) + i % 8])

/-- `bitwiseMixColumns` on forms. -/
noncomputable def bitwiseMixColumns (w : Array (MvPolynomial σ (AdjoinRoot F.modulus)))
    (nst : ℕ) : Array (MvPolynomial σ (AdjoinRoot F.modulus)) :=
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
  linear w rows

end SWires

end Forms

section Linear

variable (F : BinaryField) [Fact (Irreducible F.modulus)] {σ : Type}
  (T V : σ → AdjoinRoot F.modulus)

/-- A form of degree at most one whose check polynomial is the line of slope `v` through `t`:
the tag `t` and the value `v` of a wire, as field elements. -/
def GRel (t v : AdjoinRoot F.modulus) (ℓ : MvPolynomial σ (AdjoinRoot F.modulus)) : Prop :=
  ℓ.totalDegree ≤ 1 ∧ checkPoly ℓ 1 T V = line t v

/-- A wire whose tag `t` and bit `v` the form `ℓ` describes. -/
def LRel (t v : ℕ) (ℓ : MvPolynomial σ (AdjoinRoot F.modulus)) : Prop :=
  GRel F T V (F.elem t) (F.elem v) ℓ ∧ v ≤ 1

variable {F T V}

/-- `GRel` is closed under addition. -/
theorem GRel.add {t v t' v' : AdjoinRoot F.modulus} {ℓ ℓ' : MvPolynomial σ (AdjoinRoot F.modulus)}
    (h : GRel F T V t v ℓ) (h' : GRel F T V t' v' ℓ') : GRel F T V (t + t') (v + v') (ℓ + ℓ') :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le h.1 h'.1), by
    rw [Vole.checkPoly_add, h.2, h'.2]; simp only [line, map_add]; ring⟩

/-- `GRel` holds at zero. -/
theorem GRel.zero : GRel F T V 0 0 (0 : MvPolynomial σ (AdjoinRoot F.modulus)) :=
  ⟨by simp, by rw [← MvPolynomial.C_0, Vole.checkPoly_C]; simp [line]⟩

/-- `GRel` is closed under scaling by a field element. -/
theorem GRel.smul (c : AdjoinRoot F.modulus) {t v : AdjoinRoot F.modulus}
    {ℓ : MvPolynomial σ (AdjoinRoot F.modulus)} (h : GRel F T V t v ℓ) :
    GRel F T V (c * t) (c * v) (MvPolynomial.C c * ℓ) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (by simpa using h.1), by
    rw [Vole.checkPoly_C_mul, h.2]; simp only [line, map_mul]; ring⟩

/-- `GRel` holds at a constant, with zero tag. -/
theorem GRel.const (c : AdjoinRoot F.modulus) :
    GRel F T V 0 c (MvPolynomial.C c : MvPolynomial σ (AdjoinRoot F.modulus)) :=
  ⟨by simp, by rw [Vole.checkPoly_C]; simp [line]⟩

/-- `GRel` holds at a variable, with its tag and value. -/
theorem GRel.var (i : σ) : GRel F T V (T i) (V i) (MvPolynomial.X i) :=
  ⟨by simp [MvPolynomial.totalDegree_X], Vole.checkPoly_X i T V⟩

/-- `LRel` is closed under XOR, as addition of forms. -/
theorem LRel.add {t v t' v' : ℕ} {ℓ ℓ' : MvPolynomial σ (AdjoinRoot F.modulus)}
    (h : LRel F T V t v ℓ) (h' : LRel F T V t' v' ℓ') :
    LRel F T V (t ^^^ t') (v ^^^ v') (ℓ + ℓ') := by
  refine ⟨?_, bit_xor_le h.2 h'.2⟩
  rw [elem_xor, elem_xor]; exact h.1.add h'.1

/-- `LRel` holds at zero. -/
theorem LRel.zero : LRel F T V 0 0 (0 : MvPolynomial σ (AdjoinRoot F.modulus)) :=
  ⟨by rw [elem_zero]; exact GRel.zero, le_of_eq rfl |>.trans (Nat.zero_le _)⟩

/-- `LRel` holds at the default entries. -/
theorem LRel.default : LRel F T V default default
    (default : MvPolynomial σ (AdjoinRoot F.modulus)) := LRel.zero

/-- `LRel` holds at a constant bit, with zero tag. -/
theorem LRel.const {b : ℕ} (hb : b ≤ 1) :
    LRel F T V 0 b (MvPolynomial.C (F.elem b) : MvPolynomial σ (AdjoinRoot F.modulus)) :=
  ⟨by rw [elem_zero]; exact GRel.const _, hb⟩

/-- XOR folds of related wires. -/
theorem LRel.foldl {ι : Type} (ts vs : ι → ℕ) (ls : ι → MvPolynomial σ (AdjoinRoot F.modulus))
    (h : ∀ i, LRel F T V (ts i) (vs i) (ls i)) (r : List ι) {t v : ℕ}
    {ℓ : MvPolynomial σ (AdjoinRoot F.modulus)} (h0 : LRel F T V t v ℓ) :
    LRel F T V (r.foldl (fun acc i => acc ^^^ ts i) t) (r.foldl (fun acc i => acc ^^^ vs i) v)
      (r.foldl (fun acc i => acc + ls i) ℓ) := by
  -- One XOR per element of the list.
  induction r generalizing t v ℓ with
  | nil => exact h0
  | cons i r ih => exact ih (h0.add (h i))

variable (F T V) in
/-- The forms `s` describe the wires `w`, entry by entry. -/
def WRel (w : Wires) (s : Array (MvPolynomial σ (AdjoinRoot F.modulus))) : Prop :=
  w.val.size = s.size ∧ w.tag.size = s.size ∧ ∀ i : ℕ, LRel F T V w.tag[i]! w.val[i]! s[i]!


/-- `WRel` is preserved by extraction. -/
theorem WRel.extract {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot F.modulus))} (h : WRel F T V w s) (off n : ℕ) :
    WRel F T V (w.extract off n) (SWires.extract s off n) := by
  refine ⟨by simp [Wires.extract, SWires.extract, h.1], by simp [Wires.extract, SWires.extract, h.2.1],
    fun i => ?_⟩
  simp only [Wires.extract, SWires.extract, getElem!_extract_eq]
  split_ifs
  · exact h.2.2 _
  · exact LRel.default

/-- `WRel` is preserved by appending. -/
theorem WRel.append {a b : Wires} {s s' : Array (MvPolynomial σ (AdjoinRoot F.modulus))} (h : WRel F T V a s) (h' : WRel F T V b s') :
    WRel F T V (a.append b) (s ++ s') := by
  refine ⟨by simp [Wires.append, h.1, h'.1], by simp [Wires.append, h.2.1, h'.2.1], fun i => ?_⟩
  simp only [Wires.append, getElem!_append_eq, h.1, h.2.1]
  split_ifs
  · exact h.2.2 _
  · exact h'.2.2 _

/-- `WRel` is preserved by XOR. -/
theorem WRel.xor {a b : Wires} {s s' : Array (MvPolynomial σ (AdjoinRoot F.modulus))} (h : WRel F T V a s) (h' : WRel F T V b s') :
    WRel F T V (a.xor b) (SWires.xor s s') := by
  refine ⟨by simp [Wires.xor, SWires.xor, h.1], by simp [Wires.xor, SWires.xor, h.2.1], fun i => ?_⟩
  simp only [Wires.xor, SWires.xor, getElem!_map_range_eq, h.1, h.2.1]
  split_ifs
  · exact (h.2.2 i).add (h'.2.2 i)
  · exact LRel.default

/-- `WRel` is preserved by adding constant bits. -/
theorem WRel.addConst {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot F.modulus))} (h : WRel F T V w s) {bits : Array ℕ}
    (hb : ∀ i, bits.getD i 0 ≤ 1) : WRel F T V (w.addConst bits) (SWires.addConst F s bits) := by
  refine ⟨by simp [Wires.addConst, SWires.addConst, h.1],
    by simp [Wires.addConst, SWires.addConst, h.2.1], fun i => ?_⟩
  simp only [Wires.addConst, SWires.addConst, getElem!_map_range_eq, h.1]
  split_ifs with hi
  · have := (h.2.2 i).add (LRel.const (F := F) (T := T) (V := V) (hb i))
    rwa [Nat.xor_zero] at this
  · have h0 := h.2.2 i
    rw [getElem!_neg w.val i (by rw [h.1]; omega), getElem!_neg s i (by omega)] at h0
    exact h0

/-- `WRel` is preserved by linear maps given by rows of indices. -/
theorem WRel.linear {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot F.modulus))} (h : WRel F T V w s) (rows : Array (List ℕ)) :
    WRel F T V (w.linear rows) (SWires.linear s rows) := by
  refine ⟨by simp [Wires.linear, SWires.linear], by simp [Wires.linear, SWires.linear], fun i => ?_⟩
  simp only [Wires.linear, SWires.linear, getElem!_map_eq]
  split_ifs
  · exact LRel.foldl _ _ _ (fun k => h.2.2 k) _ LRel.zero
  · exact LRel.default

/-- `WRel` holds at constant bits. -/
theorem WRel.const {bits : Array ℕ} (hb : ∀ i, bits.getD i 0 ≤ 1) :
    WRel F T V (Wires.const bits) (SWires.const F σ bits) := by
  refine ⟨by simp [Wires.const, SWires.const], by simp [Wires.const, SWires.const], fun i => ?_⟩
  simp only [Wires.const, SWires.const, getElem!_map_eq]
  split_ifs with hi
  · have := LRel.const (F := F) (T := T) (V := V) (hb i)
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      at this
    rw [getElem!_pos bits i hi, getElem!_pos (Array.replicate bits.size 0) i (by simpa using hi),
      Array.getElem_replicate]
    exact this
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]; exact LRel.default

/-- `WRel` holds at the wires of a byte array, as constants. -/
theorem WRel.ofBytes (b : ByteArray) :
    WRel F T V (Wires.ofBytes b) (SWires.const F σ ((Array.range (8 * b.size)).map fun i =>
      (b.get! (i / 8)).toNat >>> (i % 8) % 2)) :=
  WRel.const fun i => by
    erw [← Array.getElem!_eq_getD]; rw [getElem!_map_range_eq]
    split_ifs
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    · exact Nat.zero_le _

end Linear


section Circuit

variable {F : BinaryField} [Fact (Irreducible F.modulus)] {σ : Type}
  {T V : σ → AdjoinRoot F.modulus}


/-- `WRel` is preserved by the bitwise inverse affine map. -/
theorem WRel.invAffine {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot F.modulus))}
    (h : WRel F T V w s) (n : ℕ) : WRel F T V (FAEST.invAffine w n) (SWires.invAffine F s n) :=
  (h.linear _).addConst fun i => by
    erw [← Array.getElem!_eq_getD]; rw [getElem!_map_range_eq]
    split_ifs
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    · exact Nat.zero_le _

/-- `WRel` is preserved by byte permutations. -/
theorem WRel.permuteBytes {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot F.modulus))}
    (h : WRel F T V w s) (n : ℕ) (perm : ℕ → ℕ) :
    WRel F T V (w.permuteBytes n perm) (SWires.permuteBytes s n perm) := h.linear _

/-- `WRel` is preserved by the bitwise MixColumns. -/
theorem WRel.bitwiseMixColumns {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot F.modulus))}
    (h : WRel F T V w s) (nst : ℕ) :
    WRel F T V (FAEST.bitwiseMixColumns w nst) (SWires.bitwiseMixColumns s nst) := h.linear _

end Circuit

namespace ParamSet

variable (p : ParamSet)

/-- `keyexpForward` on forms. -/
noncomputable def keyexpForwardS {σ : Type}
    (w : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) := Id.run do
  let nk := p.nk
  let mut y := SWires.extract w 0 p.lambda
  let mut iwd := p.lambda
  for j in [nk:4 * (p.rounds + 1)] do
    if j % nk = 0 || (nk > 6 && j % nk = 4) then
      y := y ++ SWires.extract w iwd 32
      iwd := iwd + 32
    else
      y := y ++ SWires.xor (SWires.extract y (32 * (j - nk)) 32) (SWires.extract y (32 * (j - 1)) 32)
  return y

/-- `keyexpBackward` on forms. -/
noncomputable def keyexpBackwardS {σ : Type}
    (x k : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) := Id.run do
  let mut out : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) := #[]
  let mut iwd := 0
  for j in [0:p.ske] do
    let mut xt := SWires.xor (SWires.extract x (8 * j) 8) (SWires.extract k (iwd + (j % 4) * 8) 8)
    if j % p.rconEvery = 0 then xt := SWires.addConst p.field xt (byteBits (rcon (j / p.rconEvery)))
    out := out ++ SWires.invAffine p.field xt 1
    if j % 4 = 3 then iwd := iwd + p.iwdInc
  return out

variable {p} [Fact (Irreducible p.field.modulus)] {σ : Type}
  {T V : σ → AdjoinRoot p.field.modulus}

/-- `byteBits` has bit entries. -/
theorem getD_byteBits_le (b i : ℕ) : (byteBits b).getD i 0 ≤ 1 := by
  erw [← Array.getElem!_eq_getD]
  by_cases hi : i < 8
  · interval_cases i <;> simp [byteBits] <;> omega
  · rw [getElem!_neg _ i (by simp [byteBits]; omega)]; exact Nat.zero_le _

/-- `WRel` holds at empty wires. -/
theorem WRel.empty : WRel p.field T V ⟨#[], #[]⟩
    (#[] : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :=
  ⟨rfl, rfl, fun i => by
    rw [getElem!_neg _ i (by simp), getElem!_neg _ i (by simp)]
    exact LRel.default⟩

/-- `WRel` is preserved by `keyexpForward`. -/
theorem _root_.FAEST.WRel.keyexpForward {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (h : WRel p.field T V w s) : WRel p.field T V (p.keyexpForward w) (p.keyexpForwardS s) := by
  -- The same loop on both sides, with the same word positions.
  unfold ParamSet.keyexpForward keyexpForwardS
  simp only [Id.run, bind_pure_comp]
  refine forIn_range_from_rel (fun (x : Wires × ℕ)
    (y : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) × ℕ) =>
      WRel p.field T V x.1 y.1 ∧ x.2 = y.2) _ _ _ _ _ _
    ⟨h.extract 0 p.lambda, rfl⟩ ?_ |>.1
  rintro j - - ⟨x, i⟩ ⟨y, i'⟩ ⟨hxy, rfl⟩
  dsimp only
  split
  · exact ⟨hxy.append (h.extract _ _), rfl⟩
  · exact ⟨hxy.append ((hxy.extract _ _).xor (hxy.extract _ _)), rfl⟩

/-- `WRel` is preserved by `keyexpBackward`. -/
theorem _root_.FAEST.WRel.keyexpBackward {x k : Wires}
    {s t : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (hx : WRel p.field T V x s) (hk : WRel p.field T V k t) :
    WRel p.field T V (p.keyexpBackward x k) (p.keyexpBackwardS s t) := by
  -- The same loop on both sides, with the same key positions.
  unfold ParamSet.keyexpBackward keyexpBackwardS
  simp only [Id.run, bind_pure_comp]
  refine forIn_range_from_rel (fun (x : Wires × ℕ)
    (y : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) × ℕ) =>
      WRel p.field T V x.1 y.1 ∧ x.2 = y.2) _ _ _ _ _ _ ⟨WRel.empty, rfl⟩ ?_ |>.1
  rintro j - - ⟨o, i⟩ ⟨o', i'⟩ ⟨ho, rfl⟩
  dsimp only
  have hxt := (hx.extract (8 * j) 8).xor (hk.extract (i + j % 4 * 8) 8)
  have hc := hxt.addConst (getD_byteBits_le (rcon (j / p.rconEvery)))
  split_ifs
  · exact ⟨ho.append (hc.invAffine 1), rfl⟩
  · exact ⟨ho.append (hc.invAffine 1), rfl⟩
  · exact ⟨ho.append (hxt.invAffine 1), rfl⟩
  · exact ⟨ho.append (hxt.invAffine 1), rfl⟩

end ParamSet

section Polys

variable (F : BinaryField) [Fact (Irreducible F.modulus)] {σ : Type}
  (T V : σ → AdjoinRoot F.modulus)

/-- The executable polynomial `P` is the check polynomial of `g` at bound `e`, on the tags `T`
and the values `V`, and `g` has degree at most `e`. -/
def PRel (e : ℕ) (P : Poly) (g : MvPolynomial σ (AdjoinRoot F.modulus)) : Prop :=
  P.toPolynomial F = checkPoly g e T V ∧ g.totalDegree ≤ e

variable {F T V}

/-- `PRel` is closed under addition at the same degree. -/
theorem PRel.add {e : ℕ} {P Q : Poly} {g h : MvPolynomial σ (AdjoinRoot F.modulus)}
    (hP : PRel F T V e P g) (hQ : PRel F T V e Q h) : PRel F T V e (P.add Q) (g + h) :=
  ⟨by rw [Poly.toPolynomial_add, hP.1, hQ.1, Vole.checkPoly_add],
   (MvPolynomial.totalDegree_add _ _).trans (max_le hP.2 hQ.2)⟩

/-- `PRel` is closed under multiplication, adding the degrees. -/
theorem PRel.mul (hF : F.WellFormed) {e f : ℕ} {P Q : Poly}
    {g h : MvPolynomial σ (AdjoinRoot F.modulus)}
    (hP : PRel F T V e P g) (hQ : PRel F T V f Q h) :
    PRel F T V (e + f) (Poly.mul F P Q) (g * h) :=
  ⟨by rw [Poly.toPolynomial_mul hF, hP.1, hQ.1, Vole.checkPoly_mul hP.2 hQ.2],
   (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.2 hQ.2)⟩

/-- `PRel` is closed under scaling by a constant. -/
theorem PRel.scale (hF : F.WellFormed) {e : ℕ} {P : Poly}
    {g : MvPolynomial σ (AdjoinRoot F.modulus)} (c : ℕ) (hP : PRel F T V e P g) :
    PRel F T V e (Poly.scale F c P) (MvPolynomial.C (F.elem c) * g) :=
  ⟨by rw [Poly.toPolynomial_scale hF, hP.1, Vole.checkPoly_C_mul],
   (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hP.2)⟩

/-- `PRel` is closed under shifting, raising the degree. -/
theorem PRel.shift {e : ℕ} {P : Poly} {g : MvPolynomial σ (AdjoinRoot F.modulus)} (k : ℕ)
    (hP : PRel F T V e P g) : PRel F T V (e + k) (Poly.shift k P) g :=
  ⟨by rw [Poly.toPolynomial_shift, hP.1, add_comm e k, Vole.checkPoly_raise hP.2],
   hP.2.trans (by omega)⟩

/-- `PRel` holds at a constant, of degree zero. -/
theorem PRel.const (c : ℕ) :
    PRel F T V 0 #[c] (MvPolynomial.C (F.elem c) : MvPolynomial σ (AdjoinRoot F.modulus)) :=
  ⟨by rw [Vole.checkPoly_C]; simp [Poly.toPolynomial], by simp⟩

/-- `PRel` holds at a tag-bit pair, of degree one. -/
theorem PRel.pair {t v : ℕ} {g : MvPolynomial σ (AdjoinRoot F.modulus)}
    (h : GRel F T V (F.elem t) (F.elem v) g) : PRel F T V 1 #[t, v] g :=
  ⟨by rw [h.2]; simp [Poly.toPolynomial, Finset.sum_range_succ, line, add_comm], h.1⟩

/-- `PRel` holds at a wire's pair, of degree one. -/
theorem PRel.wire {w : Wires} {s : Array (MvPolynomial σ (AdjoinRoot F.modulus))}
    (h : WRel F T V w s) (i : ℕ) : PRel F T V 1 (w.poly i) s[i]! :=
  PRel.pair (h.2.2 i).1

/-- `GRel` is preserved by a fold of additions. -/
theorem GRel.foldl {ι : Type} (ts vs : ι → ℕ) (ls : ι → MvPolynomial σ (AdjoinRoot F.modulus))
    (h : ∀ i, GRel F T V (F.elem (ts i)) (F.elem (vs i)) (ls i)) (r : List ι) {t v : ℕ}
    {ℓ : MvPolynomial σ (AdjoinRoot F.modulus)} (h0 : GRel F T V (F.elem t) (F.elem v) ℓ) :
    GRel F T V (F.elem (r.foldl (fun acc i => acc ^^^ ts i) t))
      (F.elem (r.foldl (fun acc i => acc ^^^ vs i) v)) (r.foldl (fun acc i => acc + ls i) ℓ) := by
  -- One sum per element of the list.
  induction r generalizing t v ℓ with
  | nil => exact h0
  | cons i r ih =>
    refine ih ?_
    rw [elem_xor, elem_xor]
    exact h0.add (h i)

end Polys

namespace ParamSet

variable (p : ParamSet)

/-- `bc` on forms: `Σ C(β^i) xᵢ`. -/
noncomputable def bcS {σ : Type} (xs : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    MvPolynomial σ (AdjoinRoot p.field.modulus) :=
  (List.range 8).foldl (fun acc i => acc + MvPolynomial.C (p.field.elem p.betaPowers[i]!) * xs[i]!) 0

/-- `sqBits` on forms. -/
noncomputable def sqBitsS {σ : Type} (t : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) :=
  let t7 := t[6]! + t[7]!
  let t1 := t[4]! + t7
  #[t[0]! + t[4]! + t[6]!, t1, t[1]! + t[5]!, t1 + t[5]!, t[2]! + t[4]! + t[7]!,
    t[5]! + t[6]!, t[3]! + t[5]!, t7]

/-- The conjugates of byte `j` on forms: forms of degree one, by the linear map `sqBits`. -/
noncomputable def conjugatesS {σ : Type} (w : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (j : ℕ) : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) :=
  (Array.range 8).map fun i => p.bcS (p.sqBitsS^[i] (w.extract (8 * j) (8 * j + 8)))

/-- The S-box polynomial on forms (`sbox_eval`). -/
noncomputable def sboxS {σ : Type} (w : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (j : ℕ) : MvPolynomial σ (AdjoinRoot p.field.modulus) :=
  let y := p.conjugatesS w j
  let c := p.sboxConstants
  let C (k : ℕ) : MvPolynomial σ (AdjoinRoot p.field.modulus) := MvPolynomial.C (p.field.elem c[k]!)
  let p1 := (Array.range 4).map fun i => y[2 * i]! * y[2 * i + 1]!
  let f1 := (Array.range 4).map fun i => C (2 * i) * y[2 * i + 1]! + C (2 * i + 1) * y[2 * i]!
  let p2 := (Array.range 2).map fun i => p1[2 * i]! * p1[2 * i + 1]!
  let f2 := (Array.range 2).map fun i => f1[2 * i]! * p1[2 * i + 1]! + f1[2 * i + 1]! * p1[2 * i]!
  (f2[0]! * p2[1]! + f2[1]! * p2[0]!) + C 8

/-- The inverse S-box polynomial on forms (`inverse_sbox_eval`). -/
noncomputable def invSboxS {σ : Type} (s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (j : ℕ) : MvPolynomial σ (AdjoinRoot p.field.modulus) :=
  let y := p.conjugatesS s j
  (List.range' 2 6).foldl (fun b i => b * y[i]!) y[1]!

/-- MixColumns on polynomials in the witness's variables. -/
noncomputable def mixColumnsS {σ : Type} (st : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (nst : ℕ) : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) :=
  (Array.range (4 * nst)).map fun i =>
    let c := 4 * (i / 4)
    let r := i % 4
    let a (k : ℕ) := st[c + (r + k) % 4]!
    let sum := (a 0 + a 1) + (a 2 + a 3)
    (a 0 + sum) + MvPolynomial.C (p.field.elem p.betaPowers[1]!) * (a 0 + a 1)

/-- The key schedule's constraints on forms (`expkey_constraints`), and the round keys. -/
noncomputable def expkeyConstraintsS {σ : Type} (z : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (w : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) ×
      Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) := Id.run do
  let k := p.keyexpForwardS w
  let wFlat := p.keyexpBackwardS (SWires.extract w p.lambda (8 * p.ske)) k
  let mut z := z
  let mut iwd := 32 * (p.nk - 1)
  for jj in [0:p.ske / 4] do
    let j := 4 * jj
    for r in [0:4] do
      let r' := if p.lambda = 256 && j % 8 ≠ 0 then r else (r + 1) % 4
      let kc := p.conjugatesS k ((iwd + 8 * r') / 8)
      let wc := p.conjugatesS wFlat (j + r)
      z := z ++ [(false, kc[1]! * wc[0]! + kc[0]!)]
      z := z ++ [(false, kc[0]! * wc[1]! + wc[0]!)]
    iwd := iwd + p.iwdInc
  return (z, k)

/-- The encryption constraints of one block on forms (`enc_constraints`). -/
noncomputable def encConstraintsS {σ : Type}
    (z : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (input output w k : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) := Id.run do
  let nst := p.nst
  let nb := 4 * nst
  let bits := 32 * nst
  let rk (i : ℕ) := SWires.extract k (bits * i) bits
  let mut z := z
  let mut state := SWires.xor input (rk 0)
  for r in [0:p.rounds / 2] do
    let sb := (Array.range nb).map fun j => p.sboxS state j
    let sr := (Array.range nb).map fun i => sb[shiftSource nst (i / 4) (i % 4)]!
    let mc := p.mixColumnsS sr nst
    let kr := rk (2 * r + 1)
    let st7 := (Array.range nb).map fun j => mc[j]! + (p.conjugatesS kr j)[0]!
    let last := r = p.rounds / 2 - 1
    let sTilde := if last then SWires.xor output (rk p.rounds) else SWires.extract w (bits * r) bits
    let sdd := SWires.permuteBytes sTilde nb fun i => invShiftSource nst (i / 4) (i % 4)
    let s := SWires.invAffine p.field sdd nb
    for j in [0:nb] do
      z := z ++ [(true, p.invSboxS s j + st7[j]!)]
    if !last then
      state := SWires.xor (SWires.bitwiseMixColumns sTilde nst) (rk (2 * r + 2))
  return z

/-- The one-way function's constraints on forms (`constraints_prover`, after the bit
constraints). -/
noncomputable def owfConstraintsS {σ : Type}
    (z : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (w : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) (owfIn owfOut : ByteArray) :
    List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) := Id.run do
  let blockBits := 32 * p.nst
  let mut z := z ++ [(false, w[0]! * w[1]!)]
  let mut input : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) := #[]
  let mut output : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) := #[]
  let mut k : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)) := #[]
  if p.em then
    let sched := VCVio.Algorithms.Rijndael.expandKey p.cipher owfIn
    k := SWires.const p.field σ
      (Wires.ofBytes ⟨sched.extract 0 ((p.rounds + 1) * (blockBits / 8))⟩).val
    input := SWires.extract w 0 blockBits
    output := SWires.addConst p.field input (Wires.ofBytes owfOut).val
  else
    input := SWires.const p.field σ (Wires.ofBytes owfIn).val
    output := SWires.const p.field σ (Wires.ofBytes owfOut).val
    let (z', k') := p.expkeyConstraintsS z w
    z := z'
    k := k'
  for b in [0:p.beta] do
    if b = 1 then input := SWires.addConst p.field input #[1]
    z := p.encConstraintsS z input (SWires.extract output (b * blockBits) blockBits)
      (SWires.extract w (p.lke + b * p.lenc) p.lenc) k
  return z

variable {p} [Fact (Irreducible p.field.modulus)] {σ : Type}
  {T V : σ → AdjoinRoot p.field.modulus}

/-- `LRel` is preserved by squaring the bits of a byte. -/
theorem lrel_sqBits {t v : Array ℕ} {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (h : ∀ k : ℕ, LRel p.field T V t[k]! v[k]! s[k]!) (k : ℕ) :
    LRel p.field T V (sqBits t)[k]! (sqBits v)[k]! (p.sqBitsS s)[k]! := by
  -- Each output is a sum of inputs.
  by_cases hk : k < 8
  · interval_cases k
    · exact ((h 0).add (h 4)).add (h 6)
    · exact (h 4).add ((h 6).add (h 7))
    · exact (h 1).add (h 5)
    · exact ((h 4).add ((h 6).add (h 7))).add (h 5)
    · exact ((h 2).add (h 4)).add (h 7)
    · exact (h 5).add (h 6)
    · exact (h 3).add (h 5)
    · exact (h 6).add (h 7)
  · rw [getElem!_neg _ k (by simp [sqBits]; omega), getElem!_neg _ k (by simp [sqBits]; omega),
      getElem!_neg _ k (by simp [sqBitsS]; omega)]
    exact LRel.default

/-- `GRel` holds at the byte combination of bits that satisfy `LRel`. -/
theorem grel_bc (hF : p.field.WellFormed) {t v : Array ℕ}
    {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (h : ∀ k : ℕ, LRel p.field T V t[k]! v[k]! s[k]!) :
    GRel p.field T V (p.field.elem (p.proverCtx.bc t)) (p.field.elem (p.proverCtx.bc v))
      (p.bcS s) := by
  -- A sum of the wires scaled by the powers of `β`.
  unfold ProverCtx.bc bcS
  refine GRel.foldl _ _ _ (fun k => ?_) _ (by rw [elem_zero]; exact GRel.zero)
  simp only [proverCtx]
  rw [BinaryField.elem_mul _ hF, BinaryField.elem_mul _ hF, mul_comm (p.field.elem t[k]!), mul_comm (p.field.elem v[k]!)]
  exact (h k).1.smul _

/-- Squaring bits keeps them bits. -/
theorem bits_sqBits {xs : Array ℕ} (h : ∀ k : ℕ, xs[k]! ≤ 1) (k : ℕ) : (sqBits xs)[k]! ≤ 1 := by
  -- Each output is an XOR of bits.
  by_cases hk : k < 8
  · interval_cases k
    · exact bit_xor_le (bit_xor_le (h 0) (h 4)) (h 6)
    · exact bit_xor_le (h 4) (bit_xor_le (h 6) (h 7))
    · exact bit_xor_le (h 1) (h 5)
    · exact bit_xor_le (bit_xor_le (h 4) (bit_xor_le (h 6) (h 7))) (h 5)
    · exact bit_xor_le (bit_xor_le (h 2) (h 4)) (h 7)
    · exact bit_xor_le (h 5) (h 6)
    · exact bit_xor_le (h 3) (h 5)
    · exact bit_xor_le (h 6) (h 7)
  · rw [getElem!_neg _ k (by simp [sqBits]; omega)]; exact Nat.zero_le _

/-- The bits of a byte from eight bits. -/
theorem byteBits_of_bits {xs : Array ℕ} (h : ∀ k : ℕ, xs[k]! ≤ 1) (k : ℕ) (hk : k < 8) :
    (byteBits (xs[0]! + 2 * xs[1]! + 4 * xs[2]! + 8 * xs[3]! + 16 * xs[4]! + 32 * xs[5]! +
      64 * xs[6]! + 128 * xs[7]!))[k]! = xs[k]! := by
  -- Read bit `k` of the sum by division.
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  interval_cases k <;>
    simp only [byteBits, Nat.shiftRight_eq_div_pow] <;> simp <;> omega

/-- The byte combination reads only the first eight entries. -/
theorem bc_congr (ctx : ProverCtx) {xs ys : Array ℕ} (h : ∀ k < 8, xs[k]! = ys[k]!) :
    ctx.bc xs = ctx.bc ys := by
  unfold ProverCtx.bc
  exact List.foldl_ext _ _ _ fun acc i hi => by rw [h i (List.mem_range.1 hi)]

/-- Squaring bits reads only the first eight entries. -/
theorem sqBits_congr {xs ys : Array ℕ} (h : ∀ k < 8, xs[k]! = ys[k]!) : sqBits xs = sqBits ys := by
  simp only [sqBits, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- On bits, `sqBits` squares the embedded byte. -/
theorem elem_bc_sqBits (hp : p ∈ allParamSets) {xs : Array ℕ} (h : ∀ k : ℕ, xs[k]! ≤ 1) :
    p.field.elem (p.proverCtx.bc (sqBits xs)) = p.field.elem (p.proverCtx.bc xs) ^ 2 := by
  -- `xs` reads as the bits of a byte `b`.
  set b := xs[0]! + 2 * xs[1]! + 4 * xs[2]! + 8 * xs[3]! + 16 * xs[4]! + 32 * xs[5]! +
      64 * xs[6]! + 128 * xs[7]! with hb
  have hbb : ∀ k < 8, xs[k]! = (byteBits b)[k]! := fun k hk => (byteBits_of_bits h k hk).symm
  have hb256 : b < 256 := by
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
    have := h 7
    omega
  rw [sqBits_congr hbb, bc_congr _ hbb]
  exact elem_byteCombineSq hp hb256

/-- `conjValue v i` is the `2^i`-th power of `v`. -/
theorem elem_conjValue (hF : p.field.WellFormed) (v i : ℕ) :
    p.field.elem (conjValue p.field v i) = p.field.elem v ^ (2 ^ i) := by
  -- One squaring per step.
  induction i with
  | zero => simp [conjValue]
  | succ i ih =>
    simp only [conjValue, Function.iterate_succ_apply'] at ih ⊢
    rw [BinaryField.elem_mul _ hF, ih, ← sq, ← pow_mul, pow_succ]

/-- The byte combination of the `i`-fold squared bits is the `i`-th conjugate of the byte
combination. -/
theorem elem_bc_iterate_sqBits (hp : p ∈ allParamSets) {xs : Array ℕ} (h : ∀ k : ℕ, xs[k]! ≤ 1)
    (i : ℕ) :
    p.field.elem (p.proverCtx.bc (sqBits^[i] xs)) =
      p.field.elem (conjValue p.field (p.proverCtx.bc xs) i) := by
  -- One squaring per step, on bits throughout.
  rw [elem_conjValue (field_wellFormed hp)]
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih (bits_sqBits h), elem_bc_sqBits hp h, ← pow_mul,
      pow_succ']

/-- `LRel` is preserved by iterated squaring of bits. -/
theorem lrel_iterate_sqBits {t v : Array ℕ} {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (h : ∀ k : ℕ, LRel p.field T V t[k]! v[k]! s[k]!) (i : ℕ) (k : ℕ) :
    LRel p.field T V (sqBits^[i] t)[k]! (sqBits^[i] v)[k]! (p.sqBitsS^[i] s)[k]! := by
  induction i generalizing t v s with
  | zero => exact h k
  | succ i ih => exact ih (lrel_sqBits h)

/-- **The conjugates are forms of degree one**, on bits. -/
theorem prel_conjugates (hp : p ∈ allParamSets) {w : Wires}
    {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))} (h : WRel p.field T V w s)
    (j : ℕ) {i : ℕ} (hi : i < 8) :
    PRel p.field T V 1 (p.proverCtx.conjugates w j)[i]! (p.conjugatesS s j)[i]! := by
  -- The tags and values of the byte's wires go through `sqBits` alike.
  have hb : ∀ k : ℕ, LRel p.field T V (w.tag.extract (8 * j) (8 * j + 8))[k]!
      (w.val.extract (8 * j) (8 * j + 8))[k]! (s.extract (8 * j) (8 * j + 8))[k]! := fun k => by
    simp only [getElem!_extract_eq]
    split_ifs
    · exact h.2.2 _
    · exact LRel.default
  rw [conjugates_eq, getElem!_map_range _ hi, conjugatesS, getElem!_map_range _ hi]
  refine PRel.pair ?_
  have := grel_bc (field_wellFormed hp) (lrel_iterate_sqBits hb i)
  rwa [elem_bc_iterate_sqBits hp (fun k => (hb k).2)] at this

/-- **The S-box polynomial is the check polynomial of its form**, of degree at most 7. -/
theorem prel_sbox (hp : p ∈ allParamSets) {w : Wires}
    {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))} (h : WRel p.field T V w s) (j : ℕ) :
    PRel p.field T V 7 (p.proverCtx.sbox w j) (p.sboxS s j) := by
  -- The products of `sbox_eval`, degree by degree, as in `top_sbox`.
  have hF := field_wellFormed hp
  have hy : ∀ i < 8, PRel p.field T V 1 (p.proverCtx.conjugates w j)[i]! (p.conjugatesS s j)[i]! :=
    fun i hi => prel_conjugates hp h j hi
  have hp1 : ∀ k < 4, PRel p.field T V 2
      (Poly.mul p.field (p.proverCtx.conjugates w j)[2 * k]! (p.proverCtx.conjugates w j)[2 * k + 1]!)
      ((p.conjugatesS s j)[2 * k]! * (p.conjugatesS s j)[2 * k + 1]!) :=
    fun k hk => (hy _ (by omega)).mul hF (hy _ (by omega))
  have hf1 : ∀ k < 4, PRel p.field T V 1
      ((Poly.scale p.field p.sboxConstants[2 * k]! (p.proverCtx.conjugates w j)[2 * k + 1]!).add
        (Poly.scale p.field p.sboxConstants[2 * k + 1]! (p.proverCtx.conjugates w j)[2 * k]!))
      (MvPolynomial.C (p.field.elem p.sboxConstants[2 * k]!) * (p.conjugatesS s j)[2 * k + 1]! +
        MvPolynomial.C (p.field.elem p.sboxConstants[2 * k + 1]!) * (p.conjugatesS s j)[2 * k]!) :=
    fun k hk => ((hy _ (by omega)).scale hF _).add ((hy _ (by omega)).scale hF _)
  unfold ProverCtx.sbox sboxS
  simp only [getElem!_map_range _ (show (0 : ℕ) < 2 by omega),
    getElem!_map_range _ (show (1 : ℕ) < 2 by omega),
    getElem!_map_range _ (show (0 : ℕ) < 4 by omega), getElem!_map_range _ (show (1 : ℕ) < 4 by omega),
    getElem!_map_range _ (show (2 : ℕ) < 4 by omega), getElem!_map_range _ (show (3 : ℕ) < 4 by omega)]
  have e1 := hp1 0 (by omega); have e2 := hp1 1 (by omega)
  have e3 := hp1 2 (by omega); have e4 := hp1 3 (by omega)
  have g1 := hf1 0 (by omega); have g2 := hf1 1 (by omega)
  have g3 := hf1 2 (by omega); have g4 := hf1 3 (by omega)
  exact (((g1.mul hF e2).add (g2.mul hF e1)).mul hF (e3.mul hF e4) |>.add
    (((g3.mul hF e4).add (g4.mul hF e3)).mul hF (e1.mul hF e2))).add
    ((PRel.const _).shift 7)

/-- `PRel` is preserved by a fold of products. -/
theorem prel_foldl_mul {F : BinaryField} [Fact (Irreducible F.modulus)]
    {T V : σ → AdjoinRoot F.modulus} (hF : F.WellFormed) (ys : ℕ → Poly)
    (gs : ℕ → MvPolynomial σ (AdjoinRoot F.modulus))
    (hy : ∀ i, 1 ≤ i → i < 8 → PRel F T V 1 (ys i) (gs i)) :
    ∀ (n : ℕ) (b : Poly) (g : MvPolynomial σ (AdjoinRoot F.modulus)) (e : ℕ), 2 + n ≤ 8 →
      PRel F T V e b g →
      PRel F T V (e + n) ((List.range' 2 n).foldl (fun b i => Poly.mul F b (ys i)) b)
        ((List.range' 2 n).foldl (fun b i => b * gs i) g)
  | 0, b, g, e, _, hb => by simpa using hb
  | n + 1, b, g, e, hn, hb => by
    rw [List.range'_concat, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have := (prel_foldl_mul hF ys gs hy n b g e (by omega) hb).mul hF
      (hy (2 + 1 * n) (by omega) (by omega))
    simpa [Nat.add_assoc] using this

/-- **The inverse S-box polynomial is the check polynomial of its form**, of degree at most 7. -/
theorem prel_invSbox (hp : p ∈ allParamSets) {w : Wires}
    {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))} (h : WRel p.field T V w s) (j : ℕ) :
    PRel p.field T V 7 (p.proverCtx.invSbox w j) (p.invSboxS s j) := by
  -- Six products onto the conjugate `x^2`, each raising the degree by one.
  unfold ProverCtx.invSbox invSboxS
  exact prel_foldl_mul (field_wellFormed hp) (fun i => (p.proverCtx.conjugates w j)[i]!)
    (fun i => (p.conjugatesS s j)[i]!) (fun i _ hi => prel_conjugates hp h j hi) 6 _ _ 1
    (by omega) (prel_conjugates hp h j (by omega))

/-- MixColumns keeps the relation, entry by entry. -/
theorem prel_mixColumns (hp : p ∈ allParamSets) {st : Array Poly}
    {sts : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))} {nst e : ℕ}
    (hst : ∀ i < 4 * nst, PRel p.field T V e st[i]! sts[i]!) {i : ℕ} (hi : i < 4 * nst) :
    PRel p.field T V e (p.proverCtx.mixColumns st nst)[i]! (p.mixColumnsS sts nst)[i]! := by
  -- Each output is a sum of inputs of the same column, and `β` times one.
  have ha : ∀ k, PRel p.field T V e st[4 * (i / 4) + (i % 4 + k) % 4]!
      sts[4 * (i / 4) + (i % 4 + k) % 4]! := fun k => hst _ (by omega)
  unfold ProverCtx.mixColumns mixColumnsS
  rw [getElem!_map_range _ hi, getElem!_map_range _ hi]
  exact ((ha 0).add (((ha 0).add (ha 1)).add ((ha 2).add (ha 3)))).add
    (((ha 0).add (ha 1)).scale (field_wellFormed hp) _)

end ParamSet

section Lists

variable {F : BinaryField} [Fact (Irreducible F.modulus)] {σ : Type}
  {T V : σ → AdjoinRoot F.modulus}

variable (F T V) in
/-- A recorded constraint and its polynomial: the same degree, and the executable polynomial is
the check polynomial of the form at that degree. -/
def CRel (c : Constraint) (d : Bool × MvPolynomial σ (AdjoinRoot F.modulus)) : Prop :=
  c.1 = d.1 ∧ PRel F T V (if c.1 then 7 else 2) c.2 d.2

/-- `PRel` holds at the default entries. -/
theorem PRel.default {e : ℕ} :
    PRel F T V e default (default : MvPolynomial σ (AdjoinRoot F.modulus)) :=
  ⟨by rw [show (Inhabited.default : Poly) = #[] from rfl, Poly.toPolynomial_empty,
      show (Inhabited.default : MvPolynomial σ (AdjoinRoot F.modulus)) = MvPolynomial.C 0 from
        (MvPolynomial.C_0).symm, Vole.checkPoly_C]; simp, by simp [show
      (Inhabited.default : MvPolynomial σ (AdjoinRoot F.modulus)) = 0 from rfl]⟩

/-- `CRel` holds at a degree-2 constraint whose polynomial satisfies `PRel` at degree 2. -/
theorem CRel.deg2 {P : Poly} {g : MvPolynomial σ (AdjoinRoot F.modulus)} (h : PRel F T V 2 P g) :
    CRel F T V (false, P) (false, g) := ⟨rfl, h⟩

/-- `CRel` holds at a degree-7 constraint whose polynomial satisfies `PRel` at degree 7. -/
theorem CRel.deg7 {P : Poly} {g : MvPolynomial σ (AdjoinRoot F.modulus)} (h : PRel F T V 7 P g) :
    CRel F T V (true, P) (true, g) := ⟨rfl, h⟩

/-- `List.Forall₂ CRel` is preserved by appending a related pair. -/
theorem forall2_snoc {l : List Constraint} {m : List (Bool × MvPolynomial σ (AdjoinRoot F.modulus))}
    (h : List.Forall₂ (CRel F T V) l m) {c : Constraint}
    {d : Bool × MvPolynomial σ (AdjoinRoot F.modulus)} (hcd : CRel F T V c d) :
    List.Forall₂ (CRel F T V) (l ++ [c]) (m ++ [d]) :=
  List.rel_append h (List.Forall₂.cons hcd List.Forall₂.nil)

end Lists

namespace ParamSet

variable {p : ParamSet} [Fact (Irreducible p.field.modulus)] {σ : Type}
  {T V : σ → AdjoinRoot p.field.modulus}

/-- The key schedule's constraints run on wires and on forms are related by `CRel`, constraint by
constraint. -/
theorem forall2_expkeyConstraints (hp : p ∈ allParamSets) {w : Wires}
    {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))} (h : WRel p.field T V w s)
    {z : List Constraint} {z' : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (hz : List.Forall₂ (CRel p.field T V) z z') :
    List.Forall₂ (CRel p.field T V) (p.expkeyConstraints p.proverCtx .collect z w).1
        (p.expkeyConstraintsS z' s).1 ∧
      WRel p.field T V (p.expkeyConstraints p.proverCtx .collect z w).2
        (p.expkeyConstraintsS z' s).2 := by
  have hF := field_wellFormed hp
  have hk := WRel.keyexpForward (p := p) h
  have hb := WRel.keyexpBackward (p := p) (h.extract p.lambda (8 * p.ske)) hk
  unfold expkeyConstraints expkeyConstraintsS
  simp only [Id.run, bind_pure_comp]
  constructor
  · refine (forIn_range_from_rel (fun (x : List Constraint × ℕ)
      (y : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) × ℕ) =>
        List.Forall₂ (CRel p.field T V) x.1 y.1 ∧ x.2 = y.2) _ _ _ _ _ _ ⟨hz, rfl⟩ ?_).1
    rintro jj - - ⟨x, i⟩ ⟨y, i'⟩ ⟨hxy, rfl⟩
    refine ⟨?_, rfl⟩
    refine forIn_range_from_rel (List.Forall₂ (CRel p.field T V)) _ _ _ _ _ _ hxy ?_
    rintro r - - x' y' hx'y'
    simp only [ConstraintSink.collect]
    generalize (i + 8 * if (decide (p.lambda = 256) && decide (4 * jj % 8 ≠ 0)) = true then r
      else (r + 1) % 4) / 8 = a
    have k0 := prel_conjugates hp hk a (i := 0) (by omega)
    have k1 := prel_conjugates hp hk a (i := 1) (by omega)
    have w0 := prel_conjugates hp hb (4 * jj + r) (i := 0) (by omega)
    have w1 := prel_conjugates hp hb (4 * jj + r) (i := 1) (by omega)
    have c1 : PRel p.field T V 2 _ _ := (k1.mul hF w0).add (k0.shift 1)
    have c2 : PRel p.field T V 2 _ _ := (k0.mul hF w1).add (w0.shift 1)
    exact forall2_snoc (forall2_snoc hx'y' (CRel.deg2 c1)) (CRel.deg2 c2)
  · exact hk

/-- `PRel` at an entry of `(range n).map`. -/
theorem prel_getElem!_map_range {e : ℕ} {f : ℕ → Poly}
    {g : ℕ → MvPolynomial σ (AdjoinRoot p.field.modulus)} {n : ℕ}
    (h : ∀ i < n, PRel p.field T V e (f i) (g i)) (i : ℕ) :
    PRel p.field T V e ((Array.range n).map f)[i]! ((Array.range n).map g)[i]! := by
  rw [getElem!_map_range_eq, getElem!_map_range_eq]
  split_ifs with hi
  · exact h i hi
  · exact PRel.default

/-- The encryption constraints run on wires and on forms are related by `CRel`, constraint by
constraint. -/
theorem forall2_encConstraints (hp : p ∈ allParamSets) {input output w k : Wires}
    {si so sw sk : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (hi : WRel p.field T V input si) (ho : WRel p.field T V output so)
    (hw : WRel p.field T V w sw) (hk : WRel p.field T V k sk)
    {z : List Constraint} {z' : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (hz : List.Forall₂ (CRel p.field T V) z z') :
    List.Forall₂ (CRel p.field T V) (p.encConstraints p.proverCtx .collect z input output w k)
        (p.encConstraintsS z' si so sw sk) := by
  -- The same rounds on both sides; each S-box constraint is related by `prel_invSbox`.
  have hF := field_wellFormed hp
  have hrk : ∀ i, WRel p.field T V (k.extract (32 * p.nst * i) (32 * p.nst))
      (SWires.extract sk (32 * p.nst * i) (32 * p.nst)) := fun i => hk.extract _ _
  unfold encConstraints encConstraintsS
  simp only [Id.run, bind_pure_comp]
  refine (forIn_range_from_rel (fun (x : List Constraint × Wires)
      (y : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) ×
        Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) =>
        List.Forall₂ (CRel p.field T V) x.1 y.1 ∧ WRel p.field T V x.2 y.2) _ _ _ _ _ _
      ⟨hz, hi.xor (hrk 0)⟩ ?_).1
  rintro r - - ⟨x, st⟩ ⟨y, st'⟩ ⟨hxy, hst⟩
  dsimp only at hxy hst ⊢
  have hT : WRel p.field T V
      (if r = p.rounds / 2 - 1 then output.xor (k.extract (32 * p.nst * p.rounds) (32 * p.nst))
        else w.extract (32 * p.nst * r) (32 * p.nst))
      (if r = p.rounds / 2 - 1 then
        SWires.xor so (SWires.extract sk (32 * p.nst * p.rounds) (32 * p.nst))
        else SWires.extract sw (32 * p.nst * r) (32 * p.nst)) := by
    split_ifs
    · exact ho.xor (hrk _)
    · exact hw.extract _ _
  have hs := (hT.permuteBytes (4 * p.nst) fun i => invShiftSource p.nst (i / 4) (i % 4)).invAffine
    (4 * p.nst)
  have hsb := prel_getElem!_map_range (n := 4 * p.nst) fun j _ => prel_sbox hp hst j
  have hsr := prel_getElem!_map_range (n := 4 * p.nst) fun i _ => hsb (shiftSource p.nst (i / 4) (i % 4))
  have hst7 := prel_getElem!_map_range (n := 4 * p.nst) fun j hj =>
    (prel_mixColumns hp (fun i _ => hsr i) hj).add
      ((prel_conjugates hp (hrk (2 * r + 1)) j (i := 0) (by omega)).shift 6)
  simp only [Id.run_bind]
  split
  · refine ⟨?_, (hT.bitwiseMixColumns _).xor (hrk _)⟩
    refine forIn_range_from_rel _ _ _ _ _ _ _ hxy ?_
    rintro j - hj x' y' hx'y'
    simp only [ConstraintSink.collect]
    exact forall2_snoc hx'y' (CRel.deg7 ((prel_invSbox hp hs j).add (hst7 j)))
  · refine ⟨?_, hst⟩
    refine forIn_range_from_rel _ _ _ _ _ _ _ hxy ?_
    rintro j - hj x' y' hx'y'
    simp only [ConstraintSink.collect]
    exact forall2_snoc hx'y' (CRel.deg7 ((prel_invSbox hp hs j).add (hst7 j)))

/-- The one-way function's constraints run on wires and on forms are related by `CRel`, constraint
by constraint. -/
theorem forall2_owfConstraints (hp : p ∈ allParamSets) {w : Wires}
    {s : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))} (h : WRel p.field T V w s)
    (owfIn owfOut : ByteArray) :
    List.Forall₂ (CRel p.field T V) (p.owfConstraintList p.proverCtx w owfIn owfOut)
        (p.owfConstraintsS [] s owfIn owfOut) := by
  -- The key-bit constraint, the key schedule or the public key, then the blocks.
  have hF := field_wellFormed hp
  have h0 : List.Forall₂ (CRel p.field T V) ([] ++ [(false, Poly.mul p.field (w.poly 0) (w.poly 1))])
      ([] ++ [(false, s[0]! * s[1]!)]) :=
    forall2_snoc List.Forall₂.nil (CRel.deg2 ((PRel.wire h 0).mul hF (PRel.wire h 1)))
  have hone : ∀ i, (#[1] : Array ℕ).getD i 0 ≤ 1 := fun i => by
    erw [← Array.getElem!_eq_getD]
    by_cases hi : i < 1
    · rw [getElem!_pos _ i (by simpa using hi)]; simp
    · rw [getElem!_neg _ i (by simpa using hi)]; exact Nat.zero_le _
  have hbits : ∀ (b : ByteArray) i, (Wires.ofBytes b).val.getD i 0 ≤ 1 := fun b i => by
    erw [← Array.getElem!_eq_getD]
    simp only [Wires.ofBytes, Wires.const, getElem!_map_range_eq]
    split_ifs
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    · exact Nat.zero_le _
  have hof : ∀ b : ByteArray,
      WRel p.field T V (Wires.ofBytes b) (SWires.const p.field σ (Wires.ofBytes b).val) :=
    fun b => WRel.ofBytes b
  unfold owfConstraintList owfConstraints owfConstraintsS
  simp only [Id.run, bind_pure_comp]
  split
  · refine (forIn_range_from_rel (fun (x : List Constraint × Wires)
      (y : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) ×
        Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) =>
        List.Forall₂ (CRel p.field T V) x.1 y.1 ∧ WRel p.field T V x.2 y.2) _ _ _ _ _ _
      ⟨h0, h.extract _ _⟩ ?_).1
    rintro b - - ⟨x, st⟩ ⟨y, st'⟩ ⟨hxy, hst⟩
    dsimp only at hxy hst ⊢
    have ho := (h.extract 0 (32 * p.nst)).addConst (hbits owfOut)
    split
    · exact ⟨forall2_encConstraints hp (hst.addConst hone) (ho.extract _ _) (h.extract _ _)
        (hof _) hxy, hst.addConst hone⟩
    · exact ⟨forall2_encConstraints hp hst (ho.extract _ _) (h.extract _ _) (hof _) hxy, hst⟩
  · have hk := forall2_expkeyConstraints hp h h0
    refine (forIn_range_from_rel (fun (x : List Constraint × Wires)
      (y : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) ×
        Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) =>
        List.Forall₂ (CRel p.field T V) x.1 y.1 ∧ WRel p.field T V x.2 y.2) _ _ _ _ _ _
      ?_ ?_).1
    · exact ⟨hk.1, hof _⟩
    rintro b - - ⟨x, st⟩ ⟨y, st'⟩ ⟨hxy, hst⟩
    dsimp only at hxy hst ⊢
    split
    · exact ⟨forall2_encConstraints hp (hst.addConst hone) ((hof _).extract _ _) (h.extract _ _)
        hk.2 hxy, hst.addConst hone⟩
    · exact ⟨forall2_encConstraints hp hst ((hof _).extract _ _) (h.extract _ _) hk.2 hxy, hst⟩

end ParamSet

namespace ParamSet

variable (p : ParamSet)

/-- The witness's variables `X 0, …, X (ℓ - 1)`, as the forms of its wires. -/
noncomputable def witnessForms : Array (MvPolynomial (Fin p.ell) (AdjoinRoot p.field.modulus)) :=
  Array.ofFn MvPolynomial.X

/-- The one-way function's constraints as polynomials in the witness's bits, with their
degrees (`true` for seven, `false` for two), in the order the verifier takes them. -/
noncomputable def constraintPolyList (owfIn owfOut : ByteArray) :
    List (Bool × MvPolynomial (Fin p.ell) (AdjoinRoot p.field.modulus)) :=
  p.owfConstraintsS [] p.witnessForms owfIn owfOut

/-- The number of the one-way function's constraints. -/
noncomputable def constraintCount (owfIn owfOut : ByteArray) : ℕ :=
  (p.constraintPolyList owfIn owfOut).length

/-- **The one-way function's constraint polynomials**: constraint `j` is a polynomial over
`F_{2^λ}` in the `ℓ` witness bits. -/
noncomputable def constraintPolys (owfIn owfOut : ByteArray) :
    Fin (p.constraintCount owfIn owfOut) → MvPolynomial (Fin p.ell) (AdjoinRoot p.field.modulus) :=
  fun j => ((p.constraintPolyList owfIn owfOut)[j.1]'j.2).2

/-- The degree of constraint `j`: seven for an S-box of the encryption, two for the key
schedule's and the key-bit constraint. -/
noncomputable def constraintDegree (owfIn owfOut : ByteArray) (j : Fin (p.constraintCount owfIn owfOut)) :
    ℕ :=
  if ((p.constraintPolyList owfIn owfOut)[j.1]'j.2).1 then 7 else 2

variable {p} [Fact (Irreducible p.field.modulus)]

/-- The witness's wires: `ℓ` bits and their tags. -/
theorem wrel_witnessForms {w : Wires} (hv : w.val.size = p.ell) (ht : w.tag.size = p.ell)
    (hb : ∀ i : ℕ, w.val[i]! ≤ 1) :
    WRel p.field (fun i : Fin p.ell => p.field.elem w.tag[i.1]!)
      (fun i : Fin p.ell => p.field.elem w.val[i.1]!) w p.witnessForms := by
  -- Wire `i` is the variable `X i`, out of range all three are zero.
  refine ⟨by simp [witnessForms, hv], by simp [witnessForms, ht], fun i => ?_⟩
  by_cases hi : i < p.ell
  · rw [witnessForms, getElem!_pos (Array.ofFn MvPolynomial.X) i (by simpa using hi),
      Array.getElem_ofFn]
    exact ⟨GRel.var (F := p.field) (T := fun i : Fin p.ell => p.field.elem w.tag[i.1]!)
      (V := fun i : Fin p.ell => p.field.elem w.val[i.1]!) ⟨i, hi⟩, hb i⟩
  · rw [getElem!_neg w.tag i (by omega), getElem!_neg w.val i (by omega),
      getElem!_neg _ i (by simpa [witnessForms] using hi)]
    exact LRel.default

/-- The executable constraint list and `constraintPolyList` are related by `CRel`, constraint by
constraint. -/
theorem forall2_constraintPolyList (hp : p ∈ allParamSets) {w : Wires} (hv : w.val.size = p.ell)
    (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1) (owfIn owfOut : ByteArray) :
    List.Forall₂ (CRel p.field (fun i : Fin p.ell => p.field.elem w.tag[i.1]!)
        (fun i : Fin p.ell => p.field.elem w.val[i.1]!))
      (p.owfConstraintList p.proverCtx w owfIn owfOut) (p.constraintPolyList owfIn owfOut) :=
  forall2_owfConstraints hp (wrel_witnessForms hv ht hb) owfIn owfOut

/-- The executable constraint list has one entry per constraint polynomial. -/
theorem length_owfConstraintList (hp : p ∈ allParamSets) {w : Wires} (hv : w.val.size = p.ell)
    (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1) (owfIn owfOut : ByteArray) :
    (p.owfConstraintList p.proverCtx w owfIn owfOut).length = p.constraintCount owfIn owfOut :=
  (forall2_constraintPolyList hp hv ht hb owfIn owfOut).length_eq

/-- **The executable constraints are QuickSilver's check polynomials of `constraintPolys`.**
On wires carrying the witness's `ℓ` bits with their tags, constraint `j` of the list the
prover and the verifier take is `Assay.Vole.checkPoly` of `constraintPolys j` at its degree,
on the tags and the values, and that polynomial has total degree at most its degree. -/
theorem toPolynomial_owfConstraintList (hp : p ∈ allParamSets) {w : Wires}
    (hv : w.val.size = p.ell) (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1)
    (owfIn owfOut : ByteArray) (j : Fin (p.constraintCount owfIn owfOut)) :
    ((p.owfConstraintList p.proverCtx w owfIn owfOut)[j.1]'(by
        rw [length_owfConstraintList hp hv ht hb]; exact j.2)).1 =
        decide (p.constraintDegree owfIn owfOut j = 7) ∧
      ((p.owfConstraintList p.proverCtx w owfIn owfOut)[j.1]'(by
        rw [length_owfConstraintList hp hv ht hb]; exact j.2)).2.toPolynomial p.field =
        checkPoly (p.constraintPolys owfIn owfOut j) (p.constraintDegree owfIn owfOut j)
          (fun i : Fin p.ell => p.field.elem w.tag[i.1]!)
          (fun i : Fin p.ell => p.field.elem w.val[i.1]!) ∧
      (p.constraintPolys owfIn owfOut j).totalDegree ≤ p.constraintDegree owfIn owfOut j := by
  -- Entry `j` of the two related lists.
  have h := (forall2_constraintPolyList hp hv ht hb owfIn owfOut).get
    (by rw [length_owfConstraintList hp hv ht hb]; exact j.2) j.2
  simp only [List.get_eq_getElem] at h
  obtain ⟨h1, h2⟩ := h
  unfold constraintPolys constraintDegree
  rw [h1] at h2 ⊢
  refine ⟨?_, h2.1, h2.2⟩
  cases ((p.constraintPolyList owfIn owfOut)[j.1]).1 <;> simp

/-! ## The number of constraints does not depend on the bytes -/

section Count

variable {σ : Type}

/-- The key schedule's constraints add as many entries to lists of one length, whatever the
witness's forms. -/
theorem length_expkeyConstraintsS {z z' : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (hz : z.length = z'.length) (w w' : Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    (p.expkeyConstraintsS z w).1.length = (p.expkeyConstraintsS z' w').1.length := by
  -- Two constraints per step, on both sides.
  unfold expkeyConstraintsS
  simp only [Id.run, bind_pure_comp]
  refine (forIn_range_from_rel (fun (x y : List (Bool × MvPolynomial σ
      (AdjoinRoot p.field.modulus)) × ℕ) => x.1.length = y.1.length ∧ x.2 = y.2) _ _ _ _ _ _
      ?_ ?_).1
  · exact ⟨hz, rfl⟩
  rintro jj - - ⟨x, i⟩ ⟨y, i'⟩ ⟨hxy, rfl⟩
  refine ⟨?_, rfl⟩
  refine forIn_range_from_rel (fun x y : List (Bool × MvPolynomial σ
      (AdjoinRoot p.field.modulus)) => x.length = y.length) _ _ _ _ _ _ hxy ?_
  rintro r - - x' y' hx'y'
  simp [ForInStep.Rel, hx'y']

/-- The encryption constraints add as many entries to lists of one length, whatever the
block's forms. -/
theorem length_encConstraintsS {z z' : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus))}
    (hz : z.length = z'.length) (input output w k input' output' w' k' :
      Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) :
    (p.encConstraintsS z input output w k).length =
      (p.encConstraintsS z' input' output' w' k').length := by
  -- One constraint per byte and round, on both sides.
  unfold encConstraintsS
  simp only [Id.run, bind_pure_comp]
  refine (forIn_range_from_rel (fun (x : List (Bool × MvPolynomial σ
      (AdjoinRoot p.field.modulus)) × Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
      (y : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) ×
        Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) => x.1.length = y.1.length)
      _ _ _ _ _ _ hz ?_)
  rintro r - - ⟨x, st⟩ ⟨y, st'⟩ hxy
  dsimp only at hxy ⊢
  have hin : ∀ (f g : ℕ → List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) →
      Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)),
      (forIn [:4 * p.nst] x fun j s => (pure (ForInStep.yield (s ++ [f j s])) : Id _)).run.length =
        (forIn [:4 * p.nst] y fun j s =>
          (pure (ForInStep.yield (s ++ [g j s])) : Id _)).run.length :=
    fun f g => forIn_range_from_rel (fun x y : List (Bool × MvPolynomial σ
      (AdjoinRoot p.field.modulus)) => x.length = y.length) _ _ _ _ _ _ hxy
      (fun j _ _ x' y' hx'y' => by simp [ForInStep.Rel, hx'y'])
  simp only [Id.run_bind]
  split <;> split <;> exact hin _ _

/-- The one-way function's constraints have a length that does not depend on the bytes. -/
theorem length_owfConstraintsS (w : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
    (owfIn owfOut owfIn' owfOut' : ByteArray) :
    (p.owfConstraintsS [] w owfIn owfOut).length =
      (p.owfConstraintsS [] w owfIn' owfOut').length := by
  -- The same steps on both sides; only the constants differ.
  unfold owfConstraintsS
  simp only [Id.run, bind_pure_comp]
  have hstep : ∀ (k k' : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
      (o o' : Array (MvPolynomial σ (AdjoinRoot p.field.modulus)))
      (a a' : List (Bool × MvPolynomial σ (AdjoinRoot p.field.modulus)) ×
        Array (MvPolynomial σ (AdjoinRoot p.field.modulus))), a.1.length = a'.1.length →
      (forIn [:p.beta] a fun b s => (if b = 1 then pure (ForInStep.yield
          (p.encConstraintsS s.1 (SWires.addConst p.field s.2 #[1])
            (SWires.extract o (b * (32 * p.nst)) (32 * p.nst))
            (SWires.extract w (p.lke + b * p.lenc) p.lenc) k, SWires.addConst p.field s.2 #[1]))
        else pure (ForInStep.yield (p.encConstraintsS s.1 s.2
            (SWires.extract o (b * (32 * p.nst)) (32 * p.nst))
            (SWires.extract w (p.lke + b * p.lenc) p.lenc) k, s.2)) : Id _)).run.1.length =
      (forIn [:p.beta] a' fun b s => (if b = 1 then pure (ForInStep.yield
          (p.encConstraintsS s.1 (SWires.addConst p.field s.2 #[1])
            (SWires.extract o' (b * (32 * p.nst)) (32 * p.nst))
            (SWires.extract w (p.lke + b * p.lenc) p.lenc) k', SWires.addConst p.field s.2 #[1]))
        else pure (ForInStep.yield (p.encConstraintsS s.1 s.2
            (SWires.extract o' (b * (32 * p.nst)) (32 * p.nst))
            (SWires.extract w (p.lke + b * p.lenc) p.lenc) k', s.2)) : Id _)).run.1.length := by
    intro k k' o o' a a' ha
    refine forIn_range_from_rel (fun (x y : List (Bool × MvPolynomial σ
      (AdjoinRoot p.field.modulus)) × Array (MvPolynomial σ (AdjoinRoot p.field.modulus))) =>
        x.1.length = y.1.length) _ _ _ _ _ _ ha ?_
    rintro b - - ⟨x, st⟩ ⟨y, st'⟩ hxy
    dsimp only at hxy ⊢
    split <;> exact length_encConstraintsS hxy _ _ _ _ _ _ _ _
  split
  · exact hstep _ _ _ _ _ _ rfl
  · exact hstep _ _ _ _ _ _ (length_expkeyConstraintsS rfl _ _)

end Count

/-- **The number of constraints does not depend on the bytes.** -/
theorem constraintCount_eq (owfIn owfOut owfIn' owfOut' : ByteArray) :
    p.constraintCount owfIn owfOut = p.constraintCount owfIn' owfOut' :=
  length_owfConstraintsS _ _ _ _ _

end ParamSet

end FAEST
