/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtLift
import Mathlib.Tactic.Ring

/-!
# The CRT tables compute the field product

`Tables.mul u Δ'` is the reference's VOLE-commitment product: the gates multiply `F u` by
`G Δ'`, and the output combines the gates (`W_GATE`) with the residues of `u · Δ` modulo the
tree moduli (`W_TREE`), where `Δ = W_CRT Δ'`. This file proves that it is the product
`u · Δ` in `F_{2^λ}`, for `u` below `2^λ` and `Δ'` below `2^(λ - w_grind)`.

The proof has two halves. `Tables.mul` is XOR-bilinear: the gates are bilinear, the residue
products `treeVec` are an exclusive or of disjoint blocks (`treeProd`), each bilinear because
`pmul` is the product in `F₂[x]` (`toPoly_pmul`), and the output rows are linear. On basis
pairs `(x^i, e_j)` the identity is what `Tables.basisIdentityHolds` checks on the transposed
tables (`lake exe crt_tables`, on every table set): the check is decoded here
(`basisOut_eq_iterate`, `testBit_basisOut`), its right-hand side being `x^i` times column `j`
of `W_CRT` modulo the field polynomial.

## Main results

* `FAEST.Crt.bits_eq_filter` — `bits x` is the increasing list of the set bits of `x`.
* `FAEST.Crt.toPoly_pmul` — `pmul` is the product in `F₂[x]`.
* `FAEST.Crt.Tables.mul_xor_left`, `Tables.mul_xor_right` — `Tables.mul` is XOR-bilinear.
* `FAEST.Crt.Tables.mul_two_pow` — on basis pairs it is the basis check's right-hand side.
* `FAEST.Crt.Tables.elem_mul` — it is the field product, given the checks.
* `FAEST.elem_tables_mul` — the same for each parameter set's derived tables.
-/

@[expose] public section

open Polynomial Assay

namespace FAEST.Crt

/-- `bits`'s inner loop over one word lists that word's set bits, in increasing order. -/
theorem inner_toList (y base : ℕ) (out : Array ℕ) (n : ℕ) (hn : n ≤ 64) :
    (List.foldl (fun o a => if ((y % 2 ^ 64).toUInt64 >>> a.toUInt64 &&& 1 != 0) = true then
        o.push (base + a) else o) out (List.range n)).toList =
      out.toList ++ ((List.range n).filter fun a => y.testBit a).map (base + ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append]
    have hw := wordBit y n (by omega)
    split_ifs with h
    · rw [Array.toList_push, ih (by omega)]
      simp [hw.1 h]
    · rw [ih (by omega)]
      have : y.testBit n = false := by
        cases hb : y.testBit n
        · rfl
        · exact absurd (hw.2 hb) h
      simp [this]

/-- `bits`'s loop after `K` words lists the set bits below `64 K`, in increasing order. -/
theorem bits_loop_toList (x K : ℕ) :
    (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0) (List.range K)).1.toList =
      (List.range (64 * K)).filter fun j => x.testBit j := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hl := bits_loop x K 0
    rw [show List.range (K + 1) = List.range K ++ [K] from List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0) (List.range K) = s
      at ih hl ⊢
    obtain ⟨h1, h2, -⟩ := hl
    have hbit : ∀ b, s.2.1.testBit b = x.testBit (64 * K + b) := fun b => by
      rw [h1, Nat.testBit_shiftRight]
    have hr : List.range (64 * (K + 1)) = List.range (64 * K) ++
        (List.range 64).map (64 * K + ·) := by
      rw [show 64 * (K + 1) = 64 * K + 64 by ring, List.range_add]
    rw [hr, List.filter_append, ← ih, List.filter_map]
    unfold bitsStep
    split_ifs with hw
    · rw [inner_toList _ _ _ 64 le_rfl, h2]
      congr 2
      apply List.filter_congr
      intro a _
      simp [Function.comp, hbit]
    · have h0 : ∀ a ∈ List.range 64, (x.testBit (64 * K + a)) = false := by
        intro a ha
        rw [List.mem_range] at ha
        rw [← hbit]
        cases hb : s.2.1.testBit a
        · rfl
        · have hw' := (wordBit s.2.1 a ha).2 hb
          simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hw
          rw [hw] at hw'
          simp [UInt64.zero_shiftRight] at hw'
      rw [List.filter_eq_nil_iff.2 (by simpa [Function.comp] using h0)]
      simp

/-- `bits x` is the increasing list of the set bits of `x`. -/
theorem bits_eq_filter (x : ℕ) :
    bits x = (List.range (64 * (x.log2 / 64 + 1))).filter fun j => x.testBit j := by
  have hn : bits x = (List.foldl (fun b _ => bitsStep b) ((#[] : Array ℕ), x, 0)
      (List.range (x.log2 / 64 + 1))).1.toList := by
    unfold bits
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp,
      List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Assay.ite_pure_yield, id_map_eq_pure]
    rfl
  rw [hn, bits_loop_toList]

/-- `bits x` has no duplicates. -/
theorem bits_nodup (x : ℕ) : (bits x).Nodup := by
  rw [bits_eq_filter]; exact (List.nodup_range).filter _


/-- `x` is the exclusive or of `2^b` over its set bits `b`. -/
theorem foldl_xor_two_pow_bits (x : ℕ) : (bits x).foldl (fun acc b => acc ^^^ 2 ^ b) 0 = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [foldl_xor_testBit]
  simp only [Nat.testBit_two_pow, Nat.zero_testBit, Bool.false_xor]
  rw [foldl_bxor_eq_of_nodup (bits_nodup x)]
  cases h : x.testBit j
  · exact decide_eq_false fun hm => by rw [(mem_bits x j).1 hm] at h; exact absurd h (by decide)
  · exact decide_eq_true ((mem_bits x j).2 h)


/-- `pmul` as a fold over the bits of its second argument. -/
theorem pmul_eq_foldl (a b : ℕ) : pmul a b =
    (List.range' 0 (b.log2 + 1)).foldl (fun r i => if b >>> i % 2 = 1 then r ^^^ a <<< i else r)
      0 := by
  unfold pmul
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Assay.ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, bind_pure, ← Assay.shiftRight_mod_two_eq_one_iff]
  rfl

/-- `pmul` is the product in `F₂[x]`. -/
theorem toPoly_pmul (a b : ℕ) : toPoly (pmul a b) = toPoly a * toPoly b := by
  rw [pmul_eq_foldl, toPoly_foldl_partial, Nat.mod_eq_of_lt Nat.lt_log2_self]

/-- `pmul` is XOR-linear in its first argument. -/
theorem pmul_xor_left (a a' b : ℕ) : pmul (a ^^^ a') b = pmul a b ^^^ pmul a' b := by
  apply toPoly_injective
  rw [toPoly_xor, toPoly_pmul, toPoly_pmul, toPoly_pmul, toPoly_xor, add_mul]

/-- `pmul` is XOR-linear in its second argument. -/
theorem pmul_xor_right (a b b' : ℕ) : pmul a (b ^^^ b') = pmul a b ^^^ pmul a b' := by
  apply toPoly_injective
  rw [toPoly_xor, toPoly_pmul, toPoly_pmul, toPoly_pmul, toPoly_xor, mul_add]

/-- `pmulmod` is XOR-linear in its first argument. -/
theorem pmulmod_xor_left (a a' b m : ℕ) :
    pmulmod (a ^^^ a') b m = pmulmod a b m ^^^ pmulmod a' b m := by
  simp only [pmulmod, pmul_xor_left, pmod_xor]

/-- `pmulmod` is XOR-linear in its second argument. -/
theorem pmulmod_xor_right (a b b' m : ℕ) :
    pmulmod a (b ^^^ b') m = pmulmod a b m ^^^ pmulmod a b' m := by
  simp only [pmulmod, pmul_xor_right, pmod_xor]

/-- `transposeRows` is `columnsOf`. -/
theorem transposeRows_eq_columnsOf (rows : Array ℕ) (w : ℕ) :
    transposeRows rows w = columnsOf rows w := by
  unfold transposeRows columnsOf
  simp only [set!_or_eq_modify]

/-- The parity of `R` masked by an exclusive or of powers of two, from an accumulator. -/
theorem parity_and_foldl (R : ℕ) (L : List ℕ) (a : ℕ) :
    parity (R &&& L.foldl (fun acc b => acc ^^^ 2 ^ b) a) =
      (parity (R &&& a) ^^ L.foldl (fun acc b => acc ^^ R.testBit b) false) := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    rw [List.foldl_cons, ih, Nat.and_xor_distrib_left, parity_xor, parity_and_two_pow,
      List.foldl_cons, foldl_bxor _ L (false ^^ _)]
    cases parity (R &&& a) <;> simp

/-- The parity of `R ∧ x` is the exclusive or of the bits of `R` at the set bits of `x`. -/
theorem parity_and_eq_foldl (R x : ℕ) :
    parity (R &&& x) = (bits x).foldl (fun acc b => acc ^^ R.testBit b) false := by
  conv_lhs => rw [← foldl_xor_two_pow_bits x]
  rw [parity_and_foldl]; simp [parity_zero]

/-- The set bits of `2^j` are `[j]`. -/
theorem bits_two_pow (j : ℕ) : bits (2 ^ j) = [j] := by
  apply List.perm_singleton.1
  rw [List.perm_ext_iff_of_nodup (bits_nodup _) (List.nodup_singleton j)]
  intro b
  rw [mem_bits, Nat.testBit_two_pow, List.mem_singleton]
  simp [eq_comm]

/-- Combining the rows selected by `2^j` gives row `j`. -/
theorem combine_two_pow (j : ℕ) (rows : Array ℕ) : combine (2 ^ j) rows = rows[j]! := by
  simp [combine, bits_two_pow]

/-- One step of the basis check's right-hand side: multiply by `x` modulo `p`, a polynomial of
degree `lam`. -/
def stepMod (p lam c : ℕ) : ℕ := if (c <<< 1).testBit lam then c <<< 1 ^^^ p else c <<< 1

/-- The basis check's left-hand side for the pair `(x^i, e_j)`, as the check computes it. -/
def basisOut (t : Tables) (i j : ℕ) : ℕ :=
  List.foldl (fun acc b => acc ^^^ (columnsOf t.wTree t.nDelta)[b]!)
    (List.foldl (fun acc g => acc ^^^ (columnsOf t.wGate t.f.size)[g]!) 0
      (bits ((columnsOf t.f t.lam)[i]! &&& (columnsOf t.g t.nDelta)[j]!)))
    (bits (List.foldl (fun x_2 k =>
      (x_2.1 ||| pmulmod
          ((Array.map (fun i => Array.map (fun x => pmod (1 <<< i) x) t.moduli)
            (Array.range t.lam))[i]!)[k]!
          (Array.map (fun x_3 => pmod t.crtCols[j]! x_3) t.moduli)[k]! t.moduli[k]! <<< x_2.2,
        x_2.2 + pdeg t.moduli[k]!)) (0, 0) (List.range t.moduli.size)).1)

/-- On tables that pass the basis check, its left-hand side for `(x^i, e_j)` is `x^i` times column `j` of `W_CRT` modulo `p`, one `stepMod` at a time. -/
theorem basisOut_eq_iterate {t : Tables} {p : ℕ} (h : t.basisIdentityHolds p = true) {i j : ℕ}
    (hj : j < t.nDelta) (hi : i < t.lam) :
    basisOut t i j = (stepMod p t.lam)^[i] t.crtCols[j]! := by
  simp only [Tables.basisIdentityHolds, List.all_eq_true, List.mem_range,
    transposeRows_eq_columnsOf] at h
  have hx := h j hj
  change ((List.range t.lam).foldl (fun (s : Bool × ℕ) i =>
    (s.1 && (fun i c => basisOut t i j == c) i s.2, stepMod p t.lam s.2))
      (true, t.crtCols[j]!)).1 = true at hx
  rw [foldl_check] at hx
  simp only [Bool.true_and, List.all_eq_true, List.mem_range, beq_iff_eq] at hx
  exact hx i hi


/-- The tree residue products as an exclusive or: block `k`, from bit `off`, is
`(a mod m_k) (b mod m_k) mod m_k`. -/
def treeProd : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 0
  | m :: ms, off, a, b => (pmulmod (pmod a m) (pmod b m) m <<< off) ^^^ treeProd ms (off + pdeg m) a b

/-- `pmulmod a b m` has degree below that of a nonzero `m`. -/
theorem pmulmod_lt {a b m : ℕ} (hm : m ≠ 0) : pmulmod a b m < 2 ^ pdeg m := pmod_lt hm

/-- `treeVec`'s fold, from `(vec, off)` with `vec < 2^off`: an exclusive or with `treeProd`, below `2` to the offset plus the degrees. -/
theorem treeVec_fold (a b : ℕ) (ms : List ℕ) (hms : ∀ m ∈ ms, m ≠ 0) (vec off : ℕ)
    (hv : vec < 2 ^ off) :
    (ms.foldl (fun (s : ℕ × ℕ) m => match s with
      | (vec, off) => (vec ||| (pmulmod (pmod a m) (pmod b m) m <<< off), off + pdeg m))
        (vec, off)).1 = vec ^^^ treeProd ms off a b ∧
    (ms.foldl (fun (s : ℕ × ℕ) m => match s with
      | (vec, off) => (vec ||| (pmulmod (pmod a m) (pmod b m) m <<< off), off + pdeg m))
        (vec, off)).1 < 2 ^ (ms.foldl (fun o m => o + pdeg m) off) := by
  induction ms generalizing vec off with
  | nil => simpa [treeProd] using hv
  | cons m ms ih =>
    have hm := hms m (by simp)
    have hP := pmulmod_lt (a := pmod a m) (b := pmod b m) hm
    have hv' : vec ^^^ (pmulmod (pmod a m) (pmod b m) m <<< off) < 2 ^ (off + pdeg m) := by
      apply Nat.xor_lt_two_pow
      · exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
      · rw [Nat.shiftLeft_eq, pow_add, mul_comm (2 ^ off)]
        exact Nat.mul_lt_mul_of_pos_right hP (by positivity)
    simp only [List.foldl_cons, or_shiftLeft_eq_xor hv]
    obtain ⟨h1, h2⟩ := ih (fun m' h => hms m' (by simp [h])) _ _ hv'
    exact ⟨by rw [h1, treeProd, Nat.xor_assoc], h2⟩

/-- For nonzero moduli, `treeVec` is `treeProd`, below `2` to the sum of the moduli's degrees. -/
theorem treeVec_eq_treeProd {moduli : Array ℕ} (hms : ∀ m ∈ moduli, m ≠ 0) (a b : ℕ) :
    treeVec moduli a b = treeProd moduli.toList 0 a b ∧
      treeVec moduli a b < 2 ^ (moduli.foldl (fun o m => o + pdeg m) 0) := by
  have := treeVec_fold a b moduli.toList (fun m h => hms m (by simpa using h)) 0 0 (by simp)
  rw [Nat.zero_xor] at this
  unfold treeVec
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact this

/-- `treeProd` is XOR-linear in `a`. -/
theorem treeProd_xor_left (ms : List ℕ) (off a a' b : ℕ) :
    treeProd ms off (a ^^^ a') b = treeProd ms off a b ^^^ treeProd ms off a' b := by
  induction ms generalizing off with
  | nil => simp [treeProd]
  | cons m ms ih =>
    simp only [treeProd, ih, pmod_xor, pmulmod_xor_left, Nat.shiftLeft_xor_distrib]
    ac_rfl

/-- `treeProd` is XOR-linear in `b`. -/
theorem treeProd_xor_right (ms : List ℕ) (off a b b' : ℕ) :
    treeProd ms off a (b ^^^ b') = treeProd ms off a b ^^^ treeProd ms off a b' := by
  induction ms generalizing off with
  | nil => simp [treeProd]
  | cons m ms ih =>
    simp only [treeProd, ih, pmod_xor, pmulmod_xor_right, Nat.shiftLeft_xor_distrib]
    ac_rfl


/-- The gates that fire on `(u, Δ')`: bit `i` is `F_i(u) ∧ G_i(Δ')`. -/
def Tables.gateMask (t : Tables) (u d : ℕ) : ℕ :=
  (List.range t.f.size).foldl (fun gm i =>
    if parity (t.f[i]! &&& u) && parity (t.g[i]! &&& d) then gm ||| (1 <<< i) else gm) 0

/-- `Tables.mul` as `recombine` of `treeVec` and `gateMask`. -/
theorem Tables.mul_eq (t : Tables) (u d : ℕ) :
    t.mul u d = t.recombine (treeVec t.moduli u (combine d t.crtCols)) (t.gateMask u d) := rfl

/-- Bit `g` of the gate mask: gate `g` exists, and both its forms are odd. -/
theorem Tables.testBit_gateMask (t : Tables) (u d g : ℕ) :
    (t.gateMask u d).testBit g =
      (decide (g < t.f.size) && (parity (t.f[g]! &&& u) && parity (t.g[g]! &&& d))) :=
  testBit_foldl_setBits _ _ _

/-- Bit `r` of `recombine`: `r < λ`, and the parities of rows `r` of `W_TREE` and `W_GATE` differ. -/
theorem Tables.testBit_recombine (t : Tables) (vec gm r : ℕ) :
    (t.recombine vec gm).testBit r = (decide (r < t.lam) &&
      (parity (t.wTree[r]! &&& vec) != parity (t.wGate[r]! &&& gm))) :=
  testBit_foldl_setBits _ _ _

/-- `recombine` is XOR-linear in the residue products and the gates jointly. -/
theorem Tables.recombine_xor (t : Tables) (v v' g g' : ℕ) :
    t.recombine (v ^^^ v') (g ^^^ g') = t.recombine v g ^^^ t.recombine v' g' := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_xor, t.testBit_recombine, t.testBit_recombine, t.testBit_recombine,
    Nat.and_xor_distrib_left, Nat.and_xor_distrib_left, parity_xor, parity_xor]
  cases decide (r < t.lam) <;> cases parity (t.wTree[r]! &&& v) <;>
    cases parity (t.wTree[r]! &&& v') <;> cases parity (t.wGate[r]! &&& g) <;>
    cases parity (t.wGate[r]! &&& g') <;> rfl

/-- The gate mask is XOR-linear in `u`. -/
theorem Tables.gateMask_xor_left (t : Tables) (u u' d : ℕ) :
    t.gateMask (u ^^^ u') d = t.gateMask u d ^^^ t.gateMask u' d := by
  apply Nat.eq_of_testBit_eq
  intro g
  rw [Nat.testBit_xor, t.testBit_gateMask, t.testBit_gateMask, t.testBit_gateMask,
    Nat.and_xor_distrib_left, parity_xor]
  cases decide (g < t.f.size) <;> cases parity (t.f[g]! &&& u) <;>
    cases parity (t.f[g]! &&& u') <;> cases parity (t.g[g]! &&& d) <;> rfl

/-- The gate mask is XOR-linear in `Δ'`. -/
theorem Tables.gateMask_xor_right (t : Tables) (u d d' : ℕ) :
    t.gateMask u (d ^^^ d') = t.gateMask u d ^^^ t.gateMask u d' := by
  apply Nat.eq_of_testBit_eq
  intro g
  rw [Nat.testBit_xor, t.testBit_gateMask, t.testBit_gateMask, t.testBit_gateMask,
    Nat.and_xor_distrib_left, parity_xor]
  cases decide (g < t.f.size) <;> cases parity (t.f[g]! &&& u) <;>
    cases parity (t.g[g]! &&& d) <;> cases parity (t.g[g]! &&& d') <;> rfl

/-- The number whose bits below `N` are `g`. -/
def setBitsOf (g : ℕ → Bool) (N : ℕ) : ℕ :=
  (List.range N).foldl (fun acc i => if g i then acc ||| 1 <<< i else acc) 0

/-- The set bits of `d < 2^N` are below `N`. -/
theorem lt_of_mem_bits {d N b : ℕ} (hd : d < 2 ^ N) (hb : b ∈ bits d) : b < N := by
  rw [mem_bits] at hb
  by_contra h
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (by omega)))]
    at hb
  exact absurd hb (by decide)

/-- An exclusive or of `g b` over the set bits of `d < 2^N` is a parity. -/
theorem foldl_bits_eq_parity (g : ℕ → Bool) {d N : ℕ} (hd : d < 2 ^ N) :
    (bits d).foldl (fun acc b => acc ^^ g b) false = parity (setBitsOf g N &&& d) := by
  rw [parity_and_eq_foldl]
  apply List.foldl_ext
  intro acc b hb
  rw [setBitsOf, testBit_foldl_setBits, decide_eq_true (lt_of_mem_bits hd hb), Bool.true_and]

/-- An exclusive or of `g b` over the set bits is XOR-linear in the number. -/
theorem foldl_bits_xor (g : ℕ → Bool) (d d' : ℕ) :
    (bits (d ^^^ d')).foldl (fun acc b => acc ^^ g b) false =
      ((bits d).foldl (fun acc b => acc ^^ g b) false ^^
        (bits d').foldl (fun acc b => acc ^^ g b) false) := by
  have h1 : d < 2 ^ (d + d') :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : d' < 2 ^ (d + d') :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  rw [foldl_bits_eq_parity g h1, foldl_bits_eq_parity g h2,
    foldl_bits_eq_parity g (Nat.xor_lt_two_pow h1 h2), Nat.and_xor_distrib_left, parity_xor]

/-- `combine` is XOR-linear in the mask. -/
theorem combine_xor (d d' : ℕ) (rows : Array ℕ) :
    combine (d ^^^ d') rows = combine d rows ^^^ combine d' rows := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [combine, Nat.testBit_xor, foldl_xor_testBit, Nat.zero_testBit, Bool.false_xor]
  exact foldl_bits_xor _ d d'

/-- For nonzero tree moduli, `Tables.mul` is XOR-linear in `u`. -/
theorem Tables.mul_xor_left (t : Tables) (hms : ∀ m ∈ t.moduli, m ≠ 0) (u u' d : ℕ) :
    t.mul (u ^^^ u') d = t.mul u d ^^^ t.mul u' d := by
  simp only [Tables.mul_eq, (treeVec_eq_treeProd hms _ _).1, treeProd_xor_left,
    t.gateMask_xor_left, t.recombine_xor]

/-- For nonzero tree moduli, `Tables.mul` is XOR-linear in `Δ'`. -/
theorem Tables.mul_xor_right (t : Tables) (hms : ∀ m ∈ t.moduli, m ≠ 0) (u d d' : ℕ) :
    t.mul u (d ^^^ d') = t.mul u d ^^^ t.mul u d' := by
  simp only [Tables.mul_eq, (treeVec_eq_treeProd hms _ _).1, combine_xor, treeProd_xor_right,
    t.gateMask_xor_right, t.recombine_xor]


/-- A number setting bits below `n` is below `2^n`. -/
theorem setBits_lt (P : ℕ → Bool) (n : ℕ) :
    (List.range n).foldl (fun acc i => if P i then acc ||| 1 <<< i else acc) 0 < 2 ^ n :=
  lt_two_pow_of_testBit fun i hi => by
    rw [testBit_foldl_setBits, Bool.and_eq_true, decide_eq_true_iff] at hi; exact hi.1

/-- `stepMod` keeps values below `2^λ`, for `p` of degree `λ`. -/
theorem stepMod_lt {p lam c : ℕ} (hp : p.testBit lam = true) (hp' : p < 2 ^ (lam + 1))
    (hc : c < 2 ^ lam) : stepMod p lam c < 2 ^ lam := by
  have hc1 : c <<< 1 < 2 ^ (lam + 1) := by
    rw [Nat.shiftLeft_eq, pow_succ]; omega
  unfold stepMod
  split_ifs with h
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · rw [Nat.testBit_xor, h, hp]; rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.xor_lt_two_pow hc1 hp')
        (Nat.pow_le_pow_right (by omega) hi))]
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · simpa using h
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc1 (Nat.pow_le_pow_right (by omega) hi))

/-- Iterates of `stepMod` stay below `2^λ`. -/
theorem iterate_stepMod_lt {p lam c : ℕ} (hp : p.testBit lam = true) (hp' : p < 2 ^ (lam + 1))
    (hc : c < 2 ^ lam) (i : ℕ) : (stepMod p lam)^[i] c < 2 ^ lam := by
  induction i with
  | zero => exact hc
  | succ i ih => rw [Function.iterate_succ_apply']; exact stepMod_lt hp hp' ih

/-- The columns of `W_CRT` are below `2^λ`. -/
theorem Tables.crtCols_lt (t : Tables) {j : ℕ} (hj : j < t.nDelta) : t.crtCols[j]! < 2 ^ t.lam := by
  unfold Tables.crtCols
  rw [getElem!_pos _ j (by simpa using hj)]
  simp only [Array.getElem_map, Array.getElem_range]
  exact setBits_lt _ _

/-- The basis check's residue products for `x^i` are `treeVec` of `2^i` and the column. -/
theorem basisOut_vec (t : Tables) {i : ℕ} (hi : i < t.lam) (j : ℕ) :
    (List.foldl (fun x_2 k =>
      (x_2.1 ||| pmulmod
          ((Array.map (fun i => Array.map (fun x => pmod (1 <<< i) x) t.moduli)
            (Array.range t.lam))[i]!)[k]!
          (Array.map (fun x_3 => pmod t.crtCols[j]! x_3) t.moduli)[k]! t.moduli[k]! <<< x_2.2,
        x_2.2 + pdeg t.moduli[k]!)) (0, 0) (List.range t.moduli.size)).1 =
      treeVec t.moduli (2 ^ i) t.crtCols[j]! := by
  rw [List.foldl_ext _ (fun (x_2 : ℕ × ℕ) k => (fun (x_2 : ℕ × ℕ) m =>
      (x_2.1 ||| pmulmod (pmod (2 ^ i) m) (pmod t.crtCols[j]! m) m <<< x_2.2, x_2.2 + pdeg m))
      x_2 t.moduli[k]!) (0, 0) (fun s k hk => by
    rw [List.mem_range] at hk
    rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ k (by simpa using hk),
      getElem!_pos _ k (by simpa using hk)]
    simp [Nat.one_shiftLeft, getElem!_pos t.moduli k hk])]
  refine (congrArg Prod.fst (foldl_range_array_getElem! (fun (x_2 : ℕ × ℕ) m =>
      (x_2.1 ||| pmulmod (pmod (2 ^ i) m) (pmod t.crtCols[j]! m) m <<< x_2.2, x_2.2 + pdeg m))
      t.moduli (0, 0))).trans ?_
  unfold treeVec
  congr 2

/-- Bit `r` of the basis check's left-hand side: the parity of row `r` of `W_GATE` on the gate mask plus that of `W_TREE` on the residue products. -/
theorem testBit_basisOut (t : Tables) (hms : ∀ m ∈ t.moduli, m ≠ 0)
    (hsum : t.moduli.foldl (fun o m => o + pdeg m) 0 = t.nDelta) {i j : ℕ} (hi : i < t.lam)
    (hj : j < t.nDelta) (r : ℕ) :
    (basisOut t i j).testBit r = (parity (t.wGate[r]! &&& t.gateMask (2 ^ i) (2 ^ j)) ^^
      parity (t.wTree[r]! &&& treeVec t.moduli (2 ^ i) t.crtCols[j]!)) := by
  have hgm : (columnsOf t.f t.lam)[i]! &&& (columnsOf t.g t.nDelta)[j]! =
      t.gateMask (2 ^ i) (2 ^ j) := by
    apply Nat.eq_of_testBit_eq
    intro g
    rw [Nat.testBit_and, (columnsOf_spec _ _).2, (columnsOf_spec _ _).2, t.testBit_gateMask,
      parity_and_two_pow, parity_and_two_pow, decide_eq_true hi, decide_eq_true hj]
    have := and_testBit_getElem! t.g g j
    cases decide (g < t.f.size) <;> cases t.f[g]!.testBit i <;> simp [this]
  unfold basisOut
  rw [basisOut_vec t hi, hgm, foldl_xor_testBit, foldl_xor_testBit, Nat.zero_testBit,
    Bool.false_xor, parity_and_eq_foldl, parity_and_eq_foldl]
  have hv := (treeVec_eq_treeProd hms (2 ^ i) t.crtCols[j]!).2
  rw [hsum] at hv
  congr 1
  · apply List.foldl_ext
    intro acc g hg
    rw [mem_bits, t.testBit_gateMask, Bool.and_eq_true, decide_eq_true_iff] at hg
    rw [(columnsOf_spec _ _).2, decide_eq_true hg.1, Bool.true_and, and_testBit_getElem!]
  · apply List.foldl_ext
    intro acc b hb
    rw [(columnsOf_spec _ _).2, Bool.and_assoc, and_testBit_getElem!,
      decide_eq_true (lt_of_mem_bits hv hb), Bool.true_and]


/-- On tables that pass the basis check, `Tables.mul` of a basis pair is the check's right-hand side. -/
theorem Tables.mul_two_pow (t : Tables) {p : ℕ} (h : t.basisIdentityHolds p = true)
    (hms : ∀ m ∈ t.moduli, m ≠ 0) (hsum : t.moduli.foldl (fun o m => o + pdeg m) 0 = t.nDelta)
    (hp : p.testBit t.lam = true) (hp' : p < 2 ^ (t.lam + 1)) {i j : ℕ} (hi : i < t.lam)
    (hj : j < t.nDelta) : t.mul (2 ^ i) (2 ^ j) = (stepMod p t.lam)^[i] t.crtCols[j]! := by
  rw [← basisOut_eq_iterate h hj hi]
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Tables.mul_eq, t.testBit_recombine, testBit_basisOut t hms hsum hi hj, combine_two_pow]
  by_cases hr : r < t.lam
  · rw [decide_eq_true hr, Bool.true_and]
    cases parity (t.wTree[r]! &&& treeVec t.moduli (2 ^ i) t.crtCols[j]!) <;>
      cases parity (t.wGate[r]! &&& t.gateMask (2 ^ i) (2 ^ j)) <;> rfl
  · have hlt := iterate_stepMod_lt hp hp' (t.crtCols_lt hj) i
    rw [← basisOut_eq_iterate h hj hi] at hlt
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega)
      (not_lt.1 hr)))
    rw [testBit_basisOut t hms hsum hi hj] at this
    rw [decide_eq_false hr, Bool.false_and, this]

/-- In the field, `stepMod` multiplies by `x`. -/
theorem elem_stepMod (F : BinaryField) (c : ℕ) :
    F.elem (stepMod F.modulusNat F.bits c) = F.elem 2 * F.elem c := by
  have h1 : F.elem (c <<< 1) = F.elem 2 * F.elem c := by
    simp only [BinaryField.elem, toPoly_shiftLeft, BinaryField.toPoly_two, pow_one, map_mul]
  have h2 : F.elem F.modulusNat = 0 := by
    simp only [BinaryField.elem, BinaryField.toPoly_modulusNat, AdjoinRoot.mk_self]
  unfold stepMod
  split_ifs
  · rw [F.elem_xor, h1, h2, add_zero]
  · exact h1

/-- `2^i` is `x^i` in the field. -/
theorem elem_two_pow (F : BinaryField) (i : ℕ) : F.elem (2 ^ i) = AdjoinRoot.mk F.modulus (X ^ i) := by
  rw [← Nat.one_shiftLeft, BinaryField.elem, toPoly_shiftLeft, toPoly_one, mul_one]

/-- In the field, `i` steps multiply by `x^i`. -/
theorem elem_iterate_stepMod (F : BinaryField) (c i : ℕ) :
    F.elem ((stepMod F.modulusNat F.bits)^[i] c) = F.elem (2 ^ i) * F.elem c := by
  induction i with
  | zero => simp [BinaryField.elem_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', elem_stepMod, ih, ← mul_assoc]
    congr 1
    rw [elem_two_pow, elem_two_pow, show F.elem 2 = AdjoinRoot.mk F.modulus X by
      rw [BinaryField.elem, BinaryField.toPoly_two], ← map_mul, pow_succ']

/-- `Tables.mul u 0 = 0`. -/
theorem Tables.mul_zero_right (t : Tables) (hms : ∀ m ∈ t.moduli, m ≠ 0) (u : ℕ) :
    t.mul u 0 = 0 :=
  xor_self_eq_zero_of (by rw [← t.mul_xor_right hms, Nat.xor_self])

/-- `Tables.mul 0 d = 0`. -/
theorem Tables.mul_zero_left (t : Tables) (hms : ∀ m ∈ t.moduli, m ≠ 0) (d : ℕ) :
    t.mul 0 d = 0 :=
  xor_self_eq_zero_of (by rw [← t.mul_xor_left hms, Nat.xor_self])

/-- Combining no rows gives `0`. -/
theorem combine_zero (rows : Array ℕ) : combine 0 rows = 0 :=
  xor_self_eq_zero_of (by rw [← combine_xor, Nat.xor_self])

/-- The CRT tables compute the product in `F_{2^λ}`: for `u` below `2^λ` and `Δ'` below
`2^(λ - w_grind)`, `Tables.mul u Δ'` is `u · Δ` with `Δ = W_CRT Δ'`, given the checks
`lake exe crt_tables` runs on every table set. -/
theorem Tables.elem_mul (t : Tables) (F : BinaryField) (hbits : F.bits = t.lam)
    (h : t.basisIdentityHolds F.modulusNat = true) (hms : ∀ m ∈ t.moduli, m ≠ 0)
    (hsum : t.moduli.foldl (fun o m => o + pdeg m) 0 = t.nDelta)
    (hp : F.modulusNat.testBit t.lam = true) (hp' : F.modulusNat < 2 ^ (t.lam + 1))
    {u d : ℕ} (hu : u < 2 ^ t.lam) (hd : d < 2 ^ t.nDelta) :
    F.elem (t.mul u d) = F.elem u * F.elem (combine d t.crtCols) := by
  have hbasis : ∀ i < t.lam, ∀ d < 2 ^ t.nDelta,
      F.elem (t.mul (2 ^ i) d) = F.elem (2 ^ i) * F.elem (combine d t.crtCols) := by
    intro i hi d hd
    rw [← foldl_xor_two_pow_bits d]
    refine foldl_two_pow_induction (fun d =>
      F.elem (t.mul (2 ^ i) d) = F.elem (2 ^ i) * F.elem (combine d t.crtCols)) _ 0
      (by simp [t.mul_zero_right hms, combine_zero, BinaryField.elem_zero]) ?_
    intro x b hb hx
    rw [t.mul_xor_right hms, combine_xor, F.elem_xor, F.elem_xor, hx, mul_add,
      t.mul_two_pow h hms hsum hp hp' hi (lt_of_mem_bits hd hb), combine_two_pow,
      ← hbits, elem_iterate_stepMod]
  rw [← foldl_xor_two_pow_bits u]
  refine foldl_two_pow_induction (fun u =>
    F.elem (t.mul u d) = F.elem u * F.elem (combine d t.crtCols)) _ 0
    (by simp [t.mul_zero_left hms, BinaryField.elem_zero]) ?_
  intro x b hb hx
  rw [t.mul_xor_left hms, F.elem_xor, F.elem_xor, hx, add_mul,
    hbasis b (lt_of_mem_bits hu hb) d hd]


/-- Combining the columns of `W_CRT` selected by `Δ'` is `W_CRT · Δ'` (`matMulTbl`). -/
theorem Tables.combine_crtCols (t : Tables) {d : ℕ} (hd : d < 2 ^ t.nDelta) :
    combine d t.crtCols = matMulTbl t.wCrt d t.lam := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [combine, foldl_xor_testBit, Nat.zero_testBit, Bool.false_xor, testBit_matMulTbl,
    parity_and_eq_foldl]
  have hcol : ∀ b ∈ bits d, t.crtCols[b]!.testBit r = (decide (r < t.lam) && t.wCrt[r]!.testBit b) :=
    fun b hb => by
      unfold Tables.crtCols
      rw [getElem!_pos _ b (by simpa using lt_of_mem_bits hd hb)]
      simp only [Array.getElem_map, Array.getElem_range]
      exact testBit_foldl_setBits _ _ _
  rw [List.foldl_ext _ _ false (fun acc b hb => by rw [hcol b hb])]
  by_cases hr : r < t.lam
  · simp [hr]
  · simp only [hr, decide_false, Bool.false_and]
    exact List.foldl_fixed' (fun _ => Bool.xor_false _) _

/-- An irreducible polynomial is nonzero. -/
theorem isIrreducible_ne_zero {m : ℕ} (h : isIrreducible m = true) : m ≠ 0 := by
  rintro rfl; simp [isIrreducible] at h

/-- The tree moduli are irreducible. -/
theorem isIrreducible_of_mem_treeModuli {spec : List (ℕ × ℕ)} {m : ℕ}
    (h : m ∈ treeModuli spec) : isIrreducible m = true := by
  unfold treeModuli at h
  suffices hs : ∀ acc : Array ℕ, (∀ m ∈ acc, isIrreducible m = true) →
      ∀ m ∈ spec.foldl (fun acc (d, c) => acc ++ (irreduciblesOfDegree d).extract 0 c) acc,
        isIrreducible m = true from hs #[] (by simp) m h
  clear h m
  induction spec with
  | nil => exact fun acc hacc => hacc
  | cons dc spec ih =>
    intro acc hacc
    rw [List.foldl_cons]
    apply ih
    intro m hm
    rcases dc with ⟨d, c⟩
    rcases Array.mem_append.1 hm with hm | hm
    · exact hacc m hm
    · have : m ∈ irreduciblesOfDegree d := by
        rw [← Array.mem_toList_iff, Array.toList_extract] at hm
        rw [← Array.mem_toList_iff]
        exact List.mem_of_mem_drop (List.mem_of_mem_take hm)
      unfold irreduciblesOfDegree at this
      exact (Array.mem_filter.1 this).2


end FAEST.Crt

namespace FAEST

open Crt

/-- A parameter set's derived tree moduli are nonzero. -/
theorem tables_moduli_ne_zero {p : ParamSet} {t : Crt.Tables} (h : p.tables = some t) :
    ∀ m ∈ t.moduli, m ≠ 0 := by
  unfold ParamSet.tables at h
  obtain ⟨s, -, ht⟩ := Option.bind_eq_some_iff.1 h
  unfold Crt.deriveTables Crt.deriveTablesWith at ht
  simp only at ht
  split at ht
  · exact absurd ht (by simp)
  · obtain rfl := Option.some.inj ht
    exact fun m hm => isIrreducible_ne_zero (isIrreducible_of_mem_treeModuli hm)

/-- The field of each parameter set has modulus `fieldModulus λ`, of degree `λ`. -/
theorem field_modulusNat : ∀ p ∈ allParamSets,
    p.field.modulusNat = fieldModulus p.lambda ∧ p.field.bits = p.lambda ∧
      (fieldModulus p.lambda).testBit p.lambda = true ∧
      fieldModulus p.lambda < 2 * 2 ^ p.lambda := by
  decide

/-- The CRT tables of a parameter set compute the product of `F_{2^λ}`: for `u` below `2^λ`
and `Δ'` below `2^(λ - w_grind)`, `Tables.mul u Δ'` is `u · Δ` with `Δ = W_CRT · Δ'`, given
the two table checks `lake exe crt_tables` runs on every table set. -/
theorem elem_tables_mul {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (fieldModulus t.lam) = true) {u d : ℕ}
    (hu : u < 2 ^ p.lambda) (hd : d < 2 ^ (p.lambda - p.wGrind)) :
    p.field.elem (t.mul u d) = p.field.elem u * p.field.elem (matMulTbl t.wCrt d p.lambda) := by
  obtain ⟨hlam, hnd⟩ := tables_dims htab
  obtain ⟨hmod, hbits, hp1, hp2⟩ := field_modulusNat p hp
  have hsum : t.moduli.foldl (fun o m => o + pdeg m) 0 = t.nDelta := by
    have := hcrt
    simp only [Tables.crtLiftHolds, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.2
  rw [← hnd] at hd
  rw [← hlam] at hu ⊢
  rw [← t.combine_crtCols hd]
  refine t.elem_mul p.field (by rw [hbits, hlam]) (by rw [hmod, ← hlam]; exact hbasis)
    (tables_moduli_ne_zero htab) hsum (by rw [hmod, hlam]; exact hp1) ?_ hu hd
  rw [hmod, hlam, pow_succ, mul_comm]; exact hp2

end FAEST

namespace FAEST

/-- The shape of a parameter set's tables: one gate per multiplication bit of `c_mult`
(`nMult`), and one tree modulus per small tree, of the tree's depth. Checked on every parameter
set by `lake exe crt_tables`. -/
def ParamSet.tableShapeHolds (p : ParamSet) (t : Crt.Tables) : Bool :=
  t.f.size == p.nMult && t.moduli.size == p.tau &&
    (List.range p.tau).all fun i => Crt.pdeg t.moduli[i]! == p.depth i

end FAEST
