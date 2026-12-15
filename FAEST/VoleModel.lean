/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Vole
public import Assay.Vole.Halving
public import FAEST.WordBits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The small VOLEs are Assay's VOLE

The reference computes each small tree's VOLE by halving (`convert_to_vole`): it adds the
strings of neighbouring leaves level by level, and row `v_j` is the sum of the right halves at
level `j`. This file proves that the halving computes Assay's VOLE (`Assay.Vole.voleU`,
`Assay.Vole.voleV`) of the leaf strings, leaf `x` labelled by the bits of `x`, and that the
verifier's halving, on the leaves relabelled by `x ↦ x ⊕ δ` with the hidden leaf `δ` unknown,
computes Assay's verifier row `Assay.Vole.voleQ`.

Over all trees: when the verifier holds the prover's seeds off the hidden leaves, the
verifier's row `d` of tree `i` (`FAEST.ParamSet.verifierRows`) is the prover's row
(`FAEST.ParamSet.smallVoles`) plus `u_i + c_i` where bit `d` of tree `i`'s hidden leaf is set,
and that bit is the bit of `chall_3` at the row's position (`c_0 = 0`). With consistent
corrections, `u_i + c_i = u_0` on the first `ℓ` bits, which is the VOLE `Q = V + u ⊗ Δ'` on
the columns, and after the CRT lift `Q = V + u · W_CRT Δ'`.

Bit strings are natural numbers with XOR; they are read as vectors over `ZMod 2` by
`Assay.Vole.natBits`.

## Main results

* `FAEST.convertToVole_prover` — the prover's small VOLE is `voleU` and `voleV` of its leaf
  strings.
* `FAEST.convertToVole_verifier` — the verifier's small VOLE is `voleQ` of the same strings.
* `FAEST.convertToVole_correlation` — one tree: `q_d = v_d + [bit d of δ] · u`.
* `FAEST.verifierRows_correlation`, `FAEST.verifierRows_decodeChallenge` — all trees, with
  the corrections, the bit taken from `chall_3`.
* `FAEST.columnsOf_verifierRows`, `FAEST.liftColumns_verifierRows` — with consistent
  corrections, column `x < ℓ` of `Q` is column `x` of `V` plus `Δ'` where bit `x` of `u` is
  set, and after the CRT lift plus `W_CRT · Δ'` (on the `λ - w_grind` bits the reference
  lifts).
-/

@[expose] public section

namespace FAEST

open Finset Assay.Vole

/-- One level of the halving: the row is the XOR of the odd entries, the next level the XOR
of each pair. -/
def halveStep (s : Array ℕ × Array ℕ) : Array ℕ × Array ℕ :=
  let t := List.foldl (fun b a => (b.1 ^^^ s.1[2 * a + 1]!, b.2.push (s.1[2 * a]! ^^^ s.1[2 * a + 1]!)))
    (0, Array.mkEmpty (s.1.size / 2)) (List.range (s.1.size / 2))
  (t.2, s.2.push t.1)

/-- `convert_to_vole` as a fold of `halveStep` over the levels, from the expanded leaf strings
(leaf `0` zero for the verifier). -/
theorem convertToVole_eq (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (i : ℕ)
    (bot : Bool) :
    p.convertToVole iv seeds i bot =
      let s := (List.range (p.depth i)).foldl (fun s _ => halveStep s)
        ((Array.range seeds.size).map fun j => if bot && j = 0 then 0
          else bitsOf (p.prg seeds[j]! iv (i ^^^ 2 ^ 31) ((p.ellHat + 7) / 8)), #[])
      (s.1[0]!, s.2) := by
  unfold ParamSet.convertToVole
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, map_pure,
    List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl


/-- One level of the halving: the XOR of the odd entries, and the XOR of each pair appended. -/
theorem halveInner (r : Array ℕ) (h c : ℕ) (acc : Array ℕ) :
    List.foldl (fun b a => (b.1 ^^^ r[2 * a + 1]!, b.2.push (r[2 * a]! ^^^ r[2 * a + 1]!)))
      (c, acc) (List.range h) =
      ((List.range h).foldl (fun x a => x ^^^ r[2 * a + 1]!) c,
        acc ++ ((List.range h).map fun a => r[2 * a]! ^^^ r[2 * a + 1]!).toArray) := by
  induction h with
  | zero => simp
  | succ h ih =>
    simp only [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      List.map_append, List.map_cons, List.map_nil, Prod.mk.injEq, true_and]
    rw [Array.push_eq_append, Array.append_assoc]
    congr 1
    apply Array.toList_inj.1
    simp

/-- A sum along `List.range` is the sum over `Finset.range`. -/
theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [Finset.sum_eq_multiset_sum]; rfl

/-- The invariant of the halving after `k` of `K` levels. -/
theorem halveStep_iterate (r0 : Array ℕ) (K : ℕ) (hr : r0.size = 2 ^ K) (k : ℕ) (hk : k ≤ K) :
    let s := (List.range k).foldl (fun s _ => halveStep s) (r0, #[])
    s.1.size = 2 ^ (K - k) ∧
      (∀ idx < 2 ^ (K - k), natBits s.1[idx]! = blockSum (fun x => natBits r0[x]!) k idx) ∧
      s.2.size = k ∧
      ∀ j < k, natBits s.2[j]! =
        ∑ x ∈ range (2 ^ K), if x.testBit j then natBits r0[x]! else 0 := by
  -- Induction on the level: `blockSum_succ` for the entries, `sum_blockSum_odd` for the row.
  induction k with
  | zero =>
    refine ⟨by simpa using hr, fun idx _ => by simp [blockSum_zero], by simp, fun j hj => ?_⟩
    omega
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set s := (List.range k).foldl (fun s _ => halveStep s) (r0, #[])
    have hhalf : s.1.size / 2 = 2 ^ (K - (k + 1)) := by
      rw [h1, show K - k = K - (k + 1) + 1 by omega, pow_succ]; simp
    unfold halveStep
    rw [halveInner]
    simp only [hhalf]
    refine ⟨by simp, fun idx hidx => ?_, by simp [h3], fun j hj => ?_⟩
    · have hlt : 2 * idx + 1 < 2 ^ (K - k) := by
        rw [show K - k = K - (k + 1) + 1 by omega, pow_succ]; omega
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
      simp [hidx, natBits_xor, h2 _ hlt, blockSum_succ]
      exact h2 _ (by omega)
    · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hjk
      · rw [ite_eq_right_of_eq_false _ _ (by simp [h3]; omega), ← Array.getD_eq_getD_getElem?,
          ← Array.getElem!_eq_getD]
        exact h4 j hj
      · rw [hjk, ite_eq_left_of_eq_true _ _ (by simp [h3])]
        simp only [Option.getD_some, natBits_foldl_xor, natBits_zero, zero_add]
        have hm : 2 ^ K = 2 ^ (k + 1) * 2 ^ (K - (k + 1)) := by rw [← pow_add]; congr 1; omega
        rw [hm, ← sum_blockSum_odd, list_sum_map_range]
        refine sum_congr rfl fun a ha => h2 _ ?_
        have := mem_range.1 ha
        rw [show K - k = K - (k + 1) + 1 by omega, pow_succ]; omega


/-- The halving loop computes the prover's VOLE of its leaf strings. -/
theorem halving_eq_vole (r0 : Array ℕ) (K : ℕ) (hr : r0.size = 2 ^ K) :
    let s := (List.range K).foldl (fun s _ => halveStep s) (r0, #[])
    natBits s.1[0]! = voleU (fun x : Fin (2 ^ K) => natBits r0[(x : ℕ)]!) ∧
      s.2.size = K ∧ ∀ j : Fin K, natBits s.2[(j : ℕ)]! =
        voleV (leafLabel K) (fun x : Fin (2 ^ K) => natBits r0[(x : ℕ)]!) j := by
  -- The invariant at the last level, the sums over `range` read as sums over `Fin`.
  obtain ⟨_, h2, h3, h4⟩ := halveStep_iterate r0 K hr K le_rfl
  refine ⟨?_, h3, fun j => ?_⟩
  · rw [h2 0 (by simp), blockSum, voleU,
      Fin.sum_univ_eq_sum_range (fun x => natBits r0[x]!)]
    simp
  · rw [h4 j j.2, voleV]
    simp only [bitCoeff_smul_eq_ite, leafLabel]
    exact (Fin.sum_univ_eq_sum_range (fun x => if x.testBit j then natBits r0[x]! else 0) _).symm


/-- The expanded string of leaf `x` of tree `i`, as a bit vector. -/
def leafString (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (i x : ℕ) : ℕ → ZMod 2 :=
  natBits (bitsOf (p.prg seeds[x]! iv (i ^^^ 2 ^ 31) ((p.ellHat + 7) / 8)))

/-- The prover's small VOLE of tree `i` is Assay's VOLE of its leaf strings. -/
theorem convertToVole_prover (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (i : ℕ)
    (hs : seeds.size = 2 ^ p.depth i) :
    natBits (p.convertToVole iv seeds i).1 =
        voleU (fun x : Fin (2 ^ p.depth i) => leafString p iv seeds i x) ∧
      (p.convertToVole iv seeds i).2.size = p.depth i ∧
      ∀ j : Fin (p.depth i), natBits (p.convertToVole iv seeds i).2[(j : ℕ)]! =
        voleV (leafLabel _) (fun x : Fin (2 ^ p.depth i) => leafString p iv seeds i x) j := by
  -- The halving on the expanded leaf strings.
  rw [convertToVole_eq]
  obtain ⟨h1, h2, h3⟩ := halving_eq_vole ((Array.range seeds.size).map fun j =>
    if (false && j = 0) then 0
    else bitsOf (p.prg seeds[j]! iv (i ^^^ 2 ^ 31) ((p.ellHat + 7) / 8))) (p.depth i) (by simp [hs])
  have hr : (fun x : Fin (2 ^ p.depth i) => natBits ((Array.range seeds.size).map fun j =>
      if (false && j = 0) then 0
      else bitsOf (p.prg seeds[j]! iv (i ^^^ 2 ^ 31) ((p.ellHat + 7) / 8)))[(x : ℕ)]!) =
      fun x : Fin (2 ^ p.depth i) => leafString p iv seeds i x := by
    funext x
    have hx : (x : ℕ) < seeds.size := by rw [hs]; exact x.2
    simp [leafString, hx]
  rw [hr] at h1 h3
  exact ⟨h1, h2, h3⟩

/-- The verifier's small VOLE of tree `i`, from the leaves relabelled around the hidden leaf
`δ`, is Assay's verifier row `q j` of the leaf strings. -/
theorem convertToVole_verifier (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray)
    (i off : ℕ) (δ : Fin (2 ^ p.depth i)) :
    let sd := (Array.range (2 ^ p.depth i)).map fun x => seeds[off + (x ^^^ (δ : ℕ))]!
    (p.convertToVole iv sd i true).2.size = p.depth i ∧
      ∀ j : Fin (p.depth i), natBits (p.convertToVole iv sd i true).2[(j : ℕ)]! =
        voleQ (leafLabel _)
          (fun x : Fin (2 ^ p.depth i) => leafString p iv seeds i (off + x)) δ j := by
  -- The halving on the relabelled strings, then `voleV_xorPerm`.
  intro sd
  rw [convertToVole_eq]
  obtain ⟨-, h2, h3⟩ := halving_eq_vole ((Array.range sd.size).map fun j =>
    if (true && j = 0) then 0
    else bitsOf (p.prg sd[j]! iv (i ^^^ 2 ^ 31) ((p.ellHat + 7) / 8))) (p.depth i) (by simp [sd])
  refine ⟨h2, fun j => ?_⟩
  rw [h3 j, ← voleV_xorPerm]
  congr 1
  funext x
  have hx : (x : ℕ) < 2 ^ p.depth i := x.2
  by_cases h0 : (x : ℕ) = 0
  · simp [sd, h0, natBits_zero]
  · simp [sd, h0, hx, leafString, xorPerm]


/-- One tree: the verifier's row `d` is the prover's row `d` plus `u_i` where bit `d` of the
hidden leaf is set, when the verifier holds the prover's seeds off the hidden leaf. -/
theorem convertToVole_correlation (p : ParamSet) (iv : ByteArray) (pseeds vseeds : Array ByteArray)
    (i off : ℕ) (δ : Fin (2 ^ p.depth i)) (hs : off + 2 ^ p.depth i ≤ pseeds.size)
    (hseeds : ∀ x : Fin (2 ^ p.depth i), x ≠ δ → vseeds[off + (x : ℕ)]! = pseeds[off + (x : ℕ)]!)
    (d : ℕ) (hd : d < p.depth i) :
    natBits (p.convertToVole iv ((Array.range (2 ^ p.depth i)).map fun x =>
        vseeds[off + (x ^^^ (δ : ℕ))]!) i true).2[d]! =
      natBits (p.convertToVole iv (pseeds.extract off (off + 2 ^ p.depth i)) i).2[d]! +
        bitZ ((δ : ℕ).testBit d) • natBits (p.convertToVole iv (pseeds.extract off (off + 2 ^ p.depth i)) i).1 := by
  -- Both sides as Assay's VOLE; `voleQ_congr` swaps in the prover's strings, `voleQ_eq`.
  have hsz : (pseeds.extract off (off + 2 ^ p.depth i)).size = 2 ^ p.depth i := by
    rw [Array.size_extract, Nat.min_eq_left hs, Nat.add_sub_cancel_left]
  obtain ⟨hu, -, hv⟩ := convertToVole_prover p iv _ i hsz
  obtain ⟨-, hq⟩ := convertToVole_verifier p iv vseeds i off δ
  have hext : (fun x : Fin (2 ^ p.depth i) => leafString p iv (pseeds.extract off (off + 2 ^ p.depth i)) i x)
      = fun x : Fin (2 ^ p.depth i) => leafString p iv pseeds i (off + x) := by
    funext x
    have hx : off + (x : ℕ) < pseeds.size := by have := x.2; omega
    simp [leafString, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hx, Array.getElem?_extract]
    have hx' : (x : ℕ) < min (off + 2 ^ p.depth i) pseeds.size - off := by
      rw [Nat.min_eq_left hs, Nat.add_sub_cancel_left]; exact x.2
    simp [hx']
  rw [hq ⟨d, hd⟩, hu, hv ⟨d, hd⟩, hext]
  rw [voleQ_congr (leafLabel _) (r' := fun x : Fin (2 ^ p.depth i) => leafString p iv pseeds i (off + x)) δ
    (fun x hx => by simp only [leafString, hseeds x hx]), voleQ_eq, sub_eq_add_neg,
    bitCoeff_smul_eq]
  congr 1
  exact neg_eq_of_add_eq_zero_left (add_self_eq_zero _)


/-- The arrays `A i`, `i < n`, one after the other. -/
theorem foldl_append_size {α : Type*} (A : ℕ → Array α) (n : ℕ) (acc : Array α) :
    ((List.range n).foldl (fun acc i => acc ++ A i) acc).size =
      acc.size + ∑ i ∈ range n, (A i).size := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ, add_assoc]

/-- Entry `d` of the `i`-th array, in the arrays one after the other. -/
theorem foldl_append_getElem! {α : Type*} [Inhabited α] (A : ℕ → Array α) (n : ℕ) (acc : Array α)
    (i : ℕ) (hi : i < n) (d : ℕ) (hd : d < (A i).size) :
    ((List.range n).foldl (fun acc i => acc ++ A i) acc)[acc.size + ∑ t ∈ range i, (A t).size + d]! =
      (A i)[d]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hlt : acc.size + ∑ t ∈ range i, (A t).size + d <
          ((List.range n).foldl (fun acc i => acc ++ A i) acc).size := by
        rw [foldl_append_size]
        have := Finset.sum_range_succ (fun t => (A t).size) i
        have := Finset.sum_le_sum_of_subset (f := fun t => (A t).size)
          (Finset.range_subset_range.2 (show i + 1 ≤ n by omega))
        omega
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hlt,
        ← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD, ih hi]
    · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append_right
        (by rw [foldl_append_size]; omega), foldl_append_size, Nat.add_sub_cancel_left,
        ← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD]


/-- `smallVoles` as a fold over the trees. -/
theorem smallVoles_eq (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) :
    p.smallVoles iv seeds =
      (List.range p.tau).foldl (fun acc i =>
        (acc.1.push (p.convertToVole iv (seeds.extract (p.leafOffset i)
            (p.leafOffset i + p.width i)) i).1,
          acc.2 ++ (p.convertToVole iv (seeds.extract (p.leafOffset i)
            (p.leafOffset i + p.width i)) i).2)) (#[], #[]) := by
  unfold ParamSet.smallVoles
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, map_pure,
    List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- Tree `i`'s rows as the verifier computes them. -/
def treeRows (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (hidden : Array ℕ)
    (c : ByteArray) (i : ℕ) : Array ℕ :=
  let qi := (p.convertToVole iv ((Array.range (p.width i)).map fun x =>
    seeds[p.leafOffset i + (x ^^^ hidden[i]!)]!) i true).2
  let ci := if i = 0 then 0 else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8)))
  (Array.range qi.size).map fun d => if i ≠ 0 && bit hidden[i]! d then qi[d]! ^^^ ci else qi[d]!

/-- `verifierRows` as the trees' rows one after the other. -/
theorem verifierRows_eq (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray)
    (hidden : Array ℕ) (c : ByteArray) :
    p.verifierRows iv seeds hidden c =
      (List.range p.tau).foldl (fun acc i => acc ++ treeRows p iv seeds hidden c i) #[] := by
  unfold ParamSet.verifierRows
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, ← List.range_eq_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl


/-- A fold that pushes one value and appends one array per step. -/
theorem foldl_push_append {α β : Type*} (f : ℕ → α) (g : ℕ → Array β) (l : List ℕ)
    (a : Array α) (b : Array β) :
    l.foldl (fun acc i => (acc.1.push (f i), acc.2 ++ g i)) (a, b) =
      (a ++ (l.map f).toArray, l.foldl (fun acc i => acc ++ g i) b) := by
  induction l generalizing a b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, List.map_cons, Prod.mk.injEq, and_true]
    apply Array.toList_inj.1; simp

/-- The reference's `bit` is `Nat.testBit`. -/
theorem bit_eq_testBit (x d : ℕ) : bit x d = x.testBit d := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

/-- A conditional XOR as a bit times a vector. -/
theorem natBits_ite_xor (b : Bool) (q c : ℕ) :
    natBits (if b then q ^^^ c else q) = natBits q + bitZ b • natBits c := by
  cases b
  · funext j; simp [bitZ]
  · simp [natBits_xor, bitZ]

/-- A small VOLE has one row per level of its tree. -/
theorem convertToVole_size (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (i : ℕ)
    (bot : Bool) (hs : seeds.size = 2 ^ p.depth i) :
    (p.convertToVole iv seeds i bot).2.size = p.depth i := by
  rw [convertToVole_eq]
  exact (halving_eq_vole _ _ (by simpa using hs)).2.1

/-- All trees: with the prover's seeds off the hidden leaves, the verifier's row `d` of tree `i`
is the prover's row plus `u_i + c_i` where bit `d` of the hidden leaf is set (`c_0 = 0`). -/
theorem verifierRows_correlation (p : ParamSet) (iv : ByteArray) (pseeds vseeds : Array ByteArray)
    (hidden : Array ℕ) (c : ByteArray) (i : ℕ) (hi : i < p.tau)
    (hδ : hidden[i]! < 2 ^ p.depth i) (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ x < 2 ^ p.depth i, x ≠ hidden[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!)
    (d : ℕ) (hd : d < p.depth i) :
    natBits (p.verifierRows iv vseeds hidden c)[∑ t ∈ range i, p.depth t + d]! =
      natBits (p.smallVoles iv pseeds).2[∑ t ∈ range i, p.depth t + d]! +
        bitZ (hidden[i]!.testBit d) • (natBits (p.smallVoles iv pseeds).1[i]! +
          natBits (if i = 0 then 0
            else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))) := by
  -- Locate tree `i`'s rows in both concatenations, then the one-tree correlation.
  have hA : ∀ t, (treeRows p iv vseeds hidden c t).size = p.depth t := fun t => by
    simp only [treeRows, Array.size_map, Array.size_range]
    exact convertToVole_size _ _ _ _ _ (by simp [ParamSet.width])
  have hB : ∀ t < p.tau, (p.convertToVole iv (pseeds.extract (p.leafOffset t)
      (p.leafOffset t + p.width t)) t).2.size = p.depth t := fun t ht =>
    convertToVole_size _ _ _ _ _ (by
      rw [Array.size_extract, Nat.min_eq_left (hs t ht), Nat.add_sub_cancel_left]; rfl)
  have hoffA : ∑ t ∈ range i, p.depth t = (#[] : Array ℕ).size +
      ∑ t ∈ range i, (treeRows p iv vseeds hidden c t).size := by simp [hA]
  have hoffB : ∑ t ∈ range i, p.depth t = (#[] : Array ℕ).size +
      ∑ t ∈ range i, (p.convertToVole iv (pseeds.extract (p.leafOffset t)
        (p.leafOffset t + p.width t)) t).2.size := by
    simp only [Array.size_empty, zero_add]
    exact sum_congr rfl fun t ht => (hB t (by have := mem_range.1 ht; omega)).symm
  rw [verifierRows_eq, smallVoles_eq, foldl_push_append]
  conv_lhs => rw [hoffA]
  conv_rhs => rw [hoffB]
  rw [foldl_append_getElem! _ _ _ i hi d (by rw [hA]; exact hd),
    foldl_append_getElem! _ _ _ i hi d (by rw [hB i hi]; exact hd)]
  have hus : (#[] ++ ((List.range p.tau).map fun t => (p.convertToVole iv
      (pseeds.extract (p.leafOffset t) (p.leafOffset t + p.width t)) t).1).toArray)[i]! =
      (p.convertToVole iv (pseeds.extract (p.leafOffset i) (p.leafOffset i + p.width i)) i).1 := by
    simp [hi]
  rw [hus]
  have hq := convertToVole_correlation p iv pseeds vseeds i (p.leafOffset i) ⟨hidden[i]!, hδ⟩
    (hs i hi) (fun x hx => hseeds x x.2 fun h => hx (Fin.ext h)) d hd
  have hdq : d < (p.convertToVole iv ((Array.range (p.width i)).map fun x =>
      vseeds[p.leafOffset i + (x ^^^ hidden[i]!)]!) i true).2.size := by
    rw [convertToVole_size _ _ _ _ _ (by simp [ParamSet.width])]; exact hd
  simp only [treeRows]
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range]
  simp only [hdq, ↓reduceIte, Option.map_some, Option.getD_some]
  rw [natBits_ite_xor, bit_eq_testBit]
  simp only [ParamSet.width] at hq ⊢
  rw [hq]
  funext j
  by_cases h0 : i = 0
  · simp [h0, natBits_zero]
  · cases hb : hidden[i]!.testBit d <;> simp [h0, bitZ, add_assoc]


/-- The first row of tree `i`: the depths of the trees before it. -/
theorem sum_depth (p : ParamSet) (i : ℕ) :
    ∑ t ∈ range i, p.depth t =
      if i < p.tau1 then i * p.k else p.tau1 * p.k + (i - p.tau1) * (p.k - 1) := by
  induction i with
  | zero => split_ifs <;> simp_all
  | succ i ih =>
    rw [sum_range_succ, ih]
    unfold ParamSet.depth
    by_cases h1 : i + 1 < p.tau1
    · have h2 : i < p.tau1 := by omega
      simp only [h1, h2, ↓reduceIte]; ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i < p.tau1
      · have h3 : p.tau1 = i + 1 := by omega
        simp only [h2, ↓reduceIte]
        rw [h3, Nat.sub_self, zero_mul, add_zero]; ring
      · simp only [h2, ↓reduceIte]
        rw [show i + 1 - p.tau1 = (i - p.tau1) + 1 by omega]; ring

/-- Bit `d` of a slice from `off` is bit `off + d`. -/
theorem testBit_slice (x off w d : ℕ) (hd : d < w) :
    (slice x off w).testBit d = x.testBit (off + d) := by
  unfold slice
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hd]

/-- The hidden leaf of tree `i` is the bits of `chall_3` from the first row of tree `i` on. -/
theorem testBit_decodeChallenge (p : ParamSet) (chall3 : ByteArray) (i d : ℕ) (hi : i < p.tau)
    (hd : d < p.depth i) :
    (p.decodeChallenge chall3)[i]!.testBit d =
      (bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) := by
  unfold ParamSet.decodeChallenge
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, hi, ↓reduceIte, Option.map_some, Option.getD_some]
  rw [testBit_slice _ _ _ _ hd, sum_depth]

/-- The hidden leaf of tree `i` is a leaf of tree `i`. -/
theorem decodeChallenge_lt (p : ParamSet) (chall3 : ByteArray) (i : ℕ) (hi : i < p.tau) :
    (p.decodeChallenge chall3)[i]! < 2 ^ p.depth i := by
  unfold ParamSet.decodeChallenge
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, hi, ↓reduceIte, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (by positivity)


/-- The verifier's rows from `chall_3`: with the prover's seeds off the hidden leaves that
`chall_3` names, row `d` of tree `i` (position `r = Σ_{t<i} depth t + d`) is the prover's row
plus `u_i + c_i` where bit `r` of `chall_3` is set. -/
theorem verifierRows_decodeChallenge (p : ParamSet) (iv : ByteArray)
    (pseeds vseeds : Array ByteArray) (chall3 c : ByteArray) (i : ℕ) (hi : i < p.tau)
    (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!)
    (d : ℕ) (hd : d < p.depth i) :
    natBits (p.verifierRows iv vseeds (p.decodeChallenge chall3) c)[∑ t ∈ range i, p.depth t + d]! =
      natBits (p.smallVoles iv pseeds).2[∑ t ∈ range i, p.depth t + d]! +
        bitZ ((bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d)) •
          (natBits (p.smallVoles iv pseeds).1[i]! +
            natBits (if i = 0 then 0
              else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))) := by
  -- The tree-by-tree correlation, with the hidden leaf's bit read from `chall_3`.
  rw [verifierRows_correlation p iv pseeds vseeds _ c i hi (decodeChallenge_lt p chall3 i hi) hs
    hseeds d hd, testBit_decodeChallenge p chall3 i d hi hd]

/-! ## Columns and the CRT lift -/

/-- A position below `Σ_{t<n} f t` lies in exactly one block: block `i`, offset `d`. -/
theorem exists_block (f : ℕ → ℕ) (n r : ℕ) (hr : r < ∑ t ∈ range n, f t) :
    ∃ i < n, ∃ d < f i, r = ∑ t ∈ range i, f t + d := by
  -- Induction on the number of blocks: the position is in the last block or before it.
  induction n with
  | zero => simp at hr
  | succ n ih =>
    rw [sum_range_succ] at hr
    by_cases h : r < ∑ t ∈ range n, f t
    · obtain ⟨i, hi, d, hd, rfl⟩ := ih h
      exact ⟨i, by omega, d, hd, rfl⟩
    · exact ⟨n, by omega, r - ∑ t ∈ range n, f t, by omega, by omega⟩

/-- The rows of all trees number `λ - w_grind`, the bits of `Δ'`. -/
theorem sum_depth_tau (p : ParamSet) (hp : p ∈ allParamSets) :
    ∑ t ∈ range p.tau, p.depth t = p.lambda - p.wGrind := by
  -- The closed form of `sum_depth`, checked for each parameter set.
  rw [sum_depth]
  simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The verifier's rows number `Σ_t depth t`. -/
theorem size_verifierRows (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray)
    (hidden : Array ℕ) (c : ByteArray) :
    (p.verifierRows iv seeds hidden c).size = ∑ t ∈ range p.tau, p.depth t := by
  -- Each tree contributes one row per level.
  rw [verifierRows_eq, foldl_append_size]
  simp only [Array.size_empty, zero_add]
  refine sum_congr rfl fun t _ => ?_
  simp only [treeRows, Array.size_map, Array.size_range]
  exact convertToVole_size _ _ _ _ _ (by simp [ParamSet.width])

/-- The prover's rows number `Σ_t depth t`. -/
theorem size_smallVoles (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray)
    (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ seeds.size) :
    (p.smallVoles iv seeds).2.size = ∑ t ∈ range p.tau, p.depth t := by
  -- Each tree contributes one row per level.
  rw [smallVoles_eq, foldl_push_append, foldl_append_size]
  simp only [Array.size_empty, zero_add]
  refine sum_congr rfl fun t ht => convertToVole_size _ _ _ _ _ ?_
  rw [Array.size_extract, Nat.min_eq_left (hs t (mem_range.1 ht)), Nat.add_sub_cancel_left]; rfl

/-- Bits of numbers: `bitZ` of a bit of `a` is coordinate `x` of `natBits a`. -/
theorem natBits_apply (a x : ℕ) : natBits a x = bitZ (a.testBit x) := rfl

/-- The row correlation at one bit: bit `x` of the verifier's row is bit `x` of the prover's,
flipped where `chall_3`'s bit is set and `u_i + c_i` has bit `x`. -/
theorem testBit_verifierRows (p : ParamSet) (iv : ByteArray) (pseeds vseeds : Array ByteArray)
    (chall3 c : ByteArray) (i : ℕ) (hi : i < p.tau)
    (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!)
    (d : ℕ) (hd : d < p.depth i) (x : ℕ) :
    (p.verifierRows iv vseeds (p.decodeChallenge chall3) c)[∑ t ∈ range i, p.depth t + d]!.testBit x =
      ((p.smallVoles iv pseeds).2[∑ t ∈ range i, p.depth t + d]!.testBit x ^^
        ((bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) &&
          ((p.smallVoles iv pseeds).1[i]! ^^^ (if i = 0 then 0
            else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x)) := by
  -- Coordinate `x` of the vector equation, read back through the injective `bitZ`.
  have h := congrFun (verifierRows_decodeChallenge p iv pseeds vseeds chall3 c i hi hs hseeds d hd) x
  apply bitZ_injective
  rw [← natBits_apply, h, bitZ_xor, bitZ_and, ← natBits_xor]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, natBits_apply]

/-- The VOLE on the columns: with the prover's seeds off the hidden leaves and consistent
corrections (`u_i + c_i` agrees with `u_0` on the first `ℓ` bits), column `x < ℓ` of the
verifier's rows is the prover's column plus `Δ'` (the low `λ - w_grind` bits of `chall_3`) where
bit `x` of `u_0` is set. -/
theorem columnsOf_verifierRows (p : ParamSet) (hp : p ∈ allParamSets) (iv : ByteArray)
    (pseeds vseeds : Array ByteArray) (chall3 c : ByteArray)
    (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((p.smallVoles iv pseeds).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (p.smallVoles iv pseeds).1[0]!.testBit x)
    (x : ℕ) (hx : x < p.ell) :
    (columnsOf (p.verifierRows iv vseeds (p.decodeChallenge chall3) c) p.ellHat)[x]! =
      (columnsOf (p.smallVoles iv pseeds).2 p.ellHat)[x]! ^^^
        (if (p.smallVoles iv pseeds).1[0]!.testBit x then
          slice (bitsOf chall3) 0 (p.lambda - p.wGrind) else 0) := by
  -- Bit by bit: a bit below the row count is a row of some tree, where the row correlation
  -- applies; above it both columns are zero.
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_xor, (columnsOf_spec _ _).2, (columnsOf_spec _ _).2, size_verifierRows,
    size_smallVoles p iv pseeds hs, sum_depth_tau p hp]
  have hxe : x < p.ellHat := by unfold ParamSet.ellHat; omega
  by_cases hr : r < p.lambda - p.wGrind
  · rw [← sum_depth_tau p hp] at hr
    obtain ⟨i, hi, d, hd, rfl⟩ := exists_block _ _ _ hr
    rw [testBit_verifierRows p iv pseeds vseeds chall3 c i hi hs (hseeds i hi) d hd x,
      hcons i hi x hx]
    have hr' := hr
    rw [sum_depth_tau p hp] at hr'
    by_cases hu : (p.smallVoles iv pseeds).1[0]!.testBit x
    · simp [hxe, hu, testBit_slice _ _ _ _ hr', hr']
    · simp [hxe, hu]
  · by_cases hu : (p.smallVoles iv pseeds).1[0]!.testBit x
    · have : (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)).testBit r = false := by
        unfold slice
        rw [Nat.testBit_mod_two_pow]; simp [hr]
      simp [hr, hu, this]
    · simp [hr, hu]

/-- `matMulTbl` sends `0` to `0`. -/
theorem matMulTbl_zero (table : Array ℕ) (cols : ℕ) : matMulTbl table 0 cols = 0 := by
  -- Every output bit is the parity of `0`.
  apply Nat.eq_of_testBit_eq
  intro j
  simp [testBit_matMulTbl, parity_zero]

/-- The VOLE after the CRT lift: with the prover's seeds off the hidden leaves and consistent
corrections, the verifier's lifted row `x < ℓ` is the prover's plus `W_CRT · Δ'` where bit `x`
of `u_0` is set (`λ - w_grind` output bits, as the reference lifts the rows). -/
theorem liftColumns_verifierRows (p : ParamSet) (hp : p ∈ allParamSets) (t : Crt.Tables)
    (iv : ByteArray) (pseeds vseeds : Array ByteArray) (chall3 c : ByteArray)
    (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((p.smallVoles iv pseeds).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (p.smallVoles iv pseeds).1[0]!.testBit x)
    (x : ℕ) (hx : x < p.ell) :
    (p.liftColumns t (columnsOf (p.verifierRows iv vseeds (p.decodeChallenge chall3) c)
        p.ellHat))[x]! =
      (p.liftColumns t (columnsOf (p.smallVoles iv pseeds).2 p.ellHat))[x]! ^^^
        (if (p.smallVoles iv pseeds).1[0]!.testBit x then
          matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind))
            (p.lambda - p.wGrind) else 0) := by
  -- The lift is XOR-linear; apply it to the column correlation.
  have hsz : ∀ rows : Array ℕ, x < (columnsOf rows p.ellHat).size := fun rows => by
    rw [(columnsOf_spec _ _).1]; unfold ParamSet.ellHat; omega
  have hlift : ∀ rows : Array ℕ, (p.liftColumns t (columnsOf rows p.ellHat))[x]! =
      matMulTbl t.wCrt (columnsOf rows p.ellHat)[x]! (p.lambda - p.wGrind) := fun rows => by
    unfold ParamSet.liftColumns
    have h1 : x < (columnsOf rows p.ellHat).size := hsz rows
    simp [hx, h1]
  rw [hlift, hlift, columnsOf_verifierRows p hp iv pseeds vseeds chall3 c hs hseeds hcons x hx,
    matMulTbl_xor]
  split_ifs <;> simp [matMulTbl_zero]

end FAEST
