/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtProduct
public import Assay.Kat.Bytes

/-!
# The masks' VOLE correlation

The commitment's masks `ū_m`, `v̄_m` and the verifier's `q̄_m` satisfy `q̄_m = v̄_m + ū_m · Δ`
in `F_{2^λ}`, with `Δ = W_CRT · Δ'`, for an honest commitment and consistent corrections. Each
mask is the output of the CRT tables on tree residues and gate bits:

* the trees: block `k` of the verifier's residues minus the prover's is `u_k · Δ'_k` modulo the
  `k`-th tree modulus (`rtBlock_verifierRows`), and the prover's `ū_m` has exactly these
  residues (`treeVec_uBar`), since its high part is a multiple of `M_TREE`;
* the gates: the verifier's key of gate `e` is the prover's left point plus `γ_e · u'`
  (`gateLeft_verifierRows`), so with the received `c_mult` its gate bits differ from the
  prover's by the gate mask of `ū_m` and `Δ'` (`gates_xor_eq_gateMask`);
* together, `q̄_m ⊕ v̄_m` is `Tables.mul ū_m Δ'` (`qBar_xor_vBar`), the field product by
  `elem_tables_mul`, as `ū_m < 2^λ` (`uBar_lt`, the tree product having degree `λ - w_grind`).

The table shape (`ParamSet.tableShapeHolds`) and the table identities are the checks
`lake exe crt_tables` runs on every parameter set.

## Main results

* `FAEST.qBar_xor_vBar` — `q̄_m ⊕ v̄_m = Tables.mul ū_m Δ'`.
* `FAEST.elem_qBar` — `q̄_m = v̄_m + ū_m · Δ` in `F_{2^λ}`.
-/

@[expose] public section

open Polynomial Assay Finset
namespace FAEST

/-- The offset of block `n`: the widths of the blocks before it. -/
def blockOff (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ t ∈ range n, w t

/-- Blocks `F 0, …, F (n-1)` of widths `w`, concatenated from bit `0`. -/
def blockSum (w F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockSum w F n ^^^ (F n <<< blockOff w n)

/-- Blocks below their widths concatenate to a number below `2 ^ blockOff w n`. -/
theorem blockSum_lt {w F : ℕ → ℕ} {n : ℕ} (hF : ∀ t < n, F t < 2 ^ w t) :
    blockSum w F n < 2 ^ blockOff w n := by
  induction n with
  | zero => simp [blockSum, blockOff]
  | succ n ih =>
    have h1 := ih fun t ht => hF t (by omega)
    have h2 := hF n (by omega)
    rw [blockSum, show blockOff w (n + 1) = blockOff w n + w n by simp [blockOff, sum_range_succ]]
    apply Nat.xor_lt_two_pow
    · exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.shiftLeft_eq, pow_add, mul_comm (2 ^ blockOff w n)]
      exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)

/-- `blockSum` is XOR-linear in its blocks. -/
theorem blockSum_xor (w F G : ℕ → ℕ) (n : ℕ) :
    blockSum w (fun k => F k ^^^ G k) n = blockSum w F n ^^^ blockSum w G n := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    simp only [blockSum, ih, Nat.shiftLeft_xor_distrib]
    ac_rfl

/-- `blockSum` depends only on the first `n` blocks. -/
theorem blockSum_congr {w F G : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, F k = G k) :
    blockSum w F n = blockSum w G n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blockSum, ih fun k hk => h k (by omega), h n (by omega)]

/-- Bit `d` of block `k` of a concatenation is bit `d` of `F k`. -/
theorem testBit_blockSum {w F : ℕ → ℕ} {n : ℕ} (hF : ∀ t < n, F t < 2 ^ w t) {k d : ℕ}
    (hk : k < n) (hd : d < w k) : (blockSum w F n).testBit (blockOff w k + d) = (F k).testBit d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blockSum, Nat.testBit_xor, Nat.testBit_shiftLeft]
    rcases Nat.lt_or_ge k n with hkn | hkn
    · rw [ih (fun t ht => hF t (by omega)) hkn]
      have : blockOff w k + d < blockOff w n := by
        have : blockOff w (k + 1) ≤ blockOff w n := sum_le_sum_of_subset (by
          intro x; simp only [mem_range]; omega)
        simp only [blockOff, sum_range_succ] at this ⊢; omega
      simp [show ¬ blockOff w n ≤ blockOff w k + d by omega]
    · obtain rfl : k = n := by omega
      have h1 := blockSum_lt (w := w) (F := F) (n := k) (fun t ht => hF t (by omega))
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp [show blockOff w k + d - blockOff w k = d by omega]

/-- Block `k` of a concatenation, sliced at its offset, is `F k`. -/
theorem slice_blockSum {w F : ℕ → ℕ} {n : ℕ} (hF : ∀ t < n, F t < 2 ^ w t) {k : ℕ}
    (hk : k < n) : slice (blockSum w F n) (blockOff w k) (w k) = F k := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < w k
  · rw [testBit_slice _ _ _ _ hd, testBit_blockSum hF hk hd]
  · unfold slice
    rw [Nat.testBit_mod_two_pow, Nat.testBit_lt_two_pow (lt_of_lt_of_le (hF k hk)
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hd]

/-- A concatenation is its first block followed by the shifted others. -/
theorem blockSum_cons (w F : ℕ → ℕ) (n : ℕ) :
    blockSum w F (n + 1) = F 0 ^^^ (blockSum (fun k => w (k + 1)) (fun k => F (k + 1)) n <<< w 0) := by
  induction n with
  | zero => simp [blockSum, blockOff]
  | succ n ih =>
    rw [blockSum, ih, blockSum, Nat.shiftLeft_xor_distrib, Nat.xor_assoc, ← Nat.shiftLeft_add]
    congr 3
    simp only [blockOff, sum_range_succ']

/-- A fold that ORs each block in at a running offset computes `blockSum`. -/
theorem blockSum_fold (w : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) (hG : ∀ t < n, ∀ o, G t o < 2 ^ w t) :
    (List.range n).foldl (fun (b : ℕ × ℕ) a => (b.1 ||| G a b.2 <<< b.2, b.2 + w a)) (0, 0) =
      (blockSum w (fun k => G k (blockOff w k)) n, blockOff w n) := by
  induction n with
  | zero => simp [blockSum, blockOff]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih fun t ht => hG t (by omega), List.foldl_cons,
      List.foldl_nil, Assay.or_shiftLeft_eq_xor (blockSum_lt fun t ht => hG t (by omega) _)]
    simp [blockSum, blockOff, sum_range_succ]

/-- Two concatenations built by one fold, with a running offset. -/
theorem blockSum_fold₂ (w : ℕ → ℕ) (A B : ℕ → ℕ → ℕ) (n : ℕ) (hA : ∀ t < n, ∀ o, A t o < 2 ^ w t)
    (hB : ∀ t < n, ∀ o, B t o < 2 ^ w t) :
    (List.range n).foldl (fun (b : ℕ × ℕ × ℕ) a =>
        (b.1 ||| A a b.2.2 <<< b.2.2, b.2.1 ||| B a b.2.2 <<< b.2.2, b.2.2 + w a)) (0, 0, 0) =
      (blockSum w (fun k => A k (blockOff w k)) n, blockSum w (fun k => B k (blockOff w k)) n,
        blockOff w n) := by
  induction n with
  | zero => simp [blockSum, blockOff]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (fun t ht => hA t (by omega))
      (fun t ht => hB t (by omega)), List.foldl_cons, List.foldl_nil,
      Assay.or_shiftLeft_eq_xor (blockSum_lt fun t ht => hA t (by omega) _),
      Assay.or_shiftLeft_eq_xor (blockSum_lt fun t ht => hB t (by omega) _)]
    simp [blockSum, blockOff, sum_range_succ]

/-- `residuesFrom` is a concatenation of residues. -/
theorem residuesFrom_blockSum (l : List ℕ) (off c : ℕ) :
    Crt.residuesFrom l off c =
      blockSum (fun k => Crt.pdeg l[k]!) (fun k => Crt.pmod c l[k]!) l.length <<< off := by
  induction l generalizing off with
  | nil => simp [Crt.residuesFrom, blockSum]
  | cons m l ih =>
    rw [Crt.residuesFrom, ih, List.length_cons, blockSum_cons]
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.shiftLeft_xor_distrib,
      ← Nat.shiftLeft_add, Nat.add_comm off]

/-- A nonzero polynomial over `ZMod 2` is monic. -/
theorem monic_toPoly {a : ℕ} (ha : a ≠ 0) : (toPoly a).Monic := by
  have hne : toPoly a ≠ 0 := fun h => ha (toPoly_injective (by rw [h, toPoly_zero]))
  unfold Polynomial.Monic
  have := Polynomial.leadingCoeff_ne_zero.2 hne
  generalize (toPoly a).leadingCoeff = c at this ⊢
  fin_cases c
  · exact absurd rfl this
  · rfl

/-- A polynomial of degree below the modulus's is its own residue. -/
theorem pmod_eq_self_of_lt {a m : ℕ} (hm : m ≠ 0) (ha : a < 2 ^ Crt.pdeg m) : Crt.pmod a m = a := by
  apply toPoly_injective
  rw [Crt.toPoly_pmod hm, Polynomial.modByMonic_eq_self_iff (monic_toPoly hm)]
  have hd := degree_toPoly_lt ha
  have hm' : ((Crt.pdeg m : ℕ) : WithBot ℕ) ≤ (toPoly m).degree := by
    by_contra h
    have := (lt_two_pow_iff_degree_lt m (Crt.pdeg m)).2 (not_le.1 h)
    exact absurd (Nat.log2_self_le hm) (by unfold Crt.pdeg at this; omega)
  exact lt_of_lt_of_le hd hm'

/-- `treeVec` is the concatenation of the residue products. -/
theorem treeVec_blockSum {moduli : Array ℕ} (hms : ∀ m ∈ moduli, m ≠ 0) (a b : ℕ) :
    Crt.treeVec moduli a b = blockSum (fun k => Crt.pdeg moduli[k]!)
      (fun k => Crt.pmulmod (Crt.pmod a moduli[k]!) (Crt.pmod b moduli[k]!) moduli[k]!)
      moduli.size := by
  unfold Crt.treeVec
  rw [← Assay.foldl_range_array_getElem!]
  rw [List.foldl_ext _ (fun (s : ℕ × ℕ) k => (s.1 ||| Crt.pmulmod (Crt.pmod a moduli[k]!)
      (Crt.pmod b moduli[k]!) moduli[k]! <<< s.2, s.2 + Crt.pdeg moduli[k]!)) (0, 0)
      (fun s k _ => by rcases s with ⟨v, o⟩; rfl)]
  rw [blockSum_fold _ (fun k _ => Crt.pmulmod (Crt.pmod a moduli[k]!) (Crt.pmod b moduli[k]!)
    moduli[k]!) _ fun k hk _ => Crt.pmulmod_lt (hms _ (by
    rw [getElem!_pos moduli k hk]; exact Array.getElem_mem hk))]

/-- Block `k` of the residues of `c` is `c` modulo the `k`-th modulus. -/
theorem slice_residues {moduli : Array ℕ} (hms : ∀ m ∈ moduli, m ≠ 0) (c : ℕ) {k : ℕ}
    (hk : k < moduli.size) :
    slice (Crt.residues moduli c) (blockOff (fun k => Crt.pdeg moduli[k]!) k)
      (Crt.pdeg moduli[k]!) = Crt.pmod c moduli[k]! := by
  have hne : ∀ t < moduli.size, moduli[t]! ≠ 0 := fun t ht => hms _ (by
    rw [getElem!_pos moduli t ht]; exact Array.getElem_mem ht)
  unfold Crt.residues
  rw [residuesFrom_blockSum, Nat.shiftLeft_zero]
  simp only [Array.getElem!_toList, Array.length_toList]
  exact slice_blockSum (fun t ht => Crt.pmod_lt (hne t ht)) hk

/-- A fold of `pmul` is the product in `F₂[x]`. -/
theorem toPoly_foldl_pmul (l : List ℕ) (a : ℕ) :
    toPoly (l.foldl Crt.pmul a) = toPoly a * (l.map toPoly).prod := by
  induction l generalizing a with
  | nil => simp
  | cons m l ih => rw [List.foldl_cons, ih, Crt.toPoly_pmul, List.map_cons, List.prod_cons, mul_assoc]

/-- Multiples of the tree product vanish modulo each tree modulus. -/
theorem pmod_pmul_mTree {moduli : Array ℕ} (hms : ∀ m ∈ moduli, m ≠ 0) (x : ℕ) {k : ℕ}
    (hk : k < moduli.size) : Crt.pmod (Crt.pmul x (Crt.mTree moduli)) moduli[k]! = 0 := by
  have hm : moduli[k]! ≠ 0 := hms _ (by rw [getElem!_pos moduli k hk]; exact Array.getElem_mem hk)
  apply toPoly_injective
  rw [Crt.toPoly_pmod hm, toPoly_zero, Polynomial.modByMonic_eq_zero_iff_dvd (monic_toPoly hm),
    Crt.toPoly_pmul, Crt.mTree, ← Array.foldl_toList, toPoly_foldl_pmul, toPoly_one, one_mul]
  apply Dvd.dvd.mul_left
  apply List.dvd_prod
  rw [List.mem_map]
  exact ⟨moduli[k]!, by rw [Array.mem_toList_iff, getElem!_pos moduli k hk]; exact Array.getElem_mem hk, rfl⟩

/-- The derived tables' `M_TREE` is the product of their moduli. -/
theorem tables_mTree {p : ParamSet} {t : Crt.Tables} (h : p.tables = some t) :
    t.mTree = Crt.mTree t.moduli := by
  unfold ParamSet.tables at h
  obtain ⟨s, -, ht⟩ := Option.bind_eq_some_iff.1 h
  unfold Crt.deriveTables Crt.deriveTablesWith at ht
  simp only at ht
  split at ht
  · exact absurd ht (by simp)
  · obtain rfl := Option.some.inj ht
    rfl

/-- **Rows correlated with a prover's small VOLEs**: the rows `Q` number `Σ_t depth t`, as the
prover's do, and bit `x` of `Q`'s row `d` of tree `i` is the prover's, flipped where `chall_3`'s
bit is set and `u_i + c_i` has bit `x` (`c_0 = 0`). The verifier's rows from the prover's seeds
off the hidden leaves are (`verifierRows_rowsCorrelated`). -/
structure ParamSet.RowsCorrelated (p : ParamSet) (chall3 c : ByteArray) (Q : Array ℕ)
    (sv : Array ℕ × Array ℕ) : Prop where
  /-- The rows number `Σ_t depth t`. -/
  size_Q : Q.size = ∑ t ∈ range p.tau, p.depth t
  /-- The prover's rows number `Σ_t depth t`. -/
  size_sv : sv.2.size = ∑ t ∈ range p.tau, p.depth t
  /-- The row correlation at each bit. -/
  testBit : ∀ i < p.tau, ∀ d < p.depth i, ∀ x,
    Q[∑ t ∈ range i, p.depth t + d]!.testBit x =
      (sv.2[∑ t ∈ range i, p.depth t + d]!.testBit x ^^
        ((bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) &&
          (sv.1[i]! ^^^ (if i = 0 then 0
            else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x))

/-- The verifier's rows from the prover's seeds off the hidden leaves are correlated with the
prover's small VOLEs. -/
theorem verifierRows_rowsCorrelated (p : ParamSet) (iv : ByteArray)
    (pseeds vseeds : Array ByteArray) (chall3 c : ByteArray)
    (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!) :
    p.RowsCorrelated chall3 c (p.verifierRows iv vseeds (p.decodeChallenge chall3) c)
      (p.smallVoles iv pseeds) :=
  ⟨size_verifierRows _ _ _ _ _, size_smallVoles p iv pseeds hs,
    fun i hi d hd x => testBit_verifierRows p iv pseeds vseeds chall3 c i hi hs (hseeds i hi) d hd x⟩

/-- **The VOLE on the columns, for correlated rows**: with consistent corrections (`u_i + c_i`
agrees with `u_0` on the first `ℓ` bits), column `x < ℓ` of `Q` is the prover's column plus `Δ'`
(the low `λ - w_grind` bits of `chall_3`) where bit `x` of `u_0` is set. -/
theorem columnsOf_rowsCorrelated (p : ParamSet) (hp : p ∈ allParamSets) (Q : Array ℕ)
    (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray) (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      (sv.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv.1[0]!.testBit x)
    (x : ℕ) (hx : x < p.ell) :
    (columnsOf Q p.ellHat)[x]! =
      (columnsOf sv.2 p.ellHat)[x]! ^^^
        (if sv.1[0]!.testBit x then slice (bitsOf chall3) 0 (p.lambda - p.wGrind) else 0) := by
  -- Bit by bit: a bit below the row count is a row of some tree, where the row correlation
  -- applies; above it both columns are zero.
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_xor, (columnsOf_spec _ _).2, (columnsOf_spec _ _).2, hQ.size_Q, hQ.size_sv,
    sum_depth_tau p hp]
  have hxe : x < p.ellHat := by unfold ParamSet.ellHat; omega
  by_cases hr : r < p.lambda - p.wGrind
  · rw [← sum_depth_tau p hp] at hr
    obtain ⟨i, hi, d, hd, rfl⟩ := exists_block _ _ _ hr
    rw [hQ.testBit i hi d hd x, hcons i hi x hx]
    have hr' := hr
    rw [sum_depth_tau p hp] at hr'
    by_cases hu : sv.1[0]!.testBit x
    · simp [hxe, hu, testBit_slice _ _ _ _ hr', hr']
    · simp [hxe, hu]
  · by_cases hu : sv.1[0]!.testBit x
    · have : (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)).testBit r = false := by
        unfold slice
        rw [Nat.testBit_mod_two_pow]; simp [hr]
      simp [hr, hu, this]
    · simp [hr, hu]

/-- **The VOLE after the CRT lift, for correlated rows**: with consistent corrections, the lifted
row `x < ℓ` of `Q` is the prover's plus `W_CRT · Δ'` where bit `x` of `u_0` is set. -/
theorem liftColumns_rowsCorrelated (p : ParamSet) (hp : p ∈ allParamSets) (t : Crt.Tables)
    (Q : Array ℕ) (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      (sv.1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        sv.1[0]!.testBit x)
    (x : ℕ) (hx : x < p.ell) :
    (p.liftColumns t (columnsOf Q p.ellHat))[x]! =
      (p.liftColumns t (columnsOf sv.2 p.ellHat))[x]! ^^^
        (if sv.1[0]!.testBit x then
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
  rw [hlift, hlift, columnsOf_rowsCorrelated p hp Q sv chall3 c hQ hcons x hx, matMulTbl_xor]
  split_ifs <;> simp [matMulTbl_zero]

/-- Off the first `ℓ` bits the corrections are zero: bit `x ≥ ℓ` of the verifier's row in tree
`i` is the prover's, flipped where `chall_3`'s bit is set and `u_i` has bit `x`. -/
theorem testBit_verifierRows_mask (p : ParamSet) (Q : Array ℕ) (sv : Array ℕ × Array ℕ)
    (chall3 c : ByteArray) (i : ℕ) (hi : i < p.tau)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (d : ℕ) (hd : d < p.depth i) {x : ℕ} (hx : p.ell ≤ x) :
    (Q)[∑ t ∈ range i, p.depth t + d]!.testBit x =
      ((sv).2[∑ t ∈ range i, p.depth t + d]!.testBit x ^^
        ((bitsOf chall3).testBit (∑ t ∈ range i, p.depth t + d) &&
          (sv).1[i]!.testBit x)) := by
  rw [hQ.testBit i hi d hd x, Nat.testBit_xor]
  have hc : (if i = 0 then 0 else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8)))).testBit
      x = false := by
    split_ifs
    · exact Nat.zero_testBit x
    · apply Nat.testBit_lt_two_pow
      refine lt_of_lt_of_le (ofLE_lt _) (Nat.pow_le_pow_right (by omega) ?_)
      rw [ByteArray.size_extract]
      have : i * (p.ell / 8) - (i - 1) * (p.ell / 8) ≤ p.ell / 8 := by
        rcases i with _ | i
        · omega
        · simp [Nat.succ_mul]
      omega
  rw [hc, Bool.xor_false]

/-- The slice of tree `i` of a mask column `x` (`ℓ ≤ x < ℓ̂`): the verifier's is the prover's plus
the slice of `chall_3` where `u_i` has bit `x`. -/
theorem slice_columnsOf_verifierRows_mask (p : ParamSet) (Q : Array ℕ)
    (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray) (i : ℕ) (hi : i < p.tau)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    {x : ℕ} (hx : p.ell ≤ x) (hx' : x < p.ellHat) :
    slice (columnsOf (Q) p.ellHat)[x]!
        (∑ t ∈ range i, p.depth t) (p.depth i) =
      slice (columnsOf (sv).2 p.ellHat)[x]! (∑ t ∈ range i, p.depth t)
          (p.depth i) ^^^
        (if (sv).1[i]!.testBit x then
          slice (bitsOf chall3) (∑ t ∈ range i, p.depth t) (p.depth i) else 0) := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < p.depth i
  · have hr : ∑ t ∈ range i, p.depth t + d < ∑ t ∈ range p.tau, p.depth t := by
      have : ∑ t ∈ range (i + 1), p.depth t ≤ ∑ t ∈ range p.tau, p.depth t :=
        sum_le_sum_of_subset (by intro y; simp only [mem_range]; omega)
      rw [sum_range_succ] at this; omega
    rw [Nat.testBit_xor, testBit_slice _ _ _ _ hd, testBit_slice _ _ _ _ hd,
      (columnsOf_spec _ _).2, (columnsOf_spec _ _).2, hQ.size_Q,
      hQ.size_sv,
      testBit_verifierRows_mask p Q sv chall3 c i hi hQ d hd hx]
    split_ifs with hu
    · rw [testBit_slice _ _ _ _ hd]; simp [hx', hr, hu]
    · simp [hx', hr, hu]
  · have h0 : ∀ y off, (slice y off (p.depth i)).testBit d = false := fun y off => by
      unfold slice; rw [Nat.testBit_mod_two_pow]; simp [hd]
    rw [Nat.testBit_xor, h0, h0]
    split_ifs
    · rw [h0]; rfl
    · simp

/-- The low `n + 1` bits as a polynomial: the low `n` bits plus the term of degree `n`. -/
theorem toPoly_mod_two_pow_succ (a n : ℕ) :
    toPoly (a % 2 ^ (n + 1)) = toPoly (a % 2 ^ n) + (if a.testBit n then X ^ n else 0) := by
  have : a % 2 ^ (n + 1) = a % 2 ^ n ^^^ (if a.testBit n then 2 ^ n else 0) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    split_ifs with h
    · rw [Nat.testBit_two_pow]
      by_cases hj : j = n
      · subst hj; simp [h]
      · rcases Nat.lt_or_gt_of_ne hj with hl | hl
        · simp [hl, show j < n + 1 by omega, show n ≠ j by omega]
        · simp [show ¬ j < n + 1 by omega, show ¬ j < n by omega, show n ≠ j by omega]
    · rw [Nat.zero_testBit, Bool.xor_false]
      by_cases hj : j = n
      · subst hj; simp [h]
      · rcases Nat.lt_or_gt_of_ne hj with hl | hl
        · simp [hl, show j < n + 1 by omega]
        · simp [show ¬ j < n + 1 by omega, show ¬ j < n by omega]
  rw [this, toPoly_xor]
  split_ifs
  · rw [← Nat.one_shiftLeft, toPoly_shiftLeft, toPoly_one, mul_one]
  · rw [toPoly_zero]

/-- Shifting by `n` multiplies by `x ^ n`. -/
theorem toPoly_foldl_shift (a b n : ℕ) :
    toPoly ((List.range n).foldl (fun acc d => acc ^^^ ((if a.testBit d then b else 0) <<< d)) 0) =
      toPoly (a % 2 ^ n) * toPoly b := by
  induction n with
  | zero => simp [toPoly_zero, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toPoly_xor, ih,
      toPoly_mod_two_pow_succ, add_mul, toPoly_shiftLeft]
    split_ifs <;> simp [toPoly_zero, mul_comm]

/-- The tree residue of block `k` for mask `m` from columns `cols`, with the block's rows from
bit `off`: the column slices `[ℓ_m, ℓ_m + depth k)` read as a polynomial, modulo tree modulus `k`. -/
def ParamSet.rtBlock (p : ParamSet) (t : Crt.Tables) (cols : Array ℕ) (m k off : ℕ) : ℕ :=
  Crt.pmod ((List.range (p.depth k)).foldl (fun acc d =>
    acc ^^^ (slice cols[p.ell + m * p.depth 0 + d]! off (p.depth k) <<< d)) 0) t.moduli[k]!

/-- The verifier's tree residues of mask `m`, block by block. -/
theorem treeResidues_eq (p : ParamSet) {t : Crt.Tables} (hshape : p.tableShapeHolds t = true)
    (hms : ∀ m ∈ t.moduli, m ≠ 0) (cols : Array ℕ) {m : ℕ} (hm : m < nMaskCount) :
    (p.treeResidues t cols)[m]! =
      blockSum p.depth (fun k => p.rtBlock t cols m k (blockOff p.depth k)) p.tau := by
  have hdeg : ∀ k < p.tau, Crt.pdeg t.moduli[k]! = p.depth k ∧ t.moduli[k]! ≠ 0 := by
    intro k hk
    simp only [ParamSet.tableShapeHolds, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hshape
    refine ⟨hshape.2 k hk, hms _ ?_⟩
    rw [getElem!_pos t.moduli k (by omega)]; exact Array.getElem_mem _
  unfold ParamSet.treeResidues
  rw [getElem!_pos _ m (by simpa using hm)]
  simp only [Array.getElem_map, Array.getElem_range, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, ← List.range_eq_range', pure_bind]
  exact congrArg Prod.fst (blockSum_fold p.depth (fun k off => p.rtBlock t cols m k off) p.tau
    (fun k hk o => by rw [← (hdeg k hk).1]; exact Crt.pmod_lt (hdeg k hk).2))

/-- Tree `0` is the deepest. -/
theorem depth_le_depth_zero (p : ParamSet) (k : ℕ) : p.depth k ≤ p.depth 0 := by
  unfold ParamSet.depth; split_ifs <;> omega

/-- A shift-and-XOR fold over the bits of `b` is the product with `b`. -/
theorem foldl_shift_eq_pmul (a b n : ℕ) :
    (List.range n).foldl (fun acc d => acc ^^^ ((if a.testBit d then b else 0) <<< d)) 0 =
      Crt.pmul (a % 2 ^ n) b := by
  apply toPoly_injective
  rw [toPoly_foldl_shift, Crt.toPoly_pmul]

/-- The tree residues of the verifier's mask columns are the prover's plus the products of the
blocks of `u_k` and of `chall_3`, modulo the tree moduli. -/
theorem rtBlock_verifierRows (p : ParamSet) (t : Crt.Tables) (Q : Array ℕ)
    (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray) {k : ℕ} (hk : k < p.tau)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    {m : ℕ} (hm : m < nMaskCount) :
    p.rtBlock t (columnsOf (Q) p.ellHat) m k
        (blockOff p.depth k) ^^^
      p.rtBlock t (columnsOf (sv).2 p.ellHat) m k (blockOff p.depth k) =
      Crt.pmulmod (slice (sv).1[k]! (p.ell + m * p.depth 0) (p.depth k))
        (slice (bitsOf chall3) (blockOff p.depth k) (p.depth k)) t.moduli[k]! := by
  unfold ParamSet.rtBlock
  rw [← Crt.pmod_xor]
  rw [List.foldl_ext _ (fun acc d => acc ^^^
      ((slice (columnsOf (sv).2 p.ellHat)[p.ell + m * p.depth 0 + d]!
        (blockOff p.depth k) (p.depth k) <<< d) ^^^
      ((if ((sv).1[k]! >>> (p.ell + m * p.depth 0)).testBit d then
        slice (bitsOf chall3) (blockOff p.depth k) (p.depth k) else 0) <<< d))) 0
    (fun acc d hd => by
      rw [List.mem_range] at hd
      have hx : p.ell + m * p.depth 0 + d < p.ellHat := by
        have := depth_le_depth_zero p k
        have : m * p.depth 0 + p.depth 0 ≤ nMaskCount * p.depth 0 := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
        unfold ParamSet.ellHat; omega
      rw [blockOff, slice_columnsOf_verifierRows_mask p Q sv chall3 c k hk hQ
        (by omega) hx, Nat.shiftLeft_xor_distrib, Nat.testBit_shiftRight])]
  rw [foldl_xor_split, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
    foldl_shift_eq_pmul]
  rfl

/-- Offsets depend only on the widths before them. -/
theorem blockOff_congr {w w' : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, w k = w' k) {k : ℕ} (hk : k ≤ n) :
    blockOff w k = blockOff w' k :=
  sum_congr rfl fun t ht => h t (by rw [mem_range] at ht; omega)

/-- Concatenations depend only on the first `n` widths. -/
theorem blockSum_congr_w {w w' F : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, w k = w' k) :
    blockSum w F n = blockSum w' F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [blockSum, ih fun k hk => h k (by omega), blockOff_congr h (Nat.le_succ n)]

/-- A slice of the low `c` bits, inside them, is a slice of the number. -/
theorem slice_slice_of_le (x a b c : ℕ) (h : a + b ≤ c) : slice (slice x 0 c) a b = slice x a b := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < b
  · rw [testBit_slice _ _ _ _ hd, testBit_slice _ _ _ _ hd, testBit_slice _ _ _ _ (by omega),
      zero_add]
  · unfold slice; simp [Nat.testBit_mod_two_pow, hd]

/-- Each tree's block ends within the total depth. -/
theorem blockOff_add_le (p : ParamSet) {k : ℕ} (hk : k < p.tau) :
    blockOff p.depth k + p.depth k ≤ ∑ t ∈ range p.tau, p.depth t := by
  have : ∑ t ∈ range (k + 1), p.depth t ≤ ∑ t ∈ range p.tau, p.depth t :=
    sum_le_sum_of_subset (by intro y; simp only [mem_range]; omega)
  rw [sum_range_succ] at this; exact this

/-- The residue products of `ū = W_CRT u_low + u_hi · M_tree` and `Δ = W_CRT Δ'` are, block by
block, the products of the blocks of `u_low` and of `Δ'` modulo the tree moduli. -/
theorem treeVec_uBar (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true) (hshape : p.tableShapeHolds t = true)
    (U : ℕ → ℕ) (hU : ∀ k < p.tau, U k < 2 ^ p.depth k) (uHi D : ℕ)
    (hD : D < 2 ^ (p.lambda - p.wGrind)) :
    Crt.treeVec t.moduli (matMulTbl t.wCrt (blockSum p.depth U p.tau) t.lam ^^^
        Crt.pmul uHi t.mTree) (matMulTbl t.wCrt D t.lam) =
      blockSum p.depth (fun k => Crt.pmulmod (U k) (slice D (blockOff p.depth k) (p.depth k))
        t.moduli[k]!) p.tau := by
  have hms := tables_moduli_ne_zero htab
  obtain ⟨hlam, hnd⟩ := tables_dims htab
  simp only [ParamSet.tableShapeHolds, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hshape
  obtain ⟨⟨-, hsize⟩, hdeg⟩ := hshape
  have hne : ∀ k < p.tau, t.moduli[k]! ≠ 0 := fun k hk => hms _ (by
    rw [getElem!_pos t.moduli k (by omega)]; exact Array.getElem_mem _)
  have hoff : ∀ k ≤ p.tau, blockOff (fun k => Crt.pdeg t.moduli[k]!) k = blockOff p.depth k :=
    fun k hk => blockOff_congr (fun j hj => hdeg j hj) hk
  have hsum := sum_depth_tau p hp
  have hUlt : blockSum p.depth U p.tau < 2 ^ t.nDelta := by
    rw [hnd, ← hsum]; exact blockSum_lt hU
  rw [treeVec_blockSum hms, hsize, blockSum_congr_w (fun k hk => hdeg k hk)]
  apply blockSum_congr
  intro k hk
  have hkm : k < t.moduli.size := by omega
  have hres : ∀ x, Crt.pmod x t.moduli[k]! =
      slice (Crt.residues t.moduli x) (blockOff p.depth k) (p.depth k) := fun x => by
    rw [← slice_residues hms x hkm, hoff k hk.le, hdeg k hk]
  rw [Crt.pmod_xor, tables_mTree htab, pmod_pmul_mTree hms _ hkm, Nat.xor_zero, hres, hres,
    residues_matMulTbl_wCrt hcrt hUlt, residues_matMulTbl_wCrt hcrt (by rw [hnd]; exact hD),
    slice_blockSum hU hk]


/-- What `tableShapeHolds` gives: the gate count, the tree count and the moduli's degrees. -/
theorem shape_facts {p : ParamSet} {t : Crt.Tables} (hshape : p.tableShapeHolds t = true)
    (hms : ∀ m ∈ t.moduli, m ≠ 0) :
    t.f.size = p.nMult ∧ t.moduli.size = p.tau ∧
      ∀ k < p.tau, Crt.pdeg t.moduli[k]! = p.depth k ∧ t.moduli[k]! ≠ 0 := by
  simp only [ParamSet.tableShapeHolds, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hshape
  refine ⟨hshape.1.1, hshape.1.2, fun k hk => ⟨hshape.2 k hk, hms _ ?_⟩⟩
  rw [getElem!_pos t.moduli k (by omega)]; exact Array.getElem_mem _

/-- `maskLow` concatenates the trees' slices of the mask. -/
theorem maskLow_eq (p : ParamSet) (us : Array ℕ) (m : ℕ) :
    p.maskLow us m = blockSum p.depth (fun k => slice us[k]! (p.ell + m * p.depth 0) (p.depth k))
      p.tau := by
  unfold ParamSet.maskLow
  exact congrArg Prod.fst (blockSum_fold p.depth
    (fun k _ => slice us[k]! (p.ell + m * p.depth 0) (p.depth k)) p.tau
    (fun k _ _ => by unfold slice; exact Nat.mod_lt _ (by positivity)))

/-- The prover's masks `ū_m`. -/
theorem voleCommitG_uBar (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) {m : ℕ} (hm : m < nMaskCount) :
    (p.voleCommitG t hi bavc sv gv).uBar[m]! =
      matMulTbl t.wCrt (p.maskLow sv.1 m) p.lambda ^^^
        Crt.pmul (slice (bitsOf hi) (m * p.wGrind) p.wGrind) t.mTree := by
  unfold ParamSet.voleCommitG
  exact Assay.getElem!_map_range _ hm

/-- The prover's masks `v̄_m`. -/
theorem voleCommitG_vBar (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) {m : ℕ} (hm : m < nMaskCount) :
    (p.voleCommitG t hi bavc sv gv).vBar[m]! =
      matMulTbl t.wTree (p.treeResidues t (columnsOf sv.2 p.ellHat))[m]! p.lambda ^^^
        matMulTbl t.wGate (bitMask p.nMult fun e => bit gv[e]!.1 m) p.lambda := by
  unfold ParamSet.voleCommitG
  exact (Assay.getElem!_map_range (f := fun m => matMulTbl t.wTree
    (p.treeResidues t (columnsOf sv.2 p.ellHat))[m]! p.lambda ^^^ matMulTbl t.wGate
      ((Array.range nMaskCount).map fun m => bitMask p.nMult fun e => bit gv[e]!.1 m)[m]!
        p.lambda) hm).trans (by rw [Assay.getElem!_map_range _ hm])

/-- `bitMask n P` is below `2 ^ n`. -/
theorem bitMask_lt (n : ℕ) (P : ℕ → Bool) : bitMask n P < 2 ^ n := Crt.setBits_lt P n

/-- Bit `e` of `bitMask n P` is `P e` below `n`. -/
theorem testBit_bitMask (n : ℕ) (P : ℕ → Bool) (e : ℕ) :
    (bitMask n P).testBit e = (decide (e < n) && P e) := Assay.testBit_foldl_setBits P n e

/-- Block `m` of concatenated fixed-length encodings decodes to entry `m`. -/
theorem bitsOf_extract_foldl_bytesOf (M : Array ℕ) (nb : ℕ) (hM : ∀ x ∈ M, x < 2 ^ (8 * nb))
    {m : ℕ} (hm : m < M.size) :
    bitsOf ((M.foldl (fun acc x => acc ++ bytesOf x nb) ByteArray.empty).extract (m * nb)
      ((m + 1) * nb)) = M[m]! := by
  have hmap : ∀ (l : List ℕ) (e : ByteArray), l.foldl (fun acc x => acc ++ bytesOf x nb) e =
      (l.map fun x => bytesOf x nb).foldl (· ++ ·) e := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => intro e; simp [ih]
  rw [← Array.foldl_toList, hmap, Nat.mul_comm m, Nat.mul_comm (m + 1),
    Assay.Kat.Bytes.extract_foldl_append_block _ (fun b hb => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb; exact size_toLE x nb) m (by simpa using hm)]
  rw [List.getElem_map, Array.getElem_toList, getElem!_pos M m hm]
  exact ofLE_toLE (hM _ (Array.getElem_mem hm))

/-- The prover's `c_mult` block of mask `m`: `F ū_m` plus the gate hashes' differences. -/
theorem voleCommitG_cMult (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) {m : ℕ} (hm : m < nMaskCount) :
    bitsOf ((p.voleCommitG t hi bavc sv gv).cMult.extract (m * ((p.nMult + 7) / 8))
        ((m + 1) * ((p.nMult + 7) / 8))) =
      matMulTbl t.f (p.voleCommitG t hi bavc sv gv).uBar[m]! p.nMult ^^^
        bitMask p.nMult fun e => bit (gv[e]!.1 ^^^ gv[e]!.2) m := by
  have hlt : ∀ m x, matMulTbl t.f x p.nMult ^^^ bitMask p.nMult (fun e => bit (gv[e]!.1 ^^^ gv[e]!.2) m)
      < 2 ^ (8 * ((p.nMult + 7) / 8)) := fun m x =>
    lt_of_lt_of_le (Nat.xor_lt_two_pow (matMulTbl_lt _ _ _) (bitMask_lt _ _))
      (Nat.pow_le_pow_right (by omega) (by omega))
  rw [voleCommitG_uBar p t hi bavc sv gv hm]
  unfold ParamSet.voleCommitG
  refine (bitsOf_extract_foldl_bytesOf ((Array.range nMaskCount).map fun m =>
    matMulTbl t.f ((Array.range nMaskCount).map fun m =>
      matMulTbl t.wCrt (p.maskLow sv.1 m) p.lambda ^^^
        Crt.pmul (slice (bitsOf hi) (m * p.wGrind) p.wGrind) t.mTree)[m]! p.nMult ^^^
      bitMask p.nMult fun e => bit (gv[e]!.1 ^^^ gv[e]!.2) m) _ ?_ (by simpa using hm)).trans ?_
  · intro x hx
    obtain ⟨m', -, rfl⟩ := Array.mem_map.1 hx
    exact hlt m' _
  · rw [Assay.getElem!_map_range _ hm, Assay.getElem!_map_range _ hm]

/-- The witness is at least `λ` bits long. -/
theorem lambda_le_ell : ∀ p ∈ allParamSets, p.lambda ≤ p.ell := by decide

/-- The first `λ` bits of the verifier's row `r < λ - w_grind`: the prover's plus `u'` (the first
`λ` bits of `u`) where bit `r` of `chall_3` is set, given consistent corrections. -/
theorem slice_verifierRows_low (p : ParamSet) (hp : p ∈ allParamSets) (Q : Array ℕ)
    (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((sv).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (sv).1[0]!.testBit x)
    {r : ℕ} (hr : r < p.lambda - p.wGrind) :
    slice (Q)[r]! 0 p.lambda =
      slice (sv).2[r]! 0 p.lambda ^^^
        (if (bitsOf chall3).testBit r then p.uLam (sv) else 0) := by
  rw [← sum_depth_tau p hp] at hr
  obtain ⟨i, hi, d, hd, rfl⟩ := exists_block _ _ _ hr
  have hle := lambda_le_ell p hp
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < p.lambda
  · rw [Nat.testBit_xor, testBit_slice _ _ _ _ hx, testBit_slice _ _ _ _ hx, zero_add,
      hQ.testBit i hi d hd x,
      hcons i hi x (by omega)]
    split_ifs with hb
    · unfold ParamSet.uLam
      rw [testBit_slice _ _ _ _ hx, testBit_slice _ _ _ _ (by omega), zero_add, zero_add, hb]
      rfl
    · simp [hb]
  · have h0 : ∀ y, (slice y 0 p.lambda).testBit x = false := fun y => by
      unfold slice; rw [Nat.testBit_mod_two_pow]; simp [hx]
    rw [Nat.testBit_xor, h0, h0]
    split_ifs
    · unfold ParamSet.uLam; rw [h0]; rfl
    · simp

/-- The verifier's key of gate `e` (`gateLeft` of its rows) is the prover's left point `L_e`
plus `u'` where `γ_e = G_e · Δ'` is set. -/
theorem gateLeft_verifierRows (p : ParamSet) (hp : p ∈ allParamSets) (t : Crt.Tables)
    (Q : Array ℕ) (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((sv).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (sv).1[0]!.testBit x)
    (e : ℕ) :
    p.gateLeft t (Q) e =
      p.gateLeft t (sv).2 e ^^^
        (if Crt.parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) then
          p.uLam (sv) else 0) := by
  unfold ParamSet.gateLeft
  have hstep : ∀ (rows : Array ℕ) (acc r : ℕ), (if r < p.lambda - p.wGrind then
      acc ^^^ slice rows[r]! 0 p.lambda else acc) =
      acc ^^^ (if r < p.lambda - p.wGrind then slice rows[r]! 0 p.lambda else 0) :=
    fun rows acc r => by split_ifs <;> simp
  simp only [hstep]
  rw [List.foldl_ext _ (fun acc r => acc ^^^
      ((if r < p.lambda - p.wGrind then slice (sv).2[r]! 0 p.lambda else 0) ^^^
        (if (decide (r < p.lambda - p.wGrind) && (bitsOf chall3).testBit r) then
          p.uLam (sv) else 0))) 0
    (fun acc r _ => by
      by_cases hr : r < p.lambda - p.wGrind
      · rw [slice_verifierRows_low p hp Q sv chall3 c hQ hcons hr]
        simp [hr]
      · simp [hr])]
  rw [foldl_xor_split, foldl_xor_ite, Nat.and_comm, Crt.parity_and_eq_foldl]
  congr 3
  apply List.foldl_ext
  intro a r _
  unfold slice
  rw [Nat.testBit_mod_two_pow, Nat.shiftRight_zero]

/-- `recombine` is the sum of the tree and gate output matrices. -/
theorem recombine_eq_matMulTbl (t : Crt.Tables) (v g : ℕ) :
    t.recombine v g = matMulTbl t.wTree v t.lam ^^^ matMulTbl t.wGate g t.lam := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [t.testBit_recombine, Nat.testBit_xor, testBit_matMulTbl, testBit_matMulTbl]
  cases decide (r < t.lam) <;> cases Crt.parity (t.wTree[r]! &&& v) <;>
    cases Crt.parity (t.wGate[r]! &&& g) <;> rfl

/-- The verifier's masks `q̄_m` from its rows, the correction `c_mult` and its gate hashes. -/
theorem voleResponseG_qBar (p : ParamSet) (t : Crt.Tables) (chall3 : ByteArray)
    (qRowsRaw : Array ℕ) (cMult : ByteArray) (hk : Array ℕ) {m : ℕ} (hm : m < nMaskCount) :
    (p.voleResponseG t chall3 qRowsRaw cMult hk).2[m]! =
      matMulTbl t.wTree (p.treeResidues t (columnsOf qRowsRaw p.ellHat))[m]! p.lambda ^^^
        matMulTbl t.wGate (bitMask p.nMult fun e => bit hk[e]! m !=
          (Crt.parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) &&
            bit (bitsOf (cMult.extract (m * ((p.nMult + 7) / 8))
              ((m + 1) * ((p.nMult + 7) / 8)))) e)) p.lambda := by
  unfold ParamSet.voleResponseG
  refine (Assay.getElem!_map_range (f := fun m => matMulTbl t.wTree
    (p.treeResidues t (columnsOf qRowsRaw p.ellHat))[m]! p.lambda ^^^ matMulTbl t.wGate
      ((Array.range nMaskCount).map fun m => bitMask p.nMult fun e => bit hk[e]! m !=
        (Crt.parity (t.g[e]! &&& slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) &&
          bit ((Array.range nMaskCount).map fun m => bitsOf (cMult.extract
            (m * ((p.nMult + 7) / 8)) ((m + 1) * ((p.nMult + 7) / 8))))[m]! e))[m]! p.lambda)
    hm).trans ?_
  rw [Assay.getElem!_map_range _ hm]
  simp only [Assay.getElem!_map_range _ hm]

/-- `bit` of an exclusive or. -/
theorem bit_xor_bool (x y i : ℕ) : bit (x ^^^ y) i = (bit x i ^^ bit y i) := by
  simp only [bit_eq_testBit, Nat.testBit_xor]

/-- **The gates' masks**: the verifier's gate bits, from its keys' hashes and the received
`c_mult`, differ from the prover's by the gate mask of `ū` and `Δ'`, given the verifier's keys
are the prover's left points plus `γ_e · u'`. -/
theorem gates_xor_eq_gateMask (p : ParamSet) (t : Crt.Tables) (hf : t.f.size = p.nMult)
    (hash5 : ByteArray → ByteArray) (iv : ByteArray) (sv : Array ℕ × Array ℕ) (Q : Array ℕ)
    (γ : ℕ → Bool) (D u m : ℕ) (hγ : ∀ e, γ e = Crt.parity (t.g[e]! &&& D))
    (hL : ∀ e, p.gateLeft t Q e = p.gateLeft t sv.2 e ^^^ (if γ e then p.uLam sv else 0)) :
    (bitMask p.nMult fun e => bit (p.keyValues hash5 t iv Q)[e]! m != (γ e &&
        bit (matMulTbl t.f u p.nMult ^^^ bitMask p.nMult fun e =>
          bit ((p.gateValues hash5 t iv sv)[e]!.1 ^^^ (p.gateValues hash5 t iv sv)[e]!.2) m) e)) ^^^
      bitMask p.nMult (fun e => bit (p.gateValues hash5 t iv sv)[e]!.1 m) =
    t.gateMask u D := by
  apply Nat.eq_of_testBit_eq
  intro e
  rw [Nat.testBit_xor, testBit_bitMask, testBit_bitMask, t.testBit_gateMask, hf]
  by_cases he : e < p.nMult
  · have hkv : (p.keyValues hash5 t iv Q)[e]! = p.gateHashWith hash5 iv e (p.gateLeft t Q e) := by
      unfold ParamSet.keyValues; rw [Assay.getElem!_map_range _ he]
    have hgv : (p.gateValues hash5 t iv sv)[e]! = (p.gateHashWith hash5 iv e (p.gateLeft t sv.2 e),
        p.gateHashWith hash5 iv e (p.gateLeft t sv.2 e ^^^ p.uLam sv)) := by
      unfold ParamSet.gateValues
      rw [getElem!_pos _ e (by simpa using he)]; simp
    rw [hkv, hgv, hL, ← hγ, bit_xor_bool, bit_eq_testBit (matMulTbl _ _ _), testBit_matMulTbl,
      bit_eq_testBit (bitMask _ _), testBit_bitMask]
    simp only [he, decide_true, Bool.true_and, hgv, bit_xor_bool]
    cases γ e <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero] <;>
      cases bit (p.gateHashWith hash5 iv e (p.gateLeft t sv.2 e ^^^ p.uLam sv)) m <;>
      cases bit (p.gateHashWith hash5 iv e (p.gateLeft t sv.2 e)) m <;> simp
  · simp [he]

/-- **The masks' VOLE relation**: for an honest commitment and consistent corrections, the
verifier's mask `q̄_m` is the prover's `v̄_m` plus the table product of `ū_m` and `Δ'`. -/
theorem qBar_xor_vBar (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true) (hshape : p.tableShapeHolds t = true)
    (hash5 : ByteArray → ByteArray) (hi : ByteArray) (bavc : Bavc) (iv : ByteArray)
    (Q : Array ℕ) (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((sv).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (sv).1[0]!.testBit x)
    {m : ℕ} (hm : m < nMaskCount) :
    let com := p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)
    (p.voleResponseG t chall3 Q com.cMult (p.keyValues hash5 t iv Q)).2[m]! ^^^ com.vBar[m]! =
      t.mul com.uBar[m]! (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) := by
  intro com
  have hms := tables_moduli_ne_zero htab
  obtain ⟨hlam, hnd⟩ := tables_dims htab
  obtain ⟨hf, -, -⟩ := shape_facts hshape hms
  have hD : slice (bitsOf chall3) 0 (p.lambda - p.wGrind) < 2 ^ (p.lambda - p.wGrind) := by
    unfold slice; exact Nat.mod_lt _ (by positivity)
  have hrec : ∀ v g, matMulTbl t.wTree v p.lambda ^^^ matMulTbl t.wGate g p.lambda =
      t.recombine v g := fun v g => by rw [← hlam]; exact (recombine_eq_matMulTbl t v g).symm
  rw [voleResponseG_qBar p t chall3 Q com.cMult _ hm, voleCommitG_vBar p t hi bavc sv _ hm,
    voleCommitG_cMult p t hi bavc sv _ hm, t.mul_eq, Crt.Tables.combine_crtCols t (hnd ▸ hD),
    hrec, hrec, ← Crt.Tables.recombine_xor]
  congr 1
  · -- The trees: block by block, the verifier's residues minus the prover's are `u_k · Δ'_k`.
    rw [treeResidues_eq p hshape hms _ hm, treeResidues_eq p hshape hms _ hm, ← blockSum_xor,
      voleCommitG_uBar p t hi bavc sv _ hm, maskLow_eq]
    have htv := treeVec_uBar p hp htab hcrt hshape
      (fun k => slice sv.1[k]! (p.ell + m * p.depth 0) (p.depth k))
      (fun k _ => by unfold slice; exact Nat.mod_lt _ (by positivity))
      (slice (bitsOf hi) (m * p.wGrind) p.wGrind) _ hD
    rw [hlam] at htv
    rw [hlam, htv]
    refine blockSum_congr fun k hk => ?_
    rw [slice_slice_of_le _ _ _ _ (sum_depth_tau p hp ▸ blockOff_add_le p hk)]
    exact rtBlock_verifierRows p t Q sv chall3 c hk hQ hm
  · -- The gates: the verifier's keys are the prover's left points plus `γ_e · u'`.
    exact gates_xor_eq_gateMask p t hf hash5 iv sv Q _ _ _ m (fun _ => rfl)
      (gateLeft_verifierRows p hp t Q sv chall3 c hQ hcons)

/-- The degree of a nonzero number as a polynomial is `pdeg`. -/
theorem natDegree_toPoly {a : ℕ} (ha : a ≠ 0) : (toPoly a).natDegree = Crt.pdeg a := by
  have hne : toPoly a ≠ 0 := fun h => ha (toPoly_injective (by rw [h, toPoly_zero]))
  have h1 := (lt_two_pow_iff_degree_lt a (a.log2 + 1)).1 Nat.lt_log2_self
  have h2 : ¬ (toPoly a).degree < (a.log2 : WithBot ℕ) := fun h =>
    absurd ((lt_two_pow_iff_degree_lt a a.log2).2 h) (not_lt.2 (Nat.log2_self_le ha))
  rw [Polynomial.degree_eq_natDegree hne] at h1 h2
  unfold Crt.pdeg
  have h1' : (toPoly a).natDegree < a.log2 + 1 := by exact_mod_cast h1
  have h2' : ¬ (toPoly a).natDegree < a.log2 := fun h => h2 (by exact_mod_cast h)
  omega

/-- The tree product has degree `λ - w_grind`, at most. -/
theorem natDegree_mTree_le (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hshape : p.tableShapeHolds t = true) :
    (toPoly t.mTree).natDegree ≤ p.lambda - p.wGrind := by
  have hms := tables_moduli_ne_zero htab
  obtain ⟨-, hsize, hdeg⟩ := shape_facts hshape hms
  rw [tables_mTree htab, Crt.mTree, ← Array.foldl_toList, toPoly_foldl_pmul, toPoly_one, one_mul,
    toList_eq_map_range, hsize, List.map_map, ← sum_depth_tau p hp]
  exact natDegree_prod_range_le _ _ (fun k => by
    by_cases hk : k < p.tau
    · simp only [Function.comp_apply]
      rw [natDegree_toPoly (hdeg k hk).2, (hdeg k hk).1]
    · simp only [Function.comp_apply]; rw [getElem!_neg t.moduli k (by omega)]; simp [toPoly_zero]) _

/-- The prover's masks `ū_m` are below `2^λ`. -/
theorem uBar_lt (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hshape : p.tableShapeHolds t = true) (a uHi : ℕ)
    (huHi : uHi < 2 ^ p.wGrind) :
    matMulTbl t.wCrt a p.lambda ^^^ Crt.pmul uHi t.mTree < 2 ^ p.lambda := by
  refine Nat.xor_lt_two_pow (matMulTbl_lt _ _ _) ?_
  have hw : p.wGrind ≤ p.lambda := wGrind_le_lambda p hp
  rcases Nat.eq_zero_or_pos uHi with rfl | hpos
  · have h0 : Crt.pmul 0 t.mTree = 0 :=
      toPoly_injective (by rw [Crt.toPoly_pmul, toPoly_zero, zero_mul])
    rw [h0]; positivity
  rw [lt_two_pow_iff_degree_lt, Crt.toPoly_pmul]
  have hu : (toPoly uHi).natDegree < p.wGrind := by
    rw [natDegree_toPoly hpos.ne']; unfold Crt.pdeg
    exact (Nat.log2_lt hpos.ne').2 huHi
  have hm := natDegree_mTree_le p hp htab hshape
  have hmul := Polynomial.natDegree_mul_le (p := toPoly uHi) (q := toPoly t.mTree)
  refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
  exact_mod_cast (show (toPoly uHi * toPoly t.mTree).natDegree < p.lambda by omega)

/-- **The masks' VOLE correlation in `F_{2^λ}`**: `q̄_m = v̄_m + ū_m · Δ` with
`Δ = W_CRT · Δ'`, for an honest commitment, consistent corrections and tables passing their
checks. -/
theorem elem_qBar (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hcrt : t.crtLiftHolds = true)
    (hbasis : t.basisIdentityHolds (Crt.fieldModulus t.lam) = true)
    (hshape : p.tableShapeHolds t = true)
    (hash5 : ByteArray → ByteArray) (hi : ByteArray) (bavc : Bavc) (iv : ByteArray)
    (Q : Array ℕ) (sv : Array ℕ × Array ℕ) (chall3 c : ByteArray)
    (hQ : p.RowsCorrelated chall3 c Q sv)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((sv).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (sv).1[0]!.testBit x)
    {m : ℕ} (hm : m < nMaskCount) :
    let com := p.voleCommitG t hi bavc sv (p.gateValues hash5 t iv sv)
    p.field.elem (p.voleResponseG t chall3 Q com.cMult (p.keyValues hash5 t iv Q)).2[m]! =
      p.field.elem com.vBar[m]! + p.field.elem com.uBar[m]! *
        p.field.elem (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) := by
  intro com
  have h : (p.voleResponseG t chall3 Q com.cMult (p.keyValues hash5 t iv Q)).2[m]! ^^^
      com.vBar[m]! = t.mul com.uBar[m]! (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) :=
    qBar_xor_vBar p hp htab hcrt hshape hash5 hi bavc iv Q sv chall3 c hQ hcons hm
  have hq : (p.voleResponseG t chall3 Q com.cMult (p.keyValues hash5 t iv Q)).2[m]! =
      com.vBar[m]! ^^^ t.mul com.uBar[m]! (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) := by
    rw [← h, Nat.xor_comm com.vBar[m]!, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hu : com.uBar[m]! < 2 ^ p.lambda := by
    show (p.voleCommitG t hi bavc sv _).uBar[m]! < _
    rw [voleCommitG_uBar p t hi bavc sv _ hm]
    exact uBar_lt p hp htab hshape _ _ (by unfold slice; exact Nat.mod_lt _ (by positivity))
  rw [hq, Assay.BinaryField.elem_xor, elem_tables_mul hp htab hcrt hbasis hu
    (by unfold slice; exact Nat.mod_lt _ (by positivity))]

/-- The CRT lift of `Δ'` has degree below `λ - w_grind`: the columns of `W_CRT` do, by the
lift check. -/
theorem matMulTbl_wCrt_lt {t : Crt.Tables} (hcrt : t.crtLiftHolds = true) {d : ℕ}
    (hd : d < 2 ^ t.nDelta) : matMulTbl t.wCrt d t.lam < 2 ^ t.nDelta := by
  simp only [Crt.Tables.crtLiftHolds, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hcrt
  rw [← t.combine_crtCols hd]
  exact foldl_xor_lt_of_mem _ (fun i hi => (hcrt.2 i (Crt.lt_of_mem_bits hd hi)).1) (by positivity)

/-- So `Δ` read to `λ` bits or to `λ - w_grind` bits is the same number. -/
theorem matMulTbl_wCrt_lambda {p : ParamSet} {t : Crt.Tables} (htab : p.tables = some t)
    (hcrt : t.crtLiftHolds = true) {d : ℕ} (hd : d < 2 ^ (p.lambda - p.wGrind)) :
    matMulTbl t.wCrt d p.lambda = matMulTbl t.wCrt d (p.lambda - p.wGrind) := by
  obtain ⟨hlam, hnd⟩ := tables_dims htab
  have hlt := matMulTbl_wCrt_lt hcrt (hnd ▸ hd)
  rw [hlam, hnd] at hlt
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < p.lambda - p.wGrind
  · rw [testBit_matMulTbl, testBit_matMulTbl]
    simp [hc, show c < p.lambda by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (matMulTbl_lt _ _ _)
        (Nat.pow_le_pow_right (by omega) (by omega)))]

end FAEST
