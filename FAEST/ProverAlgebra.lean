/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Prover
public import FAEST.FieldAlgebra

/-!
# The prover's polynomials

The prover represents polynomials in `Δ` as coefficient arrays (`Poly`). This file gives their
meaning as `Polynomial`s over the field (`Poly.toPolynomial`): addition, scaling, shifting and
multiplication commute with it, and `Poly.Top F e p v` (degree at most `e`, top coefficient the
embedded `v`) is closed under those operations. The conjugates of a byte and the products of the
S-box and MixColumns computations then have known top coefficients.
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Polynomial

/-- The polynomial over `F₂[x] / (modulus)` whose coefficients are the entries of `a`. -/
noncomputable def Poly.toPolynomial (F : BinaryField) (a : Poly) : (AdjoinRoot F.modulus)[X] :=
  ∑ i ∈ Finset.range a.size, C (F.elem a[i]!) * X ^ i

/-- Coefficient `k` of a coefficient array's polynomial is the embedded entry `k`. -/
theorem Poly.coeff_toPolynomial (F : BinaryField) (a : Poly) (k : ℕ) :
    (a.toPolynomial F).coeff k = F.elem (a.getD k 0) := by
  simp only [Poly.toPolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · simp [hk, getElem!_pos]
  · simp [BinaryField.elem_zero]

/-- `Poly.add` is addition of polynomials. -/
theorem Poly.toPolynomial_add (F : BinaryField) (a b : Poly) :
    (a.add b).toPolynomial F = a.toPolynomial F + b.toPolynomial F := by
  ext k
  simp only [coeff_add, Poly.coeff_toPolynomial, Poly.add]
  by_cases hk : k < max a.size b.size
  · simp [Array.getD, hk, BinaryField.elem_xor]
  · have ha : ¬ k < a.size := by omega
    have hb : ¬ k < b.size := by omega
    simp [Array.getD, hk, ha, hb, BinaryField.elem_zero]


/-- `Poly.scale` is multiplication by the embedded constant. -/
theorem Poly.toPolynomial_scale {F : BinaryField} (hF : F.WellFormed) (c : ℕ) (a : Poly) :
    (Poly.scale F c a).toPolynomial F = C (F.elem c) * a.toPolynomial F := by
  ext k
  rw [coeff_C_mul, Poly.coeff_toPolynomial, Poly.coeff_toPolynomial, Poly.scale]
  by_cases hk : k < a.size
  · simp [Array.getD, hk, F.elem_mul hF]
  · simp [Array.getD, hk, BinaryField.elem_zero]

/-- Entry `n` of a shifted array. -/
theorem Poly.getD_shift (k : ℕ) (a : Poly) (n : ℕ) :
    (Poly.shift k a).getD n 0 = if n < k then 0 else a.getD (n - k) 0 := by
  simp only [Poly.shift, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_replicate]
  split_ifs with h
  · simp [h]
  · rfl

/-- `Poly.shift k` is multiplication by `X ^ k`. -/
theorem Poly.toPolynomial_shift (F : BinaryField) (k : ℕ) (a : Poly) :
    (Poly.shift k a).toPolynomial F = X ^ k * a.toPolynomial F := by
  ext n
  rw [coeff_X_pow_mul', Poly.coeff_toPolynomial, Poly.getD_shift]
  split_ifs with h1 h2 h2
  · omega
  · rw [BinaryField.elem_zero]
  · rw [Poly.coeff_toPolynomial]
  · omega


/-- The empty array is the zero polynomial. -/
theorem Poly.toPolynomial_empty (F : BinaryField) : Poly.toPolynomial F #[] = 0 := by
  simp [Poly.toPolynomial]

/-- Entry `n` after XOR-ing `v` into entry `m`. -/
theorem Poly.getD_modify (out : Poly) (m v n : ℕ) :
    (out.modify m (· ^^^ v)).getD n 0 =
      if n = m ∧ m < out.size then out.getD n 0 ^^^ v else out.getD n 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : n < out.size
  · by_cases hm : m = n
    · subst hm; simp [h]
    · simp [hm, Ne.symm hm]
  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    omega

/-- XOR-ing `v` into entry `m` adds `v X^m`. -/
theorem Poly.toPolynomial_modify (F : BinaryField) (out : Poly) {m : ℕ} (hm : m < out.size)
    (v : ℕ) :
    Poly.toPolynomial F (out.modify m (· ^^^ v)) = Poly.toPolynomial F out + C (F.elem v) * X ^ m := by
  ext n
  rw [coeff_add, Poly.coeff_toPolynomial, Poly.coeff_toPolynomial, Poly.getD_modify,
    coeff_C_mul_X_pow]
  by_cases hn : n = m
  · subst hn; simp [hm, BinaryField.elem_xor]
  · simp [hn]

/-- The inner loop of `Poly.mul`: it adds `a_i b_j X^{i+j}` for each `j < n`. -/
theorem Poly.mul_inner (F : BinaryField) (a b : Poly) (i : ℕ) :
    ∀ (n : ℕ) (out : Poly), (∀ j < n, i + j < out.size) →
      ((List.range' 0 n).foldl (fun o j => o.modify (i + j) (· ^^^ F.mul a[i]! b[j]!)) out).size
          = out.size ∧
        Poly.toPolynomial F
          ((List.range' 0 n).foldl (fun o j => o.modify (i + j) (· ^^^ F.mul a[i]! b[j]!)) out) =
          Poly.toPolynomial F out + ∑ j ∈ Finset.range n, C (F.elem (F.mul a[i]! b[j]!)) * X ^ (i + j)
  | 0, out, _ => by simp
  | n + 1, out, h => by
    obtain ⟨hs, hp⟩ := Poly.mul_inner F a b i n out fun j hj => h j (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [hs], ?_⟩
    rw [Poly.toPolynomial_modify F _ (by simpa [hs] using h n (by omega)), hp,
      Finset.sum_range_succ, add_assoc]
    simp


/-- The outer loop of `Poly.mul`: after `m` rows it holds the product of the first `m`
coefficients of `a` with `b`. -/
theorem Poly.mul_outer (F : BinaryField) (a b : Poly) (hb : 0 < b.size) :
    ∀ (m : ℕ) (out : Poly), m ≤ a.size → out.size = a.size + b.size - 1 →
      ((List.range' 0 m).foldl (fun o i => (List.range' 0 b.size).foldl
          (fun o j => o.modify (i + j) (· ^^^ F.mul a[i]! b[j]!)) o) out).size = out.size ∧
        Poly.toPolynomial F ((List.range' 0 m).foldl (fun o i => (List.range' 0 b.size).foldl
          (fun o j => o.modify (i + j) (· ^^^ F.mul a[i]! b[j]!)) o) out) =
          Poly.toPolynomial F out + ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range b.size,
            C (F.elem (F.mul a[i]! b[j]!)) * X ^ (i + j)
  | 0, out, _, _ => by simp
  | m + 1, out, hm, hs => by
    obtain ⟨hs', hp⟩ := Poly.mul_outer F a b hb m out (by omega) hs
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hs'', hp'⟩ := Poly.mul_inner F a b (0 + 1 * m) b.size _
      (fun j hj => by rw [hs', hs]; omega)
    refine ⟨by rw [hs'', hs'], ?_⟩
    rw [hp', hp, Finset.sum_range_succ, add_assoc]
    simp

/-- An array of zeros is the zero polynomial. -/
theorem Poly.toPolynomial_replicate (F : BinaryField) (n : ℕ) :
    Poly.toPolynomial F (Array.replicate n 0) = 0 := by
  ext k
  rw [Poly.coeff_toPolynomial, coeff_zero]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> simp [BinaryField.elem_zero]

/-- `pure` in `Id` is the value. -/
theorem id_pure_eq {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- **`Poly.mul` is multiplication of polynomials.** -/
theorem Poly.toPolynomial_mul {F : BinaryField} (hF : F.WellFormed) (a b : Poly) :
    Poly.toPolynomial F (Poly.mul F a b) = Poly.toPolynomial F a * Poly.toPolynomial F b := by
  -- The double loop adds `a_i b_j X^(i+j)` to a zero array for every pair `(i, j)`.
  unfold Poly.mul
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, bind_pure, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [id_pure_eq]
  split_ifs with he
  · simp only [Bool.or_eq_true, Array.isEmpty_iff_size_eq_zero] at he
    rcases he with h | h <;> simp [Poly.toPolynomial, h]
  · simp only [Bool.or_eq_true, Array.isEmpty_iff_size_eq_zero, not_or] at he
    obtain ⟨-, hp⟩ := Poly.mul_outer F a b (Nat.pos_of_ne_zero he.2) a.size
      (Array.replicate (a.size + b.size - 1) 0) le_rfl (by simp)
    rw [hp, Poly.toPolynomial_replicate, zero_add, Poly.toPolynomial, Poly.toPolynomial,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [F.elem_mul hF, map_mul, pow_add]
    ring


/-- `p` has degree at most `e`, and its coefficient of degree `e` is `v`: the prover's
polynomial of a constraint term of degree `e` whose value on the witness is `v`. -/
def Poly.Top (F : BinaryField) (e : ℕ) (p : Poly) (v : ℕ) : Prop :=
  (Poly.toPolynomial F p).natDegree ≤ e ∧ (Poly.toPolynomial F p).coeff e = F.elem v

/-- `Poly.Top` is closed under addition, with the XOR of the top values. -/
theorem Poly.Top.add {F : BinaryField} {e : ℕ} {p q : Poly} {v w : ℕ} (hp : p.Top F e v)
    (hq : q.Top F e w) : (p.add q).Top F e (v ^^^ w) := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_add]; exact natDegree_add_le_of_degree_le hp.1 hq.1
  · rw [Poly.toPolynomial_add, coeff_add, hp.2, hq.2, BinaryField.elem_xor]

/-- `Poly.Top` is closed under multiplication, with the product of the top values and the sum of
the degrees. -/
theorem Poly.Top.mul {F : BinaryField} (hF : F.WellFormed) {e f : ℕ} {p q : Poly} {v w : ℕ}
    (hp : p.Top F e v) (hq : q.Top F f w) : (Poly.mul F p q).Top F (e + f) (F.mul v w) := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_mul hF]; exact natDegree_mul_le_of_le hp.1 hq.1
  · rw [Poly.toPolynomial_mul hF, coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2,
      F.elem_mul hF]

/-- `Poly.Top` is closed under scaling by a constant. -/
theorem Poly.Top.scale {F : BinaryField} (hF : F.WellFormed) {e : ℕ} {p : Poly} {v : ℕ}
    (c : ℕ) (hp : p.Top F e v) : (Poly.scale F c p).Top F e (F.mul c v) := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_scale hF]; exact (natDegree_C_mul_le _ _).trans hp.1
  · rw [Poly.toPolynomial_scale hF, coeff_C_mul, hp.2, F.elem_mul hF]

/-- `Poly.Top` is closed under shifting, which raises the degree. -/
theorem Poly.Top.shift {F : BinaryField} {e : ℕ} {p : Poly} {v : ℕ} (k : ℕ) (hp : p.Top F e v) :
    (Poly.shift k p).Top F (k + e) v := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_shift]
    exact natDegree_mul_le_of_le (natDegree_X_pow_le k) hp.1
  · rw [Poly.toPolynomial_shift, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
      hp.2]


/-- A pair `[t, v]` (tag and bit) has degree one and top value `v`. -/
theorem Poly.top_pair (F : BinaryField) (t v : ℕ) : Poly.Top F 1 #[t, v] v := by
  have h : Poly.toPolynomial F #[t, v] = C (F.elem t) + C (F.elem v) * X := by
    simp [Poly.toPolynomial, Finset.sum_range_succ]
  refine ⟨?_, ?_⟩
  · rw [h, add_comm]; exact natDegree_linear_le
  · rw [h]; simp [coeff_C]

/-- The values of the conjugates `x, x^2, …, x^{128}` of `v`. -/
def conjValue (F : BinaryField) (v : ℕ) (i : ℕ) : ℕ := (fun x => F.mul x x)^[i] v

/-- The loop of `conjugates`: each step squares the bits and records the next conjugate. -/
theorem conjugates_loop (ctx : ProverCtx) :
    ∀ (n : ℕ) (tags : Array ℕ) (v : ℕ) (out : Array Poly),
      (List.range' 0 n).foldl (fun (s : Array ℕ × ℕ × Array Poly) _ =>
          (sqBits s.1, ctx.F.mul s.2.1 s.2.1, s.2.2.push #[ctx.bc s.1, s.2.1])) (tags, v, out) =
        (sqBits^[n] tags, conjValue ctx.F v n,
          out ++ (Array.range n).map fun i => #[ctx.bc (sqBits^[i] tags), conjValue ctx.F v i])
  | 0, tags, v, out => by simp [conjValue]
  | n + 1, tags, v, out => by
    rw [List.range'_concat, List.foldl_append, conjugates_loop ctx n, List.foldl_cons,
      List.foldl_nil]
    simp only [Function.iterate_succ_apply', conjValue, Prod.mk.injEq, true_and]
    rw [Array.range_succ, Array.map_append, ← Array.append_assoc]
    simp


/-- The conjugates of byte `j`: entry `i` is the line with slope the value of `x^(2^i)`. -/
theorem conjugates_eq (ctx : ProverCtx) (w : Wires) (j : ℕ) :
    ctx.conjugates w j = (Array.range 8).map fun i =>
      #[ctx.bc (sqBits^[i] (w.tag.extract (8 * j) (8 * j + 8))),
        conjValue ctx.F (ctx.bc (w.val.extract (8 * j) (8 * j + 8))) i] := by
  unfold ProverCtx.conjugates
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [id_pure_eq]
  rw [conjugates_loop ctx 8]
  simp


/-- Conjugate `i` of a byte has degree one and top value the `i`-th conjugate of its embedding. -/
theorem top_conjugates (ctx : ProverCtx) (w : Wires) (j : ℕ) {i : ℕ} (hi : i < 8) :
    Poly.Top ctx.F 1 (ctx.conjugates w j)[i]!
      (conjValue ctx.F (ctx.bc (w.val.extract (8 * j) (8 * j + 8))) i) := by
  rw [conjugates_eq]
  have hs : i < ((Array.range 8).map fun i =>
      #[ctx.bc (sqBits^[i] (w.tag.extract (8 * j) (8 * j + 8))),
        conjValue ctx.F (ctx.bc (w.val.extract (8 * j) (8 * j + 8))) i]).size := by simpa using hi
  rw [getElem!_pos _ i hs, Array.getElem_map, Array.getElem_range]
  exact Poly.top_pair _ _ _


/-- Entry `k` of `(range n).map f` is `f k`. -/
theorem getElem!_map_range {α : Type} [Inhabited α] (f : ℕ → α) {n k : ℕ} (hk : k < n) :
    ((Array.range n).map f)[k]! = f k := by
  rw [getElem!_pos _ k (by simpa using hk), Array.getElem_map, Array.getElem_range]

/-- A constant has degree zero and top value itself. -/
theorem Poly.top_const (F : BinaryField) (c : ℕ) : Poly.Top F 0 #[c] c := by
  have h : Poly.toPolynomial F #[c] = C (F.elem c) := by simp [Poly.toPolynomial]
  exact ⟨by rw [h]; simp, by rw [h]; simp⟩

/-- The value of the reference's S-box polynomial on the conjugate values `y 0, …, y 7`. -/
def sboxValue (F : BinaryField) (c : Array ℕ) (y : ℕ → ℕ) : ℕ :=
  let p1 (k : ℕ) := F.mul (y (2 * k)) (y (2 * k + 1))
  let f1 (k : ℕ) := F.mul c[2 * k]! (y (2 * k + 1)) ^^^ F.mul c[2 * k + 1]! (y (2 * k))
  let p2 (k : ℕ) := F.mul (p1 (2 * k)) (p1 (2 * k + 1))
  let f2 (k : ℕ) := F.mul (f1 (2 * k)) (p1 (2 * k + 1)) ^^^ F.mul (f1 (2 * k + 1)) (p1 (2 * k))
  (F.mul (f2 0) (p2 1) ^^^ F.mul (f2 1) (p2 0)) ^^^ c[8]!

/-- The S-box polynomial has degree at most 7, with top coefficient the S-box value. -/
theorem top_sbox (ctx : ProverCtx) (hF : ctx.F.WellFormed) (w : Wires) (j : ℕ) :
    Poly.Top ctx.F 7 (ctx.sbox w j)
      (sboxValue ctx.F ctx.c (conjValue ctx.F (ctx.bc (w.val.extract (8 * j) (8 * j + 8))))) := by
  -- Degrees: conjugates 1, products of two 2, of four 4; `f₁` 1, `f₂` 3, the result 7.
  set yv := conjValue ctx.F (ctx.bc (w.val.extract (8 * j) (8 * j + 8)))
  have hy : ∀ i < 8, Poly.Top ctx.F 1 (ctx.conjugates w j)[i]! (yv i) :=
    fun i hi => top_conjugates ctx w j hi
  have hp1 : ∀ k < 4, Poly.Top ctx.F 2
      (Poly.mul ctx.F (ctx.conjugates w j)[2 * k]! (ctx.conjugates w j)[2 * k + 1]!)
      (ctx.F.mul (yv (2 * k)) (yv (2 * k + 1))) :=
    fun k hk => (hy _ (by omega)).mul hF (hy _ (by omega))
  have hf1 : ∀ k < 4, Poly.Top ctx.F 1
      ((Poly.scale ctx.F ctx.c[2 * k]! (ctx.conjugates w j)[2 * k + 1]!).add
        (Poly.scale ctx.F ctx.c[2 * k + 1]! (ctx.conjugates w j)[2 * k]!))
      (ctx.F.mul ctx.c[2 * k]! (yv (2 * k + 1)) ^^^ ctx.F.mul ctx.c[2 * k + 1]! (yv (2 * k))) :=
    fun k hk => ((hy _ (by omega)).scale hF _).add ((hy _ (by omega)).scale hF _)
  unfold ProverCtx.sbox sboxValue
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
    ((Poly.top_const _ _).shift 7)


/-- The value of the inverse S-box polynomial: the product of the conjugate values
`y 1, …, y 7`. -/
def invSboxValue (F : BinaryField) (y : ℕ → ℕ) : ℕ :=
  (List.range' 2 6).foldl (fun b i => F.mul b (y i)) (y 1)

/-- A fold of products of degree-one polynomials has the sum of the degrees and the product of the
top values. -/
theorem top_foldl_mul {F : BinaryField} (hF : F.WellFormed) (ys : ℕ → Poly) (yv : ℕ → ℕ)
    (hy : ∀ i, 1 ≤ i → i < 8 → Poly.Top F 1 (ys i) (yv i)) :
    ∀ (n : ℕ) (b : Poly) (bv e : ℕ), 2 + n ≤ 8 → Poly.Top F e b bv →
      Poly.Top F (e + n) ((List.range' 2 n).foldl (fun b i => Poly.mul F b (ys i)) b)
        ((List.range' 2 n).foldl (fun b i => F.mul b (yv i)) bv)
  | 0, b, bv, e, _, hb => by simpa using hb
  | n + 1, b, bv, e, hn, hb => by
    rw [List.range'_concat, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have := (top_foldl_mul hF ys yv hy n b bv e (by omega) hb).mul hF
      (hy (2 + 1 * n) (by omega) (by omega))
    simpa [Nat.add_assoc] using this

/-- The inverse S-box polynomial has degree at most 7, with top coefficient its value. -/
theorem top_invSbox (ctx : ProverCtx) (hF : ctx.F.WellFormed) (s : Wires) (j : ℕ) :
    Poly.Top ctx.F 7 (ctx.invSbox s j)
      (invSboxValue ctx.F (conjValue ctx.F (ctx.bc (s.val.extract (8 * j) (8 * j + 8))))) := by
  -- Six products onto the conjugate `x^2`, each raising the degree by one.
  unfold ProverCtx.invSbox invSboxValue
  exact top_foldl_mul hF (fun i => (ctx.conjugates s j)[i]!)
    (conjValue ctx.F (ctx.bc (s.val.extract (8 * j) (8 * j + 8))))
    (fun i _ hi => top_conjugates ctx s j hi) 6 _ _ 1 (by omega)
    (top_conjugates ctx s j (by omega))


/-- MixColumns on values: entry `i` of the output, with `b` the field's image of `x`. -/
def mixValue (F : BinaryField) (b : ℕ) (sv : ℕ → ℕ) (i : ℕ) : ℕ :=
  let c := 4 * (i / 4)
  let r := i % 4
  let a (k : ℕ) := sv (c + (r + k) % 4)
  let sum := (a 0 ^^^ a 1) ^^^ (a 2 ^^^ a 3)
  (a 0 ^^^ sum) ^^^ F.mul b (a 0 ^^^ a 1)

/-- MixColumns keeps the degree, and acts on the top coefficients as on values. -/
theorem top_mixColumns (ctx : ProverCtx) (hF : ctx.F.WellFormed) {st : Array Poly} {nst e : ℕ}
    {sv : ℕ → ℕ} (hst : ∀ i < 4 * nst, Poly.Top ctx.F e st[i]! (sv i)) {i : ℕ}
    (hi : i < 4 * nst) :
    Poly.Top ctx.F e (ctx.mixColumns st nst)[i]! (mixValue ctx.F ctx.pw[1]! sv i) := by
  -- Each output is a sum of inputs of the same column, and `β` times one.
  have ha : ∀ k, Poly.Top ctx.F e st[4 * (i / 4) + (i % 4 + k) % 4]!
      (sv (4 * (i / 4) + (i % 4 + k) % 4)) := fun k => hst _ (by omega)
  unfold ProverCtx.mixColumns mixValue
  rw [getElem!_map_range _ hi]
  exact ((ha 0).add (((ha 0).add (ha 1)).add ((ha 2).add (ha 3)))).add
    (((ha 0).add (ha 1)).scale hF _)

end FAEST
