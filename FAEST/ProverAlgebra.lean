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

scratch
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Polynomial

/-- The polynomial over `F₂[x] / (modulus)` whose coefficients are the entries of `a`. -/
noncomputable def Poly.toPolynomial (F : BinaryField) (a : Poly) : (AdjoinRoot F.modulus)[X] :=
  ∑ i ∈ Finset.range a.size, C (F.elem a[i]!) * X ^ i

theorem Poly.coeff_toPolynomial (F : BinaryField) (a : Poly) (k : ℕ) :
    (a.toPolynomial F).coeff k = F.elem (a.getD k 0) := by
  simp only [Poly.toPolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · simp [hk, getElem!_pos]
  · simp [BinaryField.elem_zero]

theorem Poly.toPolynomial_add (F : BinaryField) (a b : Poly) :
    (a.add b).toPolynomial F = a.toPolynomial F + b.toPolynomial F := by
  ext k
  simp only [coeff_add, Poly.coeff_toPolynomial, Poly.add]
  by_cases hk : k < max a.size b.size
  · simp [Array.getD, hk, BinaryField.elem_xor]
  · have ha : ¬ k < a.size := by omega
    have hb : ¬ k < b.size := by omega
    simp [Array.getD, hk, ha, hb, BinaryField.elem_zero]


theorem Poly.toPolynomial_scale {F : BinaryField} (hF : F.WellFormed) (c : ℕ) (a : Poly) :
    (Poly.scale F c a).toPolynomial F = C (F.elem c) * a.toPolynomial F := by
  ext k
  rw [coeff_C_mul, Poly.coeff_toPolynomial, Poly.coeff_toPolynomial, Poly.scale]
  by_cases hk : k < a.size
  · simp [Array.getD, hk, F.elem_mul hF]
  · simp [Array.getD, hk, BinaryField.elem_zero]

theorem Poly.getD_shift (k : ℕ) (a : Poly) (n : ℕ) :
    (Poly.shift k a).getD n 0 = if n < k then 0 else a.getD (n - k) 0 := by
  simp only [Poly.shift, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_replicate]
  split_ifs with h
  · simp [h]
  · rfl

theorem Poly.toPolynomial_shift (F : BinaryField) (k : ℕ) (a : Poly) :
    (Poly.shift k a).toPolynomial F = X ^ k * a.toPolynomial F := by
  ext n
  rw [coeff_X_pow_mul', Poly.coeff_toPolynomial, Poly.getD_shift]
  split_ifs with h1 h2 h2
  · omega
  · rw [BinaryField.elem_zero]
  · rw [Poly.coeff_toPolynomial]
  · omega


theorem Poly.toPolynomial_empty (F : BinaryField) : Poly.toPolynomial F #[] = 0 := by
  simp [Poly.toPolynomial]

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

theorem Poly.toPolynomial_modify (F : BinaryField) (out : Poly) {m : ℕ} (hm : m < out.size)
    (v : ℕ) :
    Poly.toPolynomial F (out.modify m (· ^^^ v)) = Poly.toPolynomial F out + C (F.elem v) * X ^ m := by
  ext n
  rw [coeff_add, Poly.coeff_toPolynomial, Poly.coeff_toPolynomial, Poly.getD_modify,
    coeff_C_mul_X_pow]
  by_cases hn : n = m
  · subst hn; simp [hm, BinaryField.elem_xor]
  · simp [hn]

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

theorem Poly.toPolynomial_replicate (F : BinaryField) (n : ℕ) :
    Poly.toPolynomial F (Array.replicate n 0) = 0 := by
  ext k
  rw [Poly.coeff_toPolynomial, coeff_zero]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> simp [BinaryField.elem_zero]

/-- `pure` in `Id` is the value. -/
theorem id_pure_eq {α : Type} (x : α) : (pure x : Id α) = x := rfl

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

theorem Poly.Top.add {F : BinaryField} {e : ℕ} {p q : Poly} {v w : ℕ} (hp : p.Top F e v)
    (hq : q.Top F e w) : (p.add q).Top F e (v ^^^ w) := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_add]; exact natDegree_add_le_of_degree_le hp.1 hq.1
  · rw [Poly.toPolynomial_add, coeff_add, hp.2, hq.2, BinaryField.elem_xor]

theorem Poly.Top.mul {F : BinaryField} (hF : F.WellFormed) {e f : ℕ} {p q : Poly} {v w : ℕ}
    (hp : p.Top F e v) (hq : q.Top F f w) : (Poly.mul F p q).Top F (e + f) (F.mul v w) := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_mul hF]; exact natDegree_mul_le_of_le hp.1 hq.1
  · rw [Poly.toPolynomial_mul hF, coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2,
      F.elem_mul hF]

theorem Poly.Top.scale {F : BinaryField} (hF : F.WellFormed) {e : ℕ} {p : Poly} {v : ℕ}
    (c : ℕ) (hp : p.Top F e v) : (Poly.scale F c p).Top F e (F.mul c v) := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_scale hF]; exact (natDegree_C_mul_le _ _).trans hp.1
  · rw [Poly.toPolynomial_scale hF, coeff_C_mul, hp.2, F.elem_mul hF]

theorem Poly.Top.shift {F : BinaryField} {e : ℕ} {p : Poly} {v : ℕ} (k : ℕ) (hp : p.Top F e v) :
    (Poly.shift k p).Top F (k + e) v := by
  refine ⟨?_, ?_⟩
  · rw [Poly.toPolynomial_shift]
    exact natDegree_mul_le_of_le (natDegree_X_pow_le k) hp.1
  · rw [Poly.toPolynomial_shift, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
      hp.2]

end FAEST
