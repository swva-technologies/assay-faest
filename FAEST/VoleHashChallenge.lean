/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.VoleHashModel
public import Assay.BinaryField.Bytes

/-!
# The VOLE hash keyed by challenge bytes

The VOLE hash reads its key from the challenge `chall_1`: `8 · (λ/8) + 8` bytes, the weights
`sd_0, …, sd_3` and the point `s_0` as field elements, then `s_1, s_2, s_3` and the 64-bit
`s_4`. Reading the first five elements is a bijection between byte strings and field elements,
so over uniform challenge bytes the hash catches nonzero vectors as Assay's polynomial-evaluation
hash does over uniform `(sd, s_0)`, for each value of the remaining bytes.

## Main results

* `FAEST.ParamSet.challengeKeyEquiv` — challenge bytes are `(sd, s_0)` in the field and the last
  `3 · (λ/8) + 8` bytes.
* `FAEST.voleHashKey_eq` — the key the hash reads is that decomposition.
* `FAEST.catchesNonzero_voleHashChallenge` — over uniform challenge bytes, a nonzero input is
  sent to zero by at most `(ℓ' - 1) · 2^(4λ) · |R| + 2^λ · |R|` of the `2^(5λ) · |R|` challenges,
  `R` the strings of the last bytes.
* `FAEST.restPoints_injective`, `FAEST.catchesNonzero_voleHashChallenge_points` — the points
  `s_1, …, s_4` are independent, so the share is about `(ℓ' - 1)^5 · 2^-(4λ+64) + 2^-4λ`
  (spec Lemma 4.6).
-/

@[expose] public section

namespace FAEST

open Assay

/-- `8 · (λ/8) = λ` for every parameter set. -/
theorem eight_mul_lambda_div {p : ParamSet} (hp : p ∈ allParamSets) : 8 *
    (p.lambda / 8) = p.lambda := by
  rcases lambda_cases p hp with h | h | h <;> rw [h]

/-- Field elements read from `λ/8` little-endian bytes: a bijection. -/
noncomputable def ParamSet.elemEquiv {p : ParamSet} (hp : p ∈ allParamSets) :
    {b : ByteArray // b.size = p.lambda / 8} ≃ AdjoinRoot p.field.modulus :=
  (byteStringEquivFin _).trans ((finCongr (by rw [eight_mul_lambda_div hp, field_bits])).trans
    (Equiv.ofBijective _ (p.field.elem_bijective (field_wellFormed hp))))

theorem ParamSet.elemEquiv_apply {p : ParamSet} (hp : p ∈ allParamSets)
    (b : {b : ByteArray // b.size = p.lambda / 8}) : p.elemEquiv hp b = p.field.elem (ofLE b.1) :=
  rfl

/-- The challenge `chall_1`: `8 · (λ/8) + 8` bytes. -/
abbrev ParamSet.Challenge (p : ParamSet) := {b : ByteArray // b.size = 8 * (p.lambda / 8) + 8}

/-- The challenge's last `3 · (λ/8) + 8` bytes, which give `s_1, …, s_4`. -/
abbrev ParamSet.ChallengeRest (p : ParamSet) :=
  {b : ByteArray // b.size = 3 * (p.lambda / 8) + 8}

/-- Bytes `[i · λ/8, (i + 1) · λ/8)` of the challenge, for `i < 5`. -/
def ParamSet.challengePiece (p : ParamSet) (c : p.Challenge) (i : Fin 5) :
    {b : ByteArray // b.size = p.lambda / 8} :=
  ⟨c.1.extract (i * (p.lambda / 8)) ((i + 1) * (p.lambda / 8)), by
    have := c.2; have := i.2; simp only [ByteArray.size_extract]
    rw [Nat.min_eq_left (by nlinarith)]; rw [Nat.succ_mul]; omega⟩

/-- The challenge's last `3 · (λ/8) + 8` bytes. -/
def ParamSet.challengeRest (p : ParamSet) (c : p.Challenge) : p.ChallengeRest :=
  ⟨c.1.extract (5 * (p.lambda / 8)) (8 * (p.lambda / 8) + 8), by
    have := c.2; simp only [ByteArray.size_extract]; omega⟩

/-- The key a challenge gives: `sd_0, …, sd_3` and `s_0` in the field, and the last bytes. -/
noncomputable def ParamSet.challengeKey {p : ParamSet} (hp : p ∈ allParamSets) (c : p.Challenge) :
    (Fin 4 → AdjoinRoot p.field.modulus) × AdjoinRoot p.field.modulus × p.ChallengeRest :=
  (fun r => p.elemEquiv hp (p.challengePiece c r.castSucc), p.elemEquiv hp (p.challengePiece c 4),
    p.challengeRest c)

/-- The points `s_1, …, s_4` read from the challenge's last bytes. -/
noncomputable def ParamSet.restPoints (p : ParamSet) (r : p.ChallengeRest) (j : Fin 4) :
    AdjoinRoot p.field.modulus :=
  p.field.elem (if (j : ℕ) < 3 then ofLE (r.1.extract (j * (p.lambda / 8)) ((j + 1) * (p.lambda / 8)))
    else ofLE (r.1.extract (3 * (p.lambda / 8)) (3 * (p.lambda / 8) + 8)))

/-- The points of the VOLE hash: `s_j` is element `4 + j` of the challenge for `j < 4`, and
`s_4` is its last eight bytes. -/
theorem voleHashPoints_getElem! (p : ParamSet) (sd : ByteArray) {j : ℕ} (hj : j ≤ 4) :
    (p.voleHashPoints sd)[j]! = if j < 4 then p.elemAt sd (4 + j)
      else bitsOf (sd.extract (8 * (p.lambda / 8)) (8 * (p.lambda / 8) + 8)) := by
  -- Read the pushed array.
  rw [getElem!_pos _ j (by simp [ParamSet.voleHashPoints]; omega)]
  simp only [ParamSet.voleHashPoints, Array.getElem_push, Array.size_map, Array.size_range,
    Array.getElem_map, Array.getElem_range]
  split_ifs <;> rfl

/-- The key the VOLE hash reads from a challenge is `challengeKey`, with the points read from the
last bytes by `restPoints`. -/
theorem voleHashKey_eq {p : ParamSet} (hp : p ∈ allParamSets) (c : p.Challenge) :
    p.voleHashKey c.1 = ((p.challengeKey hp c).1, (p.challengeKey hp c).2.1,
      p.restPoints (p.challengeKey hp c).2.2) := by
  -- Componentwise: each element is read from the same bytes.
  have hc := c.2
  refine Prod.ext (funext fun r => ?_) (Prod.ext ?_ (funext fun j => ?_))
  · simp [ParamSet.voleHashKey, ParamSet.challengeKey, ParamSet.elemEquiv_apply,
      ParamSet.challengePiece, ParamSet.elemAt, bitsOf]
  · simp only [ParamSet.voleHashKey, voleHashPoints_getElem! p c.1 (show 0 ≤ 4 by omega)]
    simp [ParamSet.challengeKey, ParamSet.elemEquiv_apply, ParamSet.challengePiece,
      ParamSet.elemAt, bitsOf]
  · simp only [ParamSet.voleHashKey, voleHashPoints_getElem! p c.1 (show (j : ℕ) + 1 ≤ 4 by omega)]
    fin_cases j <;>
      simp [ParamSet.challengeKey, ParamSet.challengeRest, ParamSet.restPoints, ParamSet.elemAt,
        bitsOf, ByteArray.extract_extract] <;>
      congr 3 <;> omega

/-- `λ/8` is positive. -/
theorem lambda_div_pos {p : ParamSet} (hp : p ∈ allParamSets) : 0 < p.lambda / 8 := by
  rcases lambda_cases p hp with h | h | h <;> rw [h] <;> norm_num

/-- Different challenges give different keys. -/
theorem challengeKey_injective {p : ParamSet} (hp : p ∈ allParamSets) :
    Function.Injective (p.challengeKey hp) := by
  -- Equal keys give equal pieces (the element reading is a bijection), and the pieces cover the
  -- challenge byte by byte.
  intro c c' h
  have hB := lambda_div_pos hp
  have hpiece : ∀ i : Fin 5, p.challengePiece c i = p.challengePiece c' i := by
    intro i
    apply (p.elemEquiv hp).injective
    rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
    · exact congrFun (congrArg Prod.fst h) r
    · exact congrArg (fun k => k.2.1) h
  have hrest : p.challengeRest c = p.challengeRest c' := congrArg (fun k => k.2.2) h
  apply Subtype.ext
  refine byteArray_ext_get! (by rw [c.2, c'.2]) fun k hk => ?_
  have hc := c.2
  have hc' := c'.2
  by_cases hk5 : k < 5 * (p.lambda / 8)
  · -- Byte `k` lies in piece `k / (λ/8)`.
    set i : Fin 5 := ⟨k / (p.lambda / 8), (Nat.div_lt_iff_lt_mul hB).mpr (by linarith)⟩
    have hik : i * (p.lambda / 8) + (k - i * (p.lambda / 8)) < (i + 1) * (p.lambda / 8) := by
      have := Nat.lt_div_mul_add (a := k) hB
      simp only [i]; rw [Nat.succ_mul]; have := Nat.div_mul_le_self k (p.lambda / 8); omega
    have h1 := byteArray_get!_extract c.1 hik
    have h2 := byteArray_get!_extract c'.1 hik
    have hle : i * (p.lambda / 8) ≤ k := Nat.div_mul_le_self k (p.lambda / 8)
    rw [Nat.add_sub_cancel' hle] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun b : {b : ByteArray // b.size = p.lambda / 8} => b.1.get! _) (hpiece i)
  · -- Byte `k` lies in the last bytes.
    have hik : 5 * (p.lambda / 8) + (k - 5 * (p.lambda / 8)) < 8 * (p.lambda / 8) + 8 := by
      omega
    have h1 := byteArray_get!_extract c.1 hik
    have h2 := byteArray_get!_extract c'.1 hik
    rw [Nat.add_sub_cancel' (by omega)] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun b : p.ChallengeRest => b.1.get! _) hrest

/-- The challenge decomposition is a bijection: the counts agree, `2^(8 (8 · λ/8 + 8))` on both
sides. -/
theorem challengeKey_bijective {p : ParamSet} (hp : p ∈ allParamSets) :
    Function.Bijective (p.challengeKey hp) := by
  -- Injective, between finite types of the same size.
  let : Fintype (AdjoinRoot p.field.modulus) := Fintype.ofEquiv _ (p.elemEquiv hp)
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨challengeKey_injective hp, ?_⟩
  have hF : Fintype.card (AdjoinRoot p.field.modulus) = 2 ^ (8 * (p.lambda / 8)) := by
    rw [Fintype.card_congr (p.elemEquiv hp).symm, card_byteString]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hF, card_byteString]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

/-- Challenge bytes are `(sd, s_0)` in the field and the last `3 · (λ/8) + 8` bytes. -/
noncomputable def ParamSet.challengeKeyEquiv {p : ParamSet} (hp : p ∈ allParamSets) :
    p.Challenge ≃ (Fin 4 → AdjoinRoot p.field.modulus) × AdjoinRoot p.field.modulus ×
      p.ChallengeRest :=
  Equiv.ofBijective _ (challengeKey_bijective hp)

/-- **The VOLE hash over uniform challenge bytes**: for `N + 4` inputs, a nonzero input vector
is sent to zero by at most `(N - 1) · 2^(4λ) · |R| + 2^λ · |R|` of the `2^(5λ) · |R|`
challenges, `|R| = 2^(8 (3 · λ/8 + 8))` the number of strings of the last bytes. -/
theorem catchesNonzero_voleHashChallenge {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] [DecidableEq (AdjoinRoot p.field.modulus)] (N : ℕ) :
    Vole.CatchesNonzero (AdjoinRoot p.field.modulus)
      (fun c : p.Challenge => Vole.polyHash (N := N) (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
        (p.voleHashKey c.1))
      ((N - 1) * 2 ^ (4 * p.lambda) * 2 ^ (8 * (3 * (p.lambda / 8) + 8)) +
        2 ^ p.lambda * 2 ^ (8 * (3 * (p.lambda / 8) + 8))) := by
  -- Rewrite the key with `voleHashKey_eq`, then compose Assay's bound with the bijection.
  let : Fintype (AdjoinRoot p.field.modulus) := Fintype.ofEquiv _ (p.elemEquiv hp)
  have hF : Fintype.card (AdjoinRoot p.field.modulus) = 2 ^ p.lambda := by
    rw [Fintype.card_congr (p.elemEquiv hp).symm, card_byteString, eight_mul_lambda_div hp]
  have h := Vole.catchesNonzero_comp_equiv (K := AdjoinRoot p.field.modulus)
    (Vole.catchesNonzero_polyHash (N := N) p.restPoints) (p.challengeKeyEquiv hp)
  rw [hF, card_byteString, ← pow_mul, mul_comm p.lambda 4] at h
  have hkey : (fun c : p.Challenge => Vole.polyHash (N := N)
      (fun q : Fin 4 → AdjoinRoot p.field.modulus => q) (p.voleHashKey c.1)) =
      fun c => Vole.polyHash (N := N) p.restPoints (p.challengeKeyEquiv hp c) := by
    funext c
    rw [voleHashKey_eq hp c]
    rfl
  rw [hkey]
  convert h using 2

/-- Byte strings of one length, at most `λ/8` bytes, read as the same field element are equal. -/
theorem elem_ofLE_injective {p : ParamSet} (hp : p ∈ allParamSets) {b b' : ByteArray}
    (hs : b.size = b'.size) (hb : b.size ≤ p.lambda / 8)
    (h : p.field.elem (ofLE b) = p.field.elem (ofLE b')) : b = b' := by
  -- Both values are below `2^λ`, where reading in the field is injective; then `toLE` inverts.
  have hlt : ∀ c : ByteArray, c.size ≤ p.lambda / 8 → ofLE c < 2 ^ p.field.bits := fun c hc =>
    (ofLE_lt c).trans_le (Nat.pow_le_pow_right (by norm_num) (by
      rw [field_bits, ← eight_mul_lambda_div hp]; omega))
  have := p.field.elem_inj (field_wellFormed hp) (hlt b hb) (hlt b' (hs ▸ hb)) h
  rw [← toLE_ofLE b, ← toLE_ofLE b', this, hs]

/-- `8 ≤ λ/8`: the last eight bytes fit in one field element. -/
theorem eight_le_lambda_div {p : ParamSet} (hp : p ∈ allParamSets) : 8 ≤ p.lambda / 8 := by
  rcases lambda_cases p hp with h | h | h <;> rw [h] <;> norm_num

/-- **The points are independent**: different last bytes give different points `s_1, …, s_4`. -/
theorem restPoints_injective {p : ParamSet} (hp : p ∈ allParamSets) :
    Function.Injective p.restPoints := by
  -- Each point determines its bytes (`elem_ofLE_injective`), and the four pieces cover the
  -- string byte by byte.
  intro r r' h
  have hB := lambda_div_pos hp
  have h8 := eight_le_lambda_div hp
  have hr := r.2
  have hr' := r'.2
  have hpiece : ∀ j : ℕ, j < 3 →
      r.1.extract (j * (p.lambda / 8)) ((j + 1) * (p.lambda / 8)) =
        r'.1.extract (j * (p.lambda / 8)) ((j + 1) * (p.lambda / 8)) := by
    intro j hj
    have hj' := congrFun h ⟨j, by omega⟩
    simp only [ParamSet.restPoints, hj, ↓reduceIte] at hj'
    refine elem_ofLE_injective hp (by simp [hr, hr']) ?_ hj'
    simp only [ByteArray.size_extract]; rw [Nat.succ_mul]; omega
  have hlast : r.1.extract (3 * (p.lambda / 8)) (3 * (p.lambda / 8) + 8) =
      r'.1.extract (3 * (p.lambda / 8)) (3 * (p.lambda / 8) + 8) := by
    have hj' := congrFun h 3
    simp only [ParamSet.restPoints] at hj'
    refine elem_ofLE_injective hp (by simp [hr, hr']) ?_ (by simpa using hj')
    simp only [ByteArray.size_extract]; omega
  apply Subtype.ext
  refine byteArray_ext_get! (by rw [hr, hr']) fun k hk => ?_
  by_cases hk3 : k < 3 * (p.lambda / 8)
  · -- Byte `k` lies in piece `k / (λ/8)`.
    set j := k / (p.lambda / 8)
    have hj : j < 3 := (Nat.div_lt_iff_lt_mul hB).mpr (by linarith)
    have hle : j * (p.lambda / 8) ≤ k := Nat.div_mul_le_self k (p.lambda / 8)
    have hik : j * (p.lambda / 8) + (k - j * (p.lambda / 8)) < (j + 1) * (p.lambda / 8) := by
      have hlt : k < j * (p.lambda / 8) + p.lambda / 8 := Nat.lt_div_mul_add hB
      rw [Nat.succ_mul]; omega
    have h1 := byteArray_get!_extract r.1 hik
    have h2 := byteArray_get!_extract r'.1 hik
    rw [Nat.add_sub_cancel' hle] at h1 h2
    rw [← h1, ← h2, hpiece j hj]
  · -- Byte `k` lies in the last eight bytes.
    have hik : 3 * (p.lambda / 8) + (k - 3 * (p.lambda / 8)) < 3 * (p.lambda / 8) + 8 := by
      omega
    have h1 := byteArray_get!_extract r.1 hik
    have h2 := byteArray_get!_extract r'.1 hik
    rw [Nat.add_sub_cancel' (by omega)] at h1 h2
    rw [← h1, ← h2, hlast]

/-- **The VOLE hash over uniform challenge bytes, with its points' randomness** (spec Lemma 4.6):
for `N + 4` inputs, a nonzero input vector is sent to zero by at most
`(N - 1) · 2^(4λ) · (N - 1)^4 + 2^λ · |R|` of the `2^(5λ) · |R|` challenges,
`|R| = 2^(8 (3 · λ/8 + 8))`: about a `(N - 1)^5 · 2^-(4λ + 64) + 2^-(4λ)` share. -/
theorem catchesNonzero_voleHashChallenge_points {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] [DecidableEq (AdjoinRoot p.field.modulus)] (N : ℕ) :
    Vole.CatchesNonzero (AdjoinRoot p.field.modulus)
      (fun c : p.Challenge => Vole.polyHash (N := N) (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
        (p.voleHashKey c.1))
      ((N - 1) * 2 ^ (4 * p.lambda) * (N - 1) ^ 4 +
        2 ^ p.lambda * 2 ^ (8 * (3 * (p.lambda / 8) + 8))) := by
  -- As `catchesNonzero_voleHashChallenge`, with Assay's bound for injective points.
  let : Fintype (AdjoinRoot p.field.modulus) := Fintype.ofEquiv _ (p.elemEquiv hp)
  have hF : Fintype.card (AdjoinRoot p.field.modulus) = 2 ^ p.lambda := by
    rw [Fintype.card_congr (p.elemEquiv hp).symm, card_byteString, eight_mul_lambda_div hp]
  have h := Vole.catchesNonzero_comp_equiv (K := AdjoinRoot p.field.modulus)
    (Vole.catchesNonzero_polyHash_of_injective (N := N) (restPoints_injective hp))
    (p.challengeKeyEquiv hp)
  rw [hF, card_byteString, ← pow_mul, mul_comm p.lambda 4] at h
  have hkey : (fun c : p.Challenge => Vole.polyHash (N := N)
      (fun q : Fin 4 → AdjoinRoot p.field.modulus => q) (p.voleHashKey c.1)) =
      fun c => Vole.polyHash (N := N) p.restPoints (p.challengeKeyEquiv hp c) := by
    funext c
    rw [voleHashKey_eq hp c]
    rfl
  rw [hkey]
  convert h using 2

end FAEST
