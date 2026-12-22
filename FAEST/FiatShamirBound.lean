/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.QuickSilverCheck
public import Assay.MultiRound.ResponseVole

/-!
# FAEST's Fiat–Shamir bound

`Assay.MultiRound.responseGames` is the VOLE-in-the-head proof on a committed response (the
opening a binding commitment can be made to at each key; for FAEST, Lemma 10.19 in the
random-oracle model, `FAEST.prEvent_bindingBreak_le`), with a hash family, batching vectors
and QuickSilver masks as parameters. FAEST supplies all three: its VOLE hash keyed by
`chall_1` catches nonzero vectors (`catchesNonzero_voleHashChallenge_points`), its ZK hash
keyed by `chall_2` batches by `zkBatch` (`batchesNonzero_zkBatch`, `elem_proveOwf`), and its
six masks are `ParamSet.maskRows` (`elem_maskCoefficients`). `prEvent_nmaExperiment_faest_le` is then
Assay's EUF-NMA bound for these, for any constraints `f` of degree at most seven and any
injective key map `ι`, and `responseError_faest` gives the three round errors:
`|X|³ n₀ / 2^(8λ+64)` (about `|X|³ · 2^-4λ`), `2^-λ + n (n - 1) / 2^(λ+64)` for `n`
constraints (`batchesNonzero_zkBatch_exceptions`, counting both of the ZK hash's points), and
`7 / |X|`.

The constraints are a parameter: that FAEST's verifier evaluates the one-way function's
constraint polynomials at the keys is the circuit's part (milestone F5.2); its key map, the
lift `Δ = W_CRT · Δ'` on the grinding-valid challenges, is injective by `deltaKey_injective`
(`FAEST/CrtLift.lean`). The bound is on the protocol; composing it with the binding bound and
the byte-level signatures is not done here.

## Main definitions

* `FAEST.ParamSet.voleHashFamily` — the VOLE hash family over `chall_1`.
* `FAEST.ParamSet.voleHashExceptions`, `FAEST.ParamSet.zkBatchExceptions` — the keys each
  family lets through.

## Main results

* `FAEST.prEvent_nmaExperiment_faest_le` — EUF-NMA of FAEST's proof in the random-oracle model.
* `FAEST.responseError_faest` — its round-by-round errors.
-/

@[expose] public section

namespace FAEST

open Assay Assay.MultiRound OracleComp RoundByRound
open scoped ENNReal

/-- The VOLE hash family over the challenges `chall_1`, on `N` values and four masks. -/
noncomputable def ParamSet.voleHashFamily (p : ParamSet) [Fact (Irreducible p.field.modulus)]
    (N : ℕ) : p.Challenge → Fin 4 → Fin (N + 4) → AdjoinRoot p.field.modulus :=
  fun c => Vole.polyHash (N := N) (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
    (p.voleHashKey c.1)

/-- The keys of the VOLE hash that a nonzero vector can go to zero under. -/
def ParamSet.voleHashExceptions (p : ParamSet) (N : ℕ) : ℕ :=
  (N - 1) * 2 ^ (4 * p.lambda) * (N - 1) ^ 4 + 2 ^ p.lambda * 2 ^ (8 * (3 * (p.lambda / 8) + 8))

/-- The challenges `chall_2` that cancel a nonzero vector of `n` constraint values. -/
def ParamSet.zkBatchExceptions (p : ParamSet) (n : ℕ) : ℕ :=
  2 ^ (2 * p.lambda) * 2 ^ 64 + n * (n - 1) * 2 ^ (2 * p.lambda)

/-- The challenges `chall_1` are `2^(8λ+64)` byte strings. -/
theorem card_challenge {p : ParamSet} (hp : p ∈ allParamSets) :
    Fintype.card p.Challenge = 2 ^ (8 * p.lambda + 64) := by
  rw [card_byteString, Nat.mul_add, eight_mul_lambda_div hp]

/-- The challenges `chall_2` are `2^(3λ+64)` byte strings. -/
theorem card_challengeRest {p : ParamSet} (hp : p ∈ allParamSets) :
    Fintype.card p.ChallengeRest = 2 ^ (3 * p.lambda + 64) := by
  rw [card_byteString, Nat.mul_add, ← mul_assoc, mul_comm 8 3, mul_assoc,
    eight_mul_lambda_div hp]

/-- The ZK hash's second point reads its eight bytes injectively. -/
theorem zkPoint_injective {p : ParamSet} (hp : p ∈ allParamSets) : Function.Injective p.zkPoint :=
  fun b b' h => Subtype.ext (elem_ofLE_injective hp (by rw [b.2, b'.2])
    (by rw [b.2]; exact eight_le_lambda_div hp) h)

/-- **The ZK hash's batching cancels few constraint vectors, counting both points**: a nonzero
vector of `n` coefficients is cancelled by at most `2^(2λ+64) + n (n - 1) 2^(2λ)` of the
`2^(3λ+64)` challenges `chall_2`, about a `2^-λ` share. -/
theorem batchesNonzero_zkBatch_exceptions {p : ParamSet} (hp : p ∈ allParamSets)
    [Fact (Irreducible p.field.modulus)] (n : ℕ) :
    Vole.BatchesNonzero (p.zkBatch n) (p.zkBatchExceptions n) := by
  -- The key map is injective into `F³ × T`, where Assay counts with an injective `ιT`.
  classical
  let : Fintype (AdjoinRoot p.field.modulus) := Fintype.ofEquiv _ (p.elemEquiv hp)
  intro v hv
  have h := Vole.batchesNonzero_twoPointBatch_of_injective (c := n) (zkPoint_injective hp) v hv
  have hF : Fintype.card (AdjoinRoot p.field.modulus) = 2 ^ p.lambda := by
    rw [Fintype.card_congr (p.elemEquiv hp).symm, card_byteString, eight_mul_lambda_div hp]
  rw [hF, card_byteString, ← pow_mul, mul_comm p.lambda 2] at h
  refine le_trans (Finset.card_le_card_of_injOn p.zkKey ?_ (zkKey_injective hp).injOn) h
  intro r hr
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
  exact hr

/-- **The round-by-round errors of FAEST's proof**: `|X|³ n₀ / 2^(8λ+64)` for the VOLE hash
(about `|X|³ · 2^-4λ`), `2^-λ + n (n - 1) / 2^(λ+64)` for the ZK hash's batching of `n`
constraints, and `7 / |X|` for QuickSilver. -/
theorem responseError_faest {p : ParamSet} {X : Type} [Fintype X] (hp : p ∈ allParamSets)
    (n N : ℕ) :
    responseError X p.Challenge p.ChallengeRest (p.voleHashExceptions N) (p.zkBatchExceptions n) 7
        0 = ((Fintype.card X ^ 3 * p.voleHashExceptions N : ℕ) : ℝ≥0∞) /
          2 ^ (8 * p.lambda + 64) ∧
    responseError X p.Challenge p.ChallengeRest (p.voleHashExceptions N) (p.zkBatchExceptions n) 7
        1 = 1 / 2 ^ p.lambda + ((n * (n - 1) : ℕ) : ℝ≥0∞) / 2 ^ (p.lambda + 64) ∧
    responseError X p.Challenge p.ChallengeRest (p.voleHashExceptions N) (p.zkBatchExceptions n) 7
        2 = 7 / (Fintype.card X : ℝ≥0∞) := by
  -- The challenge spaces' sizes; for round one, cancel `2^(2λ+64)`.
  refine ⟨?_, ?_, ?_⟩
  · simp only [responseError, card_challenge hp]
    norm_cast
  · simp only [responseError, card_challengeRest hp, ParamSet.zkBatchExceptions]
    have h2 : (2 : ℝ≥0∞) ^ (2 * p.lambda) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2' : (2 : ℝ≥0∞) ^ (2 * p.lambda) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have h64 : (2 : ℝ≥0∞) ^ (2 * p.lambda + 64) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h64' : (2 : ℝ≥0∞) ^ (2 * p.lambda + 64) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    push_cast
    rw [ENNReal.add_div]
    congr 1
    · rw [show (2 : ℝ≥0∞) ^ (2 * p.lambda) * 18446744073709551616 =
          1 * 2 ^ (2 * p.lambda + 64) by rw [one_mul, pow_add]; norm_num,
        show (2 : ℝ≥0∞) ^ (3 * p.lambda + 64) = 2 ^ p.lambda * 2 ^ (2 * p.lambda + 64) by
          rw [← pow_add]; ring_nf]
      exact ENNReal.mul_div_mul_right _ _ h64 h64'
    · rw [show (2 : ℝ≥0∞) ^ (3 * p.lambda + 64) = 2 ^ (p.lambda + 64) * 2 ^ (2 * p.lambda) by
        rw [← pow_add]; ring_nf]
      exact ENNReal.mul_div_mul_right _ _ h2 h2'
  · simp only [responseError]
    norm_cast

variable {p : ParamSet} [Fact (Irreducible p.field.modulus)]
  [Fintype (AdjoinRoot p.field.modulus)]
  [SampleableType p.Challenge] [SampleableType p.ChallengeRest]
  {N n : ℕ} {S X : Type} [Fintype X] [SampleableType X]

/-- **EUF-NMA of FAEST's proof, in the random-oracle model.** FAEST's VOLE hash (keyed by
`chall_1`), its ZK hash's batching (keyed by `chall_2`) and QuickSilver at degree seven with six
masks, on a committed response over `N + 4` keys and any constraints `f` of degree at most
seven: forgery without signing queries by a forger making at most `q` random-oracle queries is
at most the success of the named key-recovery solver plus `(q + 3)` times the largest
round-by-round error. -/
theorem prEvent_nmaExperiment_faest_le (hp : p ∈ allParamSets)
    (f : S → Fin n → MvPolynomial (Fin (N + 4)) (AdjoinRoot p.field.modulus))
    (mask : S → Fin (7 - 1) → Fin (N + 4) → AdjoinRoot p.field.modulus)
    (ι : X → AdjoinRoot p.field.modulus)
    [DecidableEq (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).FSQuery]
    [∀ context message, Decidable
      ((responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).rejects context message)]
    (hf : ∀ s j, (f s j).totalDegree ≤ 7) (hι : Function.Injective ι)
    {PK M : Type} {r : PK → (Fin (N + 4) → AdjoinRoot p.field.modulus) → Bool}
    (hr : GenerableRelation PK (Fin (N + 4) → AdjoinRoot p.field.modulus) r)
    (statement : PK → M → S)
    (hrel : ∀ pk message w, Vole.Satisfies (K := AdjoinRoot p.field.modulus)
      (f (statement pk message)) w → r pk w = true)
    (forger : PK → OracleComp
      (unifSpec + (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).fsSpec)
      (M × (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← nmaExperiment (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι)
        hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι) r
            statement forger)}[b = true] +
        ((q + 3 : ℕ) : ℝ≥0∞) * ⨆ round, responseError X p.Challenge p.ChallengeRest
          (p.voleHashExceptions N) (p.zkBatchExceptions n) 7 round :=
  by
  have hh : Vole.CatchesNonzero (AdjoinRoot p.field.modulus) (p.voleHashFamily N)
      (p.voleHashExceptions N) := catchesNonzero_voleHashChallenge_points hp N
  have hb : Vole.BatchesNonzero (p.zkBatch n) (p.zkBatchExceptions n) :=
    batchesNonzero_zkBatch_exceptions hp n
  exact prEvent_nmaExperiment_response_le _ _ f mask ι hh hb hf hι hr statement hrel forger hq


end FAEST
