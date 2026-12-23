/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.ByteSign
public import Assay.RandomOracle.Salt

/-!
# Fresh randomness hides `H3`

FAEST signing hashes `owf_key ‖ μ ‖ ρ` with `H3` for fresh randomness `ρ` of `λ/8` bytes. Assay's
fresh-salt hop (`Assay.RandomOracle.cmaExperiment_le_freshSaltSigner`) replaces `H3` in each
signature by a private random oracle, at the cost of the adversary hitting `… ‖ ρ` for a drawn `ρ`
or two signatures drawing the same `ρ`.

## Main statements

* `FAEST.ParamSet.byteSigAlg_sign_eq` — the scheme's signer is Assay's fresh-salt signer of
  `FAEST.ParamSet.saltedSign`.
* `FAEST.ParamSet.unforgeableAdvantage_le_freshSaltSigner` — the chosen-message advantage is at
  most that of the experiment whose signer has a private `H3`, plus
  `qH · 2N / 2^λ + C(N, 2) / 2^λ`.
-/

@[expose] public section

namespace FAEST

open OracleSpec OracleComp Assay.RandomOracle

variable (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)

/-- **Signing with `H3` taking the prefix alone**: the salted oracle of Assay's fresh-salt hop. -/
def ParamSet.saltedSign (_pk sk msg : ByteArray) : OracleComp (unifSpec + p.cmaSpec) ByteArray :=
  p.signBy hash5 t p.cmaQuery p.randQuery sk msg

/-- The scheme's signer draws `ρ` and appends it to every `H3` query. -/
theorem ParamSet.byteSigAlg_sign_eq (gen : ProbComp (ByteArray × ByteArray))
    (pk sk msg : ByteArray) :
    (p.byteSigAlg hash5 t gen).sign pk sk msg =
      (liftM ($ᵗ (Vector UInt8 (p.lambda / 8)) : ProbComp _) :
        OracleComp (unifSpec + p.cmaSpec) _) >>=
        fun v => fixedSaltSign (SaltCode.vector (p.lambda / 8)) (p.saltedSign hash5 t) v pk sk msg
            := by
  refine bind_congr fun v => ?_
  simp only [ParamSet.signQ, fixedSaltSign, ParamSet.saltedSign, simulateQ_signBy]
  rfl

/-- The verifier asks no `H3` query. -/
theorem ParamSet.isQueryBoundP_verifyCma (pk msg sig : ByteArray) :
    IsQueryBoundP (p.verifyCma hash5 t pk msg sig)
      (fun q => isSaltedPubQuery p.byteSpec p.RandValue q = true) 0 := by
  refine isQueryBoundP_simulateQ_zero _ fun q => ?_
  rcases q with n | q <;>
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h Bool.false_ne_true

/-- **Fresh randomness hides `H3`.** For an adversary making at most `N` signing queries and at
most `qH` queries to `H3`, the chosen-message advantage against the byte-level scheme is at most
the success of the chosen-message experiment whose signer hashes with a private random `H3`,
plus `qH · 2N / 256^(λ/8)` and `C(N, 2) / 256^(λ/8)`. -/
theorem ParamSet.unforgeableAdvantage_le_freshSaltSigner (gen : ProbComp (ByteArray × ByteArray))
    (adv : SignatureAlg.UnforgeableAdversary (p.byteSigAlg hash5 t gen)) {N qH : ℕ}
    (hbound : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSignQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) N)
    (hH3 : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSaltedCmaQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaSpec) adv ≤
      𝒟[cmaExperiment gen (p.verifyCma hash5 t) (freshSaltSigner (p.saltedSign hash5 t)) adv.main]
          {true} +
        qH * (2 * N / 256 ^ (p.lambda / 8)) + N.choose 2 / 256 ^ (p.lambda / 8) := by
  rw [unforgeableAdvantage_eq_cmaExperiment (p.byteSigAlg hash5 t gen) gen rfl adv]
  have h := cmaExperiment_le_freshSaltSigner (SaltCode.vector (p.lambda / 8)) gen (p.verifyCma
      hash5 t)
    (sign := (p.byteSigAlg hash5 t gen).sign) (p.byteSigAlg_sign_eq hash5 t gen) adv.main hbound hH3
    (p.isQueryBoundP_verifyCma hash5 t)
  have hc : (Fintype.card (Vector UInt8 (p.lambda / 8)) : ENNReal) = 256 ^ (p.lambda / 8) := by
    rw [Fintype.card_arrayVector, ← FinEnum.card_eq_fintypeCard]
    push_cast
    rfl
  rw [hc, add_zero] at h
  exact h

end FAEST
