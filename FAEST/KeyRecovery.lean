/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.IvCollision
public import FAEST.ByteUnforgeable

/-!
# An overlap in the key-free game reveals the key

In the domain game of the key-free signer, the signer derives its gate inputs fresh, and the only
link between the real key and the game is the encoding of a derived input under that key. If such
an encoding lies in the public cache, the game reveals the key: the public input and the derived
input agree outside their last `λ / 8` bytes, and the key is the difference there. The game itself
needs only the public key, so a solver can run it and search the revealed keys.

* `ParamSet.keyWitness`, `ParamSet.witnessKey_keyWitness`: a key as a witness of field elements,
  whose key is the key.
* `ParamSet.owfRelation_keyWitness`: the real key's witness solves the public key `x ‖ owf k x`.
* `ParamSet.keyFreeGame`, `ParamSet.revealedKeys`, `ParamSet.overlapSolver`: the game on a public
  key, the keys a final state reveals, and the solver that returns one the one-way function accepts.
* `ParamSet.prEvent_overlap_le_overlapSolver`: **the overlap event** has probability at most the
  overlap solver's key-recovery success.
-/

@[expose] public section

open Finset Assay Assay.RandomOracle OracleComp OracleSpec SecretEncoding
open scoped ENNReal

namespace FAEST
open Crt VCVio.Algorithms.Rijndael Assay.BinaryField

/-- Every byte is the sum of its bits times powers of two (checked by the kernel). -/
theorem byte_eq_sum_bits : ∀ b : UInt8,
    (∑ k : Fin 8, (b.toNat >>> (k : ℕ)) % 2 * 2 ^ (k : ℕ)).toUInt8 = b := by
  decide +kernel

/-- The witness of a key: the key's bits as field elements, then zeros. -/
noncomputable def ParamSet.keyWitness (p : ParamSet) (k : ByteArray) :
    Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus :=
  fun i => p.field.elem (bytesBits k.data)[i.1]!

/-- **The key of a key's witness is the key.** -/
theorem ParamSet.witnessKey_keyWitness {p : ParamSet} [Fact (Irreducible p.field.modulus)]
    (hp : p ∈ allParamSets) {k : ByteArray} (hk : k.size = p.lambda / 8) :
    p.witnessKey (p.keyWitness k ∘ Fin.castLE (by omega)) = k := by
  -- Each bit reads back, so each byte of the packed bits is the key's byte.
  have hle := lambda_le_ell p hp
  have hbit : ∀ i, p.bitOf (p.keyWitness k ∘ Fin.castLE (by omega)) i =
      if i < p.ell then (bytesBits k.data)[i]! else 0 := by
    intro i
    unfold ParamSet.bitOf
    by_cases hi : i < p.ell
    · have hb : (bytesBits k.data)[i]! ≤ 1 := by
        rw [getElem!_bytesBits_eq]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
      have h10 : (1 : AdjoinRoot p.field.modulus) ≠ 0 := one_ne_zero
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h | h
      · simp [hi, ParamSet.keyWitness, h, Assay.BinaryField.elem_zero]
      · simp [hi, ParamSet.keyWitness, h, Assay.BinaryField.elem_one]
    · simp [hi]
  cases k with | mk d => ?_
  simp only [ByteArray.size] at hk
  simp only [ParamSet.witnessKey, ParamSet.witnessBytes, ByteArray.mk.injEq]
  apply Array.ext
  · simp [packBits, hk]; omega
  · intro j hj _
    have hj' : j < p.lambda / 8 := by simp [packBits] at hj; exact hj.1
    simp only [Array.getElem_extract, packBits, Array.getElem_map, Array.getElem_range,
      Nat.zero_add]
    conv_rhs => rw [← byte_eq_sum_bits d[j]]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have h8 : 8 * j + (m : ℕ) < p.ell := by have := Nat.div_mul_le_self p.lambda 8; omega
    simp only [hbit, h8, ↓reduceIte]
    rw [getElem!_bytesBits_eq]
    congr 3
    · rw [show (8 * j + m) / 8 = j by omega]; simp [hk, hj', getElem!_pos]
    · omega

variable (p : ParamSet) (t : Crt.Tables) [Fact (Irreducible p.field.modulus)]

/-- **The real key's witness solves the public key**: for a public key `x ‖ owf k x`, the
witness of `k` meets the one-way function's relation. -/
theorem ParamSet.owfRelation_keyWitness (hp : p ∈ allParamSets) {key x : ByteArray}
    (hkey : key.size = p.lambda / 8) :
    p.owfRelation (x ++ owf p key x) (p.keyWitness key) = true := by
  -- The witness holds `key`; the public key's halves are `x` and `owf key x` when it is sized.
  simp only [ParamSet.owfRelation, decide_eq_true_eq, p.witnessKey_keyWitness hp hkey]
  intro hsize
  have ho := size_owf p hp key x hkey
  have hx : x.size = p.owfInputBytes := by
    simp only [ByteArray.size_append, ho, ParamSet.pkBytes] at hsize; omega
  have hin : p.pkIn (x ++ owf p key x) = x := by
    unfold ParamSet.pkIn; exact Assay.Kat.Bytes.extract_prefix_of_size _ _ hx
  have hout : p.pkOut (x ++ owf p key x) = owf p key x := by
    unfold ParamSet.pkOut ParamSet.pkBytes
    exact ByteArray.extract_append_eq_right hx.symm (by simp [hx, ho])
  rw [hin, hout]

/-- The key-free signer's game in the domain world, for a public key: the adversary, then the
judge; its output, the public cache and the derived inputs. -/
noncomputable def ParamSet.keyFreeGame (D : ℕ) (key0 : ByteArray)
    (main : ByteArray →
      OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
        (ByteArray × ByteArray)) (pk : ByteArray) :
    ProbComp (Bool × DomainState p.h5Spec p.H5In) :=
  (simulateQ (domainImpl p.h5Spec p.H5In H5Out)
    (worldRun (p.h5Spec.withDerivationsLift p.H5In H5Out)
      (fun msg c => p.keyFreeWorldSigner t D key0 pk msg c) (main pk)
      (p.h5Judge t pk))).run (∅, ∅)

/-- The keys that a final state of the key-free game reveals: keys of `λ` bits whose encoding of
some derived input lies in the public cache. A finite set, of at most one key per pair of a
derived input and a cached input with the same first `20` bytes. -/
def ParamSet.revealedKeys (z : Bool × DomainState p.h5Spec p.H5In) : Set ByteArray :=
  {k | k.size = p.lambda / 8 ∧ ∃ x ∈ z.2.2, (z.2.1 (p.keyEncoding.enc (bitsOf k) x)).isSome}

/-- **The overlap solver**: run the key-free game on the public key, then return a revealed key
that the one-way function accepts, if there is one. Choosing in the finite set of revealed keys
stands for the search through its candidates, each checked with one evaluation of the one-way
function. -/
noncomputable def ParamSet.overlapSolver (D : ℕ) (key0 : ByteArray)
    (main : ByteArray →
      OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
        (ByteArray × ByteArray)) (pk : ByteArray) :
    ProbComp (Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus) := do
  let z ← p.keyFreeGame t D key0 main pk
  pure (p.keyWitness
    (Classical.epsilon fun k => k ∈ p.revealedKeys z ∧ p.owfRelation pk (p.keyWitness k) = true))

/-- **An overlap in the key-free game reveals the key**: the probability that some derived input's
encoding under the real key lies in the public cache is at most the overlap solver's success at
recovering a key of the one-way function, for any relation generator with the same public keys. -/
theorem ParamSet.prEvent_overlap_le_overlapSolver (D : ℕ) (key0 : ByteArray)
    (gen : ProbComp (ByteArray × ByteArray))
    (hr : GenerableRelation ByteArray (Fin (p.ell + 6 + 4) → AdjoinRoot p.field.modulus)
      p.owfRelation)
    (hpk : Prod.fst <$> hr.gen = Prod.fst <$> gen)
    (hgen : ∀ keys ∈ support gen, keys.2.size = p.owfInputBytes + p.lambda / 8 ∧
      p.owfRelation keys.1
        (p.keyWitness (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))) = true)
    (main : ByteArray →
      OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
        (ByteArray × ByteArray)) :
    Pr{let keys ← gen
       let z ← p.keyFreeGame t D key0 main keys.1}[
        ∃ x ∈ z.2.2, (z.2.1 (p.keyEncoding.enc (p.skKey keys.2) x)).isSome] ≤
      Pr{let b ← hardRelationExperiment hr (p.overlapSolver t D key0 main)}[b = true] := by
  -- Strategy: per key pair, the real key is a revealed key that the one-way function accepts;
  -- the solver's success depends on the public key alone, which `gen` and `hr.gen` share.
  let _ : MeasurableSpace (ByteArray × ByteArray) := ⊤
  have hsolve : Pr{let b ← hardRelationExperiment hr (p.overlapSolver t D key0 main)}[b = true] =
      Pr{let pk ← Prod.fst <$> gen
         let w ← p.overlapSolver t D key0 main pk}[p.owfRelation pk w = true] := by
    rw [← hpk]
    simp only [hardRelationExperiment, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    rfl
  rw [hsolve]
  rw [bind_map_left]
  simp only [prEvent_bind_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_mono_ae ((evalDist.ae_of_forall_mem_support gen
    (· ∈ support gen) MeasurableSet.of_discrete fun _ h => h).mono fun keys hk => ?_)
  obtain ⟨hsize, hrel⟩ := hgen keys hk
  unfold ParamSet.overlapSolver
  rw [bind_pure_comp, prEvent_map]
  refine prEvent_mono _ _ _ fun z hz => ?_
  obtain ⟨x, hx, hc⟩ := hz
  have hmem : keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8) ∈
      p.revealedKeys z := ⟨by simp [hsize], x, hx, hc⟩
  exact (Classical.epsilon_spec
    (p := fun k => k ∈ p.revealedKeys z ∧ p.owfRelation keys.1 (p.keyWitness k) = true)
    ⟨_, hmem, hrel⟩).2

end FAEST
