/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.VoleModel

/-!
# The verifier's VOLE is the response the leaf seeds commit to

The verifier rebuilds the leaf seeds from the opening (`bavcReconstruct`) and then computes its
rows and masks from those seeds (`voleResponse`). Its small VOLEs never read the hidden leaf's
seed (`convertToVole` with `bot`), so the rows and masks at a challenge depend only on the seeds
off the hidden leaves that the challenge names. So a full list of leaf seeds commits to one
response per challenge: whenever the opening yields those seeds off the hidden leaves, the
verifier's rows and masks are that response. This is the deterministic half of the spec's
extractable binding (Lemma 10.19); the other half, that an accepted opening yields the
extracted seeds, is about the hashes.

## Main results

* `FAEST.convertToVole_bot_congr` — the verifier's small VOLE ignores the first seed.
* `FAEST.verifierRows_congr` — the verifier's rows depend only on the seeds off the hidden
  leaves.
* `FAEST.voleResponse_congr` — so do its lifted rows and masks.
* `FAEST.voleReconstructWith_eq_some`, `FAEST.voleReconstruct_eq_some` — the reconstruction
  (with any hashes, or SHAKE) is the opening's commitment and the response of the opening's
  seeds; with the extracted seeds off the hidden leaves, the extracted seeds' response.
-/

@[expose] public section

namespace FAEST

open Finset Assay

/-- The verifier's small VOLE (`bot`) ignores the first seed. -/
theorem convertToVole_bot_congr (p : ParamSet) (iv : ByteArray) {sd sd' : Array ByteArray}
    (i : ℕ) (hs : sd.size = sd'.size) (h : ∀ j, 0 < j → j < sd.size → sd[j]! = sd'[j]!) :
    p.convertToVole iv sd i true = p.convertToVole iv sd' i true := by
  -- The expanded leaf strings agree: entry `0` is zero for both.
  rw [convertToVole_eq, convertToVole_eq]
  have hr : ((Array.range sd.size).map fun j => if (true && j = 0) then 0
      else bitsOf (p.prg sd[j]! iv (i ^^^ 2 ^ 31) ((p.ellHat + 7) / 8))) =
      ((Array.range sd'.size).map fun j => if (true && j = 0) then 0
      else bitsOf (p.prg sd'[j]! iv (i ^^^ 2 ^ 31) ((p.ellHat + 7) / 8))) := by
    rw [← hs]
    refine Array.ext (by simp) fun j hj _ => ?_
    simp only [Array.size_map, Array.size_range] at hj
    simp only [Array.getElem_map, Array.getElem_range, Bool.true_and]
    by_cases h0 : j = 0
    · simp [h0]
    · simp [h0, h j (Nat.pos_of_ne_zero h0) hj]
  simp only [hr]

/-- One tree: the verifier's rows depend only on the seeds off the hidden leaf. -/
theorem treeRows_congr (p : ParamSet) (iv : ByteArray) {seeds seeds' : Array ByteArray}
    (hidden : Array ℕ) (c : ByteArray) (i : ℕ) (hδ : hidden[i]! < 2 ^ p.depth i)
    (h : ∀ x < 2 ^ p.depth i, x ≠ hidden[i]! →
      seeds[p.leafOffset i + x]! = seeds'[p.leafOffset i + x]!) :
    treeRows p iv seeds hidden c i = treeRows p iv seeds' hidden c i := by
  -- Leaf `x` of the relabelled tree is leaf `x ⊕ δ`, which is not `δ` for `x ≠ 0`.
  have hconv : p.convertToVole iv ((Array.range (p.width i)).map fun x =>
        seeds[p.leafOffset i + (x ^^^ hidden[i]!)]!) i true =
      p.convertToVole iv ((Array.range (p.width i)).map fun x =>
        seeds'[p.leafOffset i + (x ^^^ hidden[i]!)]!) i true := by
    refine convertToVole_bot_congr p iv i (by simp) fun j hj0 hj => ?_
    simp only [Array.size_map, Array.size_range, ParamSet.width] at hj
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_range, ParamSet.width, hj, ↓reduceIte, Option.map_some, Option.getD_some]
    simp only [← Array.getElem!_eq_getD, ← Array.getD_eq_getD_getElem?]
    refine h _ (Nat.xor_lt_two_pow hj hδ) fun he => ?_
    have := congrArg (· ^^^ hidden[i]!) he
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    omega
  unfold treeRows
  rw [hconv]

/-- All trees: the verifier's rows depend only on the seeds off the hidden leaves. -/
theorem verifierRows_congr (p : ParamSet) (iv : ByteArray) {seeds seeds' : Array ByteArray}
    (hidden : Array ℕ) (c : ByteArray) (hδ : ∀ i < p.tau, hidden[i]! < 2 ^ p.depth i)
    (h : ∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ hidden[i]! →
      seeds[p.leafOffset i + x]! = seeds'[p.leafOffset i + x]!) :
    p.verifierRows iv seeds hidden c = p.verifierRows iv seeds' hidden c := by
  -- Tree by tree.
  rw [verifierRows_eq, verifierRows_eq]
  refine List.foldl_ext _ _ _ fun acc i hi => ?_
  rw [List.mem_range] at hi
  rw [treeRows_congr p iv hidden c i (hδ i hi) (h i hi)]

/-- The verifier's lifted rows and masks at `chall_3` depend only on the seeds off the hidden
leaves that `chall_3` names. -/
theorem voleResponse_congr (p : ParamSet) (hash5 : ByteArray → ByteArray) (t : Crt.Tables)
    (iv chall3 : ByteArray)
    {seeds seeds' : Array ByteArray} (c cMult : ByteArray)
    (h : ∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      seeds[p.leafOffset i + x]! = seeds'[p.leafOffset i + x]!) :
    p.voleResponse hash5 t iv chall3 seeds c cMult =
      p.voleResponse hash5 t iv chall3 seeds' c cMult := by
  -- The seeds enter only through the rows.
  have hv := verifierRows_congr p iv _ c (fun i hi => decodeChallenge_lt p chall3 i hi) h
  simp only [ParamSet.voleResponse, hv]

/-- **The reconstruction is a committed response**: the verifier's VOLE at `chall_3`, with any
hashes, is the opening's commitment, `Δ = W_CRT · Δ'` and the response `voleResponse` of any
seeds that agree with the opening's off the hidden leaves. -/
theorem voleReconstructWith_eq_some {p : ParamSet} {hash0 hash1 hash5 : ByteArray → ByteArray}
    {t : Crt.Tables} {iv chall3 decom c cMult : ByteArray} {r : VoleReconstruction}
    (hr : p.voleReconstructWith hash0 hash1 hash5 t iv chall3 decom c cMult = some r) :
    ∃ seeds, p.bavcReconstructWith hash0 hash1 decom (p.decodeChallenge chall3) iv =
        some (r.h, seeds) ∧
      r.delta = matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda ∧
      ∀ seeds' : Array ByteArray,
        (∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
          seeds[p.leafOffset i + x]! = seeds'[p.leafOffset i + x]!) →
        (r.qRows, r.qBar) = p.voleResponse hash5 t iv chall3 seeds' c cMult := by
  -- Unfold the `Option.map`, then `voleResponse_congr`.
  unfold ParamSet.voleReconstructWith at hr
  obtain ⟨⟨h, seeds⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact ⟨seeds, hb, rfl, fun seeds' hs => by rw [← voleResponse_congr p hash5 t iv chall3 c cMult
      hs]⟩

/-- **The reconstruction is a committed response**: the verifier's VOLE at `chall_3` is the
opening's commitment, `Δ = W_CRT · Δ'` and the response `voleResponse` of any seeds that agree
with the opening's off the hidden leaves. -/
theorem voleReconstruct_eq_some {p : ParamSet} {t : Crt.Tables}
    {iv chall3 decom c cMult : ByteArray} {r : VoleReconstruction}
    (hr : p.voleReconstruct t iv chall3 decom c cMult = some r) :
    ∃ seeds, p.bavcReconstruct decom (p.decodeChallenge chall3) iv = some (r.h, seeds) ∧
      r.delta = matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda ∧
      ∀ seeds' : Array ByteArray,
        (∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
          seeds[p.leafOffset i + x]! = seeds'[p.leafOffset i + x]!) →
        (r.qRows, r.qBar) = p.voleResponse (p.shakeHash 5) t iv chall3 seeds' c cMult :=
  voleReconstructWith_eq_some hr

end FAEST
