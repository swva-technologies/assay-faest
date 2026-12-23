/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.LeafShift
public import FAEST.MaskPreimage

/-!
# Shifting the masks through the small VOLEs

Mask `m`'s low bits are the blocks `[ℓ + m · depth 0, ℓ + m · depth 0 + depth i)` of the
small VOLEs' `u_i`. Moving every `u_i` by `maskShift ρ i` moves mask `m`'s low bits by `ρ m`
(`maskLow_shift`), so with the masks' high bits moved by `η m` the mask `ū_m` moves by
`W_CRT · ρ m ⊕ η m · M_tree` (`voleCommitG_uBar_shift`). A common shift `L < 2 ^ ℓ` of the
first `ℓ` bits moves `u` by `L` (`voleCommitG_u_shift`) and leaves the corrections unchanged
(`voleCommitG_c_shift`).
-/

@[expose] public section

namespace FAEST

open Finset Assay


/-- `slice` is XOR-linear. -/
theorem slice_xor (a b off w : ℕ) : slice (a ^^^ b) off w = slice a off w ^^^ slice b off w := by
  apply Nat.eq_of_testBit_eq
  intro d
  unfold slice
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight]
  cases decide (d < w) <;> simp

/-- A number below `2 ^ bitBlockOff w n` is the concatenation of its blocks. -/
theorem bitBlocks_slice (w : ℕ → ℕ) (n x : ℕ) (hx : x < 2 ^ bitBlockOff w n) :
    bitBlocks w (fun k => slice x (bitBlockOff w k) (w k)) n = x := by
  -- Bit by bit: a bit below `bitBlockOff w n` lies in some block; above, both are zero.
  have hF : ∀ t < n, slice x (bitBlockOff w t) (w t) < 2 ^ w t := fun t _ => by
    unfold slice; exact Nat.mod_lt _ (by positivity)
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < bitBlockOff w n
  · obtain ⟨k, hk, d, hd, rfl⟩ := exists_block w n b hb
    rw [show ∑ t ∈ range k, w t = bitBlockOff w k from rfl, testBit_bitBlocks hF hk hd,
      testBit_slice _ _ _ _ hd, Nat.add_comm]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitBlocks_lt hF)
      (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- The shift of tree `i`'s `u_i` that moves each mask `m`'s low bits by `ρ m`: tree `i`'s
block of `ρ m` placed at bit `ℓ + m · depth 0`. -/
def ParamSet.maskShift (p : ParamSet) (ρ : ℕ → ℕ) (i : ℕ) : ℕ :=
  bitBlocks (fun _ => p.depth 0) (fun m => slice (ρ m) (bitBlockOff p.depth i) (p.depth i))
    nMaskCount <<< p.ell

/-- `maskShift` has no bits below `ℓ`. -/
theorem slice_maskShift_low (p : ParamSet) (ρ : ℕ → ℕ) (i : ℕ) :
    slice (p.maskShift ρ i) 0 p.ell = 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  unfold slice ParamSet.maskShift
  rw [Nat.testBit_mod_two_pow]
  by_cases hb : b < p.ell
  · simp [hb, Nat.testBit_shiftLeft]
  · simp [hb]

/-- Mask `m`'s block of `maskShift` in tree `i` is tree `i`'s block of `ρ m`. -/
theorem slice_maskShift (p : ParamSet) (ρ : ℕ → ℕ) (i : ℕ) {m : ℕ} (hm : m < nMaskCount) :
    slice (p.maskShift ρ i) (p.ell + m * p.depth 0) (p.depth i) =
      slice (ρ m) (bitBlockOff p.depth i) (p.depth i) := by
  have hF : ∀ t < nMaskCount, slice (ρ t) (bitBlockOff p.depth i) (p.depth i) < 2 ^ p.depth 0 :=
    fun t _ => lt_of_lt_of_le (by unfold slice; exact Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by omega) (depth_le_depth_zero p i))
  have hoff : bitBlockOff (fun _ => p.depth 0) m = m * p.depth 0 := by simp [bitBlockOff]
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < p.depth i
  · rw [testBit_slice _ _ _ _ hd, testBit_slice _ _ _ _ hd]
    unfold ParamSet.maskShift
    rw [Nat.testBit_shiftLeft]
    simp only [ge_iff_le, show p.ell ≤ p.ell + m * p.depth 0 + d by omega, decide_true,
      Bool.true_and, show p.ell + m * p.depth 0 + d - p.ell = bitBlockOff (fun _ => p.depth 0) m + d
        by rw [hoff]; omega]
    rw [testBit_bitBlocks hF hm (lt_of_lt_of_le hd (depth_le_depth_zero p i)),
      testBit_slice _ _ _ _ hd]
  · unfold slice
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hd]

/-- **Shifting the masks' low bits**: with every `u_i` moved by `maskShift ρ i` and by a value
`low i` below `2 ^ ℓ`, mask `m`'s low bits move by `ρ m`, and the first `ℓ` bits by `low i`. -/
theorem maskLow_shift (p : ParamSet) (us us' : Array ℕ) (ρ low : ℕ → ℕ)
    (hus : ∀ i < p.tau, us'[i]! = us[i]! ^^^ p.maskShift ρ i ^^^ low i)
    (hlow : ∀ i < p.tau, low i < 2 ^ p.ell) {m : ℕ} (hm : m < nMaskCount)
    (hρ : ρ m < 2 ^ bitBlockOff p.depth p.tau) :
    p.maskLow us' m = p.maskLow us m ^^^ ρ m := by
  -- Tree by tree the slices XOR; `low i` has no bits in the mask blocks.
  rw [maskLow_eq, maskLow_eq]
  conv_rhs => rw [← bitBlocks_slice p.depth p.tau (ρ m) hρ]
  rw [← bitBlocks_xor]
  refine bitBlocks_congr fun k hk => ?_
  rw [hus k hk, slice_xor, slice_xor, slice_maskShift p ρ k hm]
  have : slice (low k) (p.ell + m * p.depth 0) (p.depth k) = 0 := by
    unfold slice
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (hlow k hk)
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp
  rw [this, Nat.xor_zero]

/-- **Shifting the masks**: with every `u_i` moved by `maskShift ρ i` and by `low i < 2 ^ ℓ`,
and the high bits of mask `m` moved by `η m`, mask `ū_m` moves by `W_CRT · ρ m ⊕ η m · M_tree`. -/
theorem voleCommitG_uBar_shift (p : ParamSet) (t : Crt.Tables) (hi hi' : ByteArray)
    (bavc bavc' : Bavc) (sv sv' : Array ℕ × Array ℕ) (gv gv' : Array (ℕ × ℕ)) (ρ low η : ℕ → ℕ)
    (hus : ∀ i < p.tau, sv'.1[i]! = sv.1[i]! ^^^ p.maskShift ρ i ^^^ low i)
    (hlow : ∀ i < p.tau, low i < 2 ^ p.ell)
    (hhi : ∀ m < nMaskCount, slice (bitsOf hi') (m * p.wGrind) p.wGrind =
      slice (bitsOf hi) (m * p.wGrind) p.wGrind ^^^ η m)
    {m : ℕ} (hm : m < nMaskCount) (hρ : ρ m < 2 ^ bitBlockOff p.depth p.tau) :
    (p.voleCommitG t hi' bavc' sv' gv').uBar[m]! =
      (p.voleCommitG t hi bavc sv gv).uBar[m]! ^^^
        (matMulTbl t.wCrt (ρ m) p.lambda ^^^ Crt.pmul (η m) t.mTree) := by
  rw [voleCommitG_uBar _ _ _ _ _ _ hm, voleCommitG_uBar _ _ _ _ _ _ hm,
    maskLow_shift p sv.1 sv'.1 ρ low hus hlow hm hρ, hhi m hm, matMulTbl_xor, Crt.pmul_xor_left]
  ac_rfl

/-- The first `ℓ` bits of `u_0` move by `low 0`. -/
theorem voleCommitG_u_shift (p : ParamSet) (t : Crt.Tables) (hi hi' : ByteArray)
    (bavc bavc' : Bavc) (sv sv' : Array ℕ × Array ℕ) (gv gv' : Array (ℕ × ℕ)) (ρ low : ℕ → ℕ)
    (h0 : sv'.1[0]! = sv.1[0]! ^^^ p.maskShift ρ 0 ^^^ low 0) (hlow : low 0 < 2 ^ p.ell) :
    (p.voleCommitG t hi' bavc' sv' gv').u = (p.voleCommitG t hi bavc sv gv).u ^^^ low 0 := by
  rw [voleCommitG_u, voleCommitG_u, h0, slice_xor, slice_xor, slice_maskShift_low, Nat.xor_zero]
  congr 1
  unfold slice
  simp [Nat.mod_eq_of_lt hlow]

/-- The first `ℓ` bits of a shifted `u_i`: moved by `low i`. -/
theorem slice_shift_low (p : ParamSet) (x : ℕ) (ρ : ℕ → ℕ) (i L : ℕ) (hL : L < 2 ^ p.ell) :
    slice (x ^^^ p.maskShift ρ i ^^^ L) 0 p.ell = slice x 0 p.ell ^^^ L := by
  rw [slice_xor, slice_xor, slice_maskShift_low, Nat.xor_zero]
  congr 1
  unfold slice
  simp [Nat.mod_eq_of_lt hL]

/-- **The corrections are unchanged** when every `u_i` moves by `maskShift ρ i` and the same
`L < 2 ^ ℓ`. -/
theorem voleCommitG_c_shift (p : ParamSet) (t : Crt.Tables) (hi hi' : ByteArray)
    (bavc bavc' : Bavc) (sv sv' : Array ℕ × Array ℕ) (gv gv' : Array (ℕ × ℕ)) (ρ : ℕ → ℕ)
    (L : ℕ) (hus : ∀ i < p.tau, sv'.1[i]! = sv.1[i]! ^^^ p.maskShift ρ i ^^^ L)
    (hL : L < 2 ^ p.ell) (h0 : 0 < p.tau) :
    (p.voleCommitG t hi' bavc' sv' gv').c = (p.voleCommitG t hi bavc sv gv).c := by
  -- Each correction `u_0 ⊕ u_i` on the first `ℓ` bits: the two `L`s cancel.
  rw [voleCommitG_c, voleCommitG_c]
  refine List.foldl_ext _ _ _ fun c i hi => ?_
  have hi' : i < p.tau := by have := List.mem_range'.1 hi; omega
  rw [hus 0 h0, hus i hi', slice_shift_low p _ ρ 0 L hL, slice_shift_low p _ ρ i L hL]
  congr 2
  rw [Nat.xor_comm (slice sv.1[i]! 0 p.ell) L, ← Nat.xor_assoc, Nat.xor_assoc _ L L, Nat.xor_self,
    Nat.xor_zero]

end FAEST
