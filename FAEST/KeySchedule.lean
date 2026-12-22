/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.OwfCircuit
public import FAEST.SymbolicCircuit

/-!
# The key schedule's constraints

FAEST-λ's witness carries the AES key and, for every S-box word of the key schedule (every
`IWD_INC/32`-th word from `N_k`), the inverse-affine images of that word's S-box outputs. This file
reads the key schedule's constraints (`expkeyConstraints`) on bytes:

* `val_keyexpForward`, `val_keyexpBackward`: the wire computations `keyexpForward` and
  `keyexpBackward` on bytes (`keyForwardBytes`, `keyBackwardBytes`);
* `expkeyConstraints_holds_iff`: the constraints hold exactly when each S-box witness byte is the
  inverse-affine image of `S` of the key byte it reads;
* `keySchedule_iff`: that happens exactly when the witness's S-box words are those of the AES key
  schedule of the witness's key (`witnessSchedule`), and then `keyForwardBytes` is that schedule.
-/

@[expose] public section

namespace FAEST

open Assay Assay.BinaryField Polynomial VCVio.Algorithms.Rijndael

/-! ## Byte encodings without size conditions -/

/-- An `if` whose condition holds is its first branch. -/
theorem ite_pos_eq {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- An `if` whose condition fails is its second branch. -/
theorem ite_neg_eq {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- Bit `i` of the bits of `B` is bit `i % 8` of byte `i / 8`, with no bound on `i` (both sides
are `0` past the end). -/
theorem getElem!_bytesBits_eq (B : Array UInt8) (i : ℕ) :
    (bytesBits B)[i]! = (B[i / 8]!.toNat >>> (i % 8)) % 2 := by
  by_cases hi : i < 8 * B.size
  · exact getElem!_bytesBits B hi
  · rw [getElem!_neg _ i (by simp [size_bytesBits]; omega), getElem!_neg B (i / 8) (by omega)]
    show (0 : ℕ) = (0 : UInt8).toNat >>> (i % 8) % 2
    simp

/-- The bits of a byte range are the range of bits from eight times its offset. -/
theorem extract_bytesBits_eq (B : Array UInt8) (o n : ℕ) :
    (bytesBits B).extract (8 * o) (8 * o + 8 * n) = bytesBits (B.extract o (o + n)) := by
  apply getElem!_eq_of_ext (by simp [size_bytesBits]; omega)
  intro i hi
  simp only [Array.size_extract, size_bytesBits] at hi
  rw [getElem!_extract_eq, getElem!_bytesBits_eq, getElem!_bytesBits_eq,
    getElem!_extract_eq]
  simp only [show 8 * o + i < 8 * o + 8 * n by omega, show o + i / 8 < o + n by omega,
    ↓reduceIte, show (8 * o + i) / 8 = o + i / 8 by omega, show (8 * o + i) % 8 = i % 8 by omega]

/-- Wires that carry the bits of `A`, restricted to whole bytes, carry the bits of those bytes of
`A`. -/
theorem val_extract_eq {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) (o n : ℕ) :
    (a.extract (8 * o) (8 * n)).val = bytesBits (A.extract o (o + n)) := by
  simp only [Wires.extract, ha]; exact extract_bytesBits_eq A o n

/-- The XOR of wires carrying the bits of `A` and `B` carries the bits of `xorBytes A B`. -/
theorem val_xor_eq {a b : Wires} {A B : Array UInt8} (ha : a.val = bytesBits A)
    (hb : b.val = bytesBits B) : (a.xor b).val = bytesBits (xorBytes A B) := by
  apply getElem!_eq_of_ext (by simp [Wires.xor, ha, size_bytesBits, xorBytes])
  intro i hi
  have hi : i < 8 * A.size := by simpa [Wires.xor, ha, size_bytesBits] using hi
  simp only [Wires.xor, ha, hb]
  rw [getElem!_map_range _ (by simpa [size_bytesBits] using hi), getElem!_bytesBits_eq,
    getElem!_bytesBits_eq, getElem!_bytesBits_eq, xorBytes, getElem!_map_range _ (by omega),
    UInt8.toNat_xor, bit_xor]

/-- The bits of a concatenation are the concatenation of the bits. -/
theorem bytesBits_append (A B : Array UInt8) : bytesBits (A ++ B) = bytesBits A ++ bytesBits B := by
  apply getElem!_eq_of_ext (by simp [size_bytesBits]; omega)
  intro i hi
  simp only [size_bytesBits, Array.size_append] at hi
  rw [getElem!_append_eq, getElem!_bytesBits_eq, getElem!_bytesBits_eq, getElem!_bytesBits_eq,
    getElem!_append_eq, size_bytesBits]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · simp only [show (i - 8 * A.size) / 8 = i / 8 - A.size by omega,
      show (i - 8 * A.size) % 8 = i % 8 by omega]

/-- Appended wires carry the bits of the appended bytes. -/
theorem val_append {a b : Wires} {A B : Array UInt8} (ha : a.val = bytesBits A)
    (hb : b.val = bytesBits B) : (a.append b).val = bytesBits (A ++ B) := by
  rw [bytesBits_append, ← ha, ← hb]; rfl

/-- `val_extract_eq` with the bit offset and length given as eight times byte counts. -/
theorem val_extract_of {a : Wires} {A : Array UInt8} (ha : a.val = bytesBits A) {o' n' : ℕ}
    (o n : ℕ) (ho : o' = 8 * o) (hn : n' = 8 * n) :
    (a.extract o' n').val = bytesBits (A.extract o (o + n)) := by
  subst ho hn; exact val_extract_eq ha o n

/-! ## The key schedule's words on bytes -/

namespace ParamSet

variable (p : ParamSet)

/-- `keyexpBackward` on bytes: the S-box inputs of the key schedule through the inverse affine
map. -/
def keyBackwardBytes (X K : Array UInt8) : Array UInt8 := Id.run do
  let mut out : Array UInt8 := #[]
  let mut iwd := 0
  for j in [0:p.ske] do
    let mut xt := xorBytes (X.extract j (j + 1)) (K.extract (iwd + j % 4) (iwd + j % 4 + 1))
    if j % p.rconEvery = 0 then xt := xorBytes xt #[rconByte (j / p.rconEvery)]
    out := out ++ xt.map invAffineByte
    if j % 4 = 3 then iwd := iwd + p.iwdInc / 8
  return out

/-- `keyexpForward` on bytes: the witness's key, then each word that leaves an S-box taken from
the witness bytes `D`, and every other word the XOR of words `j - N_k` and `j - 1`. -/
def keyForwardBytes (D : Array UInt8) : Array UInt8 := Id.run do
  let nk := p.nk
  let mut y := D.extract 0 (0 + p.lambda / 8)
  let mut iwd := p.lambda / 8
  for j in [nk:4 * (p.rounds + 1)] do
    if j % nk = 0 || (nk > 6 && j % nk = 4) then
      y := y ++ D.extract iwd (iwd + 4)
      iwd := iwd + 4
    else
      y := y ++ xorBytes (y.extract (4 * (j - nk)) (4 * (j - nk) + 4))
        (y.extract (4 * (j - 1)) (4 * (j - 1) + 4))
  return y

/-- Every parameter set's `λ` is a whole number of bytes. -/
theorem lambda_eq : ∀ p ∈ allParamSets, p.lambda = 8 * (p.lambda / 8) := by decide

variable {p}

/-- **`keyexpForward` on bytes**: on wires that carry the bits of `D`, it carries the bits of
`keyForwardBytes D`. -/
theorem val_keyexpForward (hp : p ∈ allParamSets) {w : Wires} {D : Array UInt8}
    (hw : w.val = bytesBits D) : (p.keyexpForward w).val = bytesBits (p.keyForwardBytes D) := by
  -- The same loop on bits and on bytes, with the witness offset in bits eight times that in
  -- bytes.
  unfold keyexpForward keyForwardBytes
  simp only [Id.run, bind_pure_comp]
  refine (forIn_range_from_rel (fun (x : Wires × ℕ) (y : Array UInt8 × ℕ) =>
      x.1.val = bytesBits y.1 ∧ x.2 = 8 * y.2) _ _ _ _ _ _ ?_ ?_).1
  · exact ⟨val_extract_of hw 0 _ rfl (lambda_eq p hp), lambda_eq p hp⟩
  rintro j - - ⟨x, i⟩ ⟨y, i'⟩ ⟨hxy, rfl⟩
  dsimp only at hxy ⊢
  split
  · exact ⟨val_append hxy (val_extract_of hw _ 4 rfl rfl), by ring⟩
  · exact ⟨val_append hxy (val_xor_eq (val_extract_of hxy _ 4 (by ring) rfl)
      (val_extract_of hxy _ 4 (by ring) rfl)), rfl⟩

/-- The bits of a one-byte array are `byteBits` of that byte. -/
theorem bytesBits_singleton (b : UInt8) : bytesBits #[b] = byteBits b.toNat := by
  apply getElem!_eq_of_ext (by simp [size_bytesBits, byteBits])
  intro i hi
  have hi : i < 8 := by simpa [size_bytesBits] using hi
  rw [getElem!_bytesBits_eq, getElem!_byteBits _ hi, show i / 8 = 0 by omega,
    show i % 8 = i by omega]
  rfl

/-- Every parameter set's `IWD_INC` is a whole number of bytes. -/
theorem iwdInc_eq : ∀ p ∈ allParamSets, p.iwdInc = 8 * (p.iwdInc / 8) := by decide

/-- **`keyexpBackward` on bytes**: on wires that carry the bits of `X` and `K`, it carries the
bits of `keyBackwardBytes X K`. -/
theorem val_keyexpBackward (hp : p ∈ allParamSets) {x k : Wires} {X K : Array UInt8}
    (hx : x.val = bytesBits X) (hk : k.val = bytesBits K) (hX : p.ske ≤ X.size) :
    (p.keyexpBackward x k).val = bytesBits (p.keyBackwardBytes X K) := by
  -- The same loop on bits and on bytes; each step is one byte.
  unfold keyexpBackward keyBackwardBytes
  simp only [Id.run, bind_pure_comp]
  refine (forIn_range_from_rel (fun (x : Wires × ℕ) (y : Array UInt8 × ℕ) =>
      x.1.val = bytesBits y.1 ∧ x.2 = 8 * y.2) _ _ _ _ _ _ ⟨by simp [bytesBits], rfl⟩ ?_).1
  rintro j - hj ⟨o, i⟩ ⟨o', i'⟩ ⟨ho, rfl⟩
  dsimp only at ho ⊢
  have hxt := val_xor_eq (val_extract_of hx (o' := 8 * j) j 1 rfl rfl)
    (val_extract_of hk (o' := 8 * i' + j % 4 * 8) (i' + j % 4) 1 (by ring) rfl)
  have hs1 : (xorBytes (X.extract j (j + 1)) (K.extract (i' + j % 4) (i' + j % 4 + 1))).size = 1 := by
    simp [xorBytes]; omega
  have hc := val_addConst hxt (C := #[rconByte (j / p.rconEvery)]) (by rw [hs1]; rfl)
  rw [bytesBits_singleton] at hc
  have hs2 : (xorBytes (xorBytes (X.extract j (j + 1)) (K.extract (i' + j % 4) (i' + j % 4 + 1)))
      #[rconByte (j / p.rconEvery)]).size = 1 := by simp [xorBytes]; omega
  split_ifs
  · exact ⟨val_append ho (val_invAffine hc hs2), by have := iwdInc_eq p hp; omega⟩
  · exact ⟨val_append ho (val_invAffine hc hs2), rfl⟩
  · exact ⟨val_append ho (val_invAffine hxt hs1), by have := iwdInc_eq p hp; omega⟩
  · exact ⟨val_append ho (val_invAffine hxt hs1), rfl⟩

variable (p) in
/-- One S-box word of `expkeyConstraints`: its four bytes' two constraints each. -/
def expkeyStep {σ : Type} (ctx : ProverCtx) (sink : ConstraintSink σ) (k wFlat : Wires)
    (zi : σ × ℕ) (jj : ℕ) : σ × ℕ :=
  ((List.range' 0 4).foldl (fun z r =>
      let r' := if p.lambda = 256 && 4 * jj % 8 ≠ 0 then r else (r + 1) % 4
      let kc := ctx.conjugates k ((zi.2 + 8 * r') / 8)
      let wc := ctx.conjugates wFlat (4 * jj + r)
      sink.deg2 (sink.deg2 z ((Poly.mul ctx.F kc[1]! wc[0]!).add (Poly.shift 1 kc[0]!)))
        ((Poly.mul ctx.F kc[0]! wc[1]!).add (Poly.shift 1 wc[0]!))) zi.1, zi.2 + p.iwdInc)

/-- The key schedule's constraints as a fold of `expkeyStep` over the S-box words. -/
theorem expkeyConstraints_eq {σ : Type} (ctx : ProverCtx) (sink : ConstraintSink σ) (z : σ)
    (w : Wires) :
    p.expkeyConstraints ctx sink z w =
      (((List.range' 0 (p.ske / 4)).foldl (p.expkeyStep ctx sink (p.keyexpForward w)
        (p.keyexpBackward (w.extract p.lambda (8 * p.ske)) (p.keyexpForward w)))
        (z, 32 * (p.nk - 1))).1, p.keyexpForward w) := by
  unfold expkeyConstraints expkeyStep
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    bind_pure_comp, map_pure]
  rfl

end ParamSet

/-! ## The key schedule's constraints on one byte -/

/-- In a field of characteristic two, `k² w + k = 0` and `k w² + w = 0` together say that `w` is
the inverse of `k` (with `0⁻¹ = 0`). -/
theorem inv_iff_char_two {K : Type} [Field K] [CharP K 2] (k w : K) :
    (k ^ 2 * w + k = 0 ∧ k * w ^ 2 + w = 0) ↔ w = k⁻¹ := by
  -- With `k = 0` the second equation is `w = 0`; otherwise the first is `k (k w + 1) = 0`.
  have h2 : ∀ x : K, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  by_cases hk : k = 0
  · subst hk; simp
  constructor
  · rintro ⟨h, -⟩
    have : k * (k * w + 1) = 0 := by rw [← h]; ring
    have hkw : k * w + 1 = 0 := (mul_eq_zero.1 this).resolve_left hk
    have : k * w = 1 := by
      have := congrArg (· + 1) hkw
      simpa [add_assoc, h2] using this
    exact eq_inv_of_mul_eq_one_right this
  · rintro rfl
    constructor
    · rw [sq, mul_assoc, mul_inv_cancel₀ hk, mul_one, h2]
    · rw [sq, ← mul_assoc, mul_inv_cancel₀ hk, one_mul, h2]

/-- **The two constraints of one key-schedule S-box byte hold exactly when the witness byte is
the inverse-affine image of `S` of the key byte.** -/
theorem keyByte_holds_iff {p : ParamSet} (hp : p ∈ allParamSets) {k wf : Wires}
    {K Wb : Array UInt8} (hk : k.val = bytesBits K) (hw : wf.val = bytesBits Wb) {a b : ℕ}
    (ha : a < K.size) (hb : b < Wb.size) :
    (Poly.Top p.field 2 ((Poly.mul p.field (p.proverCtx.conjugates k a)[1]!
          (p.proverCtx.conjugates wf b)[0]!).add (Poly.shift 1 (p.proverCtx.conjugates k a)[0]!)) 0 ∧
      Poly.Top p.field 2 ((Poly.mul p.field (p.proverCtx.conjugates k a)[0]!
          (p.proverCtx.conjugates wf b)[1]!).add (Poly.shift 1 (p.proverCtx.conjugates wf b)[0]!)) 0) ↔
      Wb[b]! = invAffineByte (sub K[a]!) := by
  -- Both top values through the byte embedding: `k² w + k` and `k w² + w` with `k`, `w` the
  -- embedded bytes; they vanish iff `w = k⁻¹`, that is the witness byte is `K[a]^254`.
  have hF := field_wellFormed hp
  let := Fact.mk (irreducible_field hp)
  have : CharP (AdjoinRoot p.field.modulus) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have tk := fun i (hi : i < 8) => top_conjugates p.proverCtx k a hi
  have tw := fun i (hi : i < 8) => top_conjugates p.proverCtx wf b hi
  rw [bc_extract hk ha] at tk
  rw [bc_extract hw hb] at tw
  have c1 := ((tk 1 (by omega)).mul hF (tw 0 (by omega))).add ((tk 0 (by omega)).shift 1)
  have c2 := ((tk 0 (by omega)).mul hF (tw 1 (by omega))).add ((tw 0 (by omega)).shift 1)
  rw [c1.zero_iff, c2.zero_iff]
  simp only [show p.proverCtx.F = p.field from rfl, BinaryField.elem_xor,
    p.field.elem_mul hF, elem_conjValue hF, pow_zero, pow_one, elem_byteCombineBits hp
    (toNat_lt_256 _)]
  rw [inv_iff_char_two, ← map_inv₀, ← elem_ginvK, ← invAffineByte_sub]
  constructor
  · intro h
    exact UInt8.toNat_inj.1 (field8.elem_inj field8_wellFormed (toNat_lt_field8 _)
      (toNat_lt_field8 _) (byteEmbedding_injective hp h))
  · intro h; rw [h]

/-! ## The key schedule's words, entry by entry -/

namespace ParamSet

/-- The key schedule's shape for a parameter set with a key schedule: `λ/8 = 4 N_k`, the stride
`IWD_INC/32` between S-box words (`4`, `6`, `4`), `ske` the S-box words' bytes, the round
constants every `RCON_EVERY` bytes. -/
theorem keyShape : ∀ p ∈ allParamSets, p.em = false →
    p.lambda / 8 = 4 * p.nk ∧ p.iwdInc = 32 * (p.iwdInc / 32) ∧
    ((p.nk = 4 ∧ p.iwdInc / 32 = 4 ∧ p.rconEvery = 4) ∨
      (p.nk = 6 ∧ p.iwdInc / 32 = 6 ∧ p.rconEvery = 4) ∨
      (p.nk = 8 ∧ p.iwdInc / 32 = 4 ∧ p.rconEvery = 8 ∧ p.lambda = 256)) ∧
    p.nk ≤ 4 * (p.rounds + 1) ∧ (p.lambda = 256 ↔ p.nk = 8) ∧
    4 * ((4 * (p.rounds + 1) - p.nk + p.iwdInc / 32 - 1) / (p.iwdInc / 32)) = p.ske ∧
    4 * (p.nk - 1) + (p.ske / 4 - 1) * (p.iwdInc / 8) + 4 ≤ 16 * (p.rounds + 1) ∧
    p.ske % 4 = 0 ∧ 0 < p.ske ∧ p.cipher.nk = p.nk ∧ p.cipher.nb = 4 ∧ p.cipher.rounds = p.rounds := by
  decide

/-- One word of `keyForwardBytes`. -/
def keyForwardStep (p : ParamSet) (D : Array UInt8) (s : Array UInt8 × ℕ) (j : ℕ) :
    Array UInt8 × ℕ :=
  if j % p.nk = 0 || (p.nk > 6 && j % p.nk = 4) then (s.1 ++ D.extract s.2 (s.2 + 4), s.2 + 4)
  else (s.1 ++ xorBytes (s.1.extract (4 * (j - p.nk)) (4 * (j - p.nk) + 4))
    (s.1.extract (4 * (j - 1)) (4 * (j - 1) + 4)), s.2)

/-- `keyForwardBytes` as a fold of `keyForwardStep` over the words from `N_k`. -/
theorem keyForwardBytes_eq (p : ParamSet) (D : Array UInt8) :
    p.keyForwardBytes D = ((List.range' p.nk (4 * (p.rounds + 1) - p.nk)).foldl
      (p.keyForwardStep D) (D.extract 0 (p.lambda / 8), p.lambda / 8)).1 := by
  unfold keyForwardBytes keyForwardStep
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, Nat.zero_add]
  simp only [Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp]
  rfl

/-- Byte `i` of `xorBytes A B` is the XOR of the bytes `i` of `A` and `B`. -/
theorem getElem!_xorBytes (A B : Array UInt8) {i : ℕ} (hi : i < A.size) :
    (xorBytes A B)[i]! = A[i]! ^^^ B[i]! := by
  rw [xorBytes, getElem!_map_range _ hi]

/-- `xorBytes A B` has the size of `A`. -/
theorem size_xorBytes (A B : Array UInt8) : (xorBytes A B).size = A.size := by simp [xorBytes]

/-- **The words of `keyForwardBytes`**: the key from the witness, each S-box word (every
`IWD_INC/32`-th from `N_k`) the next witness word, every other the XOR of words `i - N_k` and
`i - 1`. -/
theorem keyForwardBytes_spec_aux {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    {D : Array UInt8} (hD : p.lambda / 8 + p.ske ≤ D.size) (m : ℕ)
    (hm : m ≤ 4 * (p.rounds + 1) - p.nk) :
    let s := (List.range' p.nk m).foldl (p.keyForwardStep D) (D.extract 0 (p.lambda / 8), p.lambda / 8)
    s.1.size = 4 * (p.nk + m) ∧ s.2 = p.lambda / 8 + 4 * ((m + p.iwdInc / 32 - 1) / (p.iwdInc / 32)) ∧
      (∀ x < 4 * p.nk, s.1[x]! = D[x]!) ∧
      ∀ i, p.nk ≤ i → i < p.nk + m → ∀ b < 4, s.1[4 * i + b]! =
        if (i - p.nk) % (p.iwdInc / 32) = 0 then D[p.lambda / 8 + 4 * ((i - p.nk) / (p.iwdInc / 32)) + b]!
        else s.1[4 * (i - p.nk) + b]! ^^^ s.1[4 * (i - 1) + b]! := by
  -- Induction on the words; the witness offset counts the S-box words so far, which stay
  -- within the `ske` bytes of the witness's key schedule.
  obtain ⟨hl, -, hsh, hnk, -, hske, -⟩ := keyShape p hp hem
  generalize p.iwdInc / 32 = st at hsh hske ⊢
  have hst : (p.nk = 4 ∧ st = 4) ∨ (p.nk = 6 ∧ st = 6) ∨ (p.nk = 8 ∧ st = 4) := by
    rcases hsh with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  clear hsh
  induction m with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil, Nat.add_zero, Nat.zero_add]
    refine ⟨by simp; omega, ?_, fun x hx => ?_, fun i h1 h2 => by omega⟩
    · rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    · rw [getElem!_extract_eq, ite_pos_eq (by omega), Nat.zero_add]
  | succ m ih =>
    simp only at ih ⊢
    obtain ⟨hsz, hiwd, hkey, hrec⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    generalize (List.range' p.nk m).foldl (p.keyForwardStep D)
      (D.extract 0 (p.lambda / 8), p.lambda / 8) = s at hsz hiwd hkey hrec ⊢
    obtain ⟨y, iwd⟩ := s
    simp only at hsz hiwd hkey hrec
    set j := p.nk + m
    have hcond : (j % p.nk = 0 || (p.nk > 6 && j % p.nk = 4)) = true ↔
        (j - p.nk) % st = 0 := by
      simp only [j, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, gt_iff_lt]
      rcases hst with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rw [h1] <;> omega
    -- the new word's four bytes, and the earlier entries kept
    have happ : ∀ (B : Array UInt8), B.size = 4 → (∀ x < 4 * j, (y ++ B)[x]! = y[x]!) ∧
        ∀ b < 4, (y ++ B)[4 * j + b]! = B[b]! := fun B hB =>
      ⟨fun x hx => by rw [getElem!_append_eq, ite_pos_eq (by omega)],
       fun b hb => by rw [getElem!_append_eq, ite_neg_eq (by omega), show 4 * j + b - y.size = b by omega]⟩
    unfold keyForwardStep
    by_cases hc : (j % p.nk = 0 || (p.nk > 6 && j % p.nk = 4)) = true
    · rw [ite_pos_eq hc]
      have hc' := hcond.1 hc
      have hoff : iwd + 4 ≤ D.size := by
        rw [hiwd]
        have : (m + st - 1) / st + 1 ≤
            (4 * (p.rounds + 1) - p.nk + st - 1) / st := by
          rcases hst with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [j, h1] at hc' hm ⊢ <;> omega
        omega
      obtain ⟨hpre, hnew⟩ := happ (D.extract iwd (iwd + 4)) (by simp; omega)
      refine ⟨by simp; omega, ?_, fun x hx => by rw [hpre x (by omega), hkey x hx], ?_⟩
      · rw [hiwd]
        rcases hst with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [j, h1] at hc' ⊢ <;> omega
      · intro i h1 h2 b hb
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < j + 1 by omega) with hi | rfl
        · rw [hpre _ (by omega), hrec i h1 (by omega) b hb, hpre _ (by omega), hpre _ (by omega)]
        · rw [hnew b hb, ite_pos_eq hc', getElem!_extract_eq, ite_pos_eq (by omega), hiwd]
          congr 2
          rcases hst with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [j, h1] at hc' ⊢ <;> omega
    · rw [ite_neg_eq hc]
      have hc' : ¬ (j - p.nk) % st = 0 := fun h => hc (hcond.2 h)
      obtain ⟨hpre, hnew⟩ := happ (xorBytes (y.extract (4 * (j - p.nk)) (4 * (j - p.nk) + 4))
        (y.extract (4 * (j - 1)) (4 * (j - 1) + 4))) (by simp [size_xorBytes]; omega)
      refine ⟨by simp [size_xorBytes]; omega, ?_, fun x hx => by rw [hpre x (by omega), hkey x hx], ?_⟩
      · rw [hiwd]
        rcases hst with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [j, h1] at hc' ⊢ <;> omega
      · intro i h1 h2 b hb
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < j + 1 by omega) with hi | rfl
        · rw [hpre _ (by omega), hrec i h1 (by omega) b hb, hpre _ (by omega), hpre _ (by omega)]
        · rw [hnew b hb, ite_neg_eq hc', getElem!_xorBytes _ _ (by simp; omega), getElem!_extract_eq,
            getElem!_extract_eq, ite_pos_eq (by omega), ite_pos_eq (by omega), hpre _ (by omega),
            hpre _ (by omega)]

/-- One byte of `keyBackwardBytes`. -/
def keyBackwardStep (p : ParamSet) (X K : Array UInt8) (s : Array UInt8 × ℕ) (j : ℕ) :
    Array UInt8 × ℕ :=
  let xt := xorBytes (X.extract j (j + 1)) (K.extract (s.2 + j % 4) (s.2 + j % 4 + 1))
  let xt := if j % p.rconEvery = 0 then xorBytes xt #[rconByte (j / p.rconEvery)] else xt
  (s.1 ++ xt.map invAffineByte, if j % 4 = 3 then s.2 + p.iwdInc / 8 else s.2)

/-- `keyBackwardBytes` as a fold of `keyBackwardStep` over the S-box bytes. -/
theorem keyBackwardBytes_eq (p : ParamSet) (X K : Array UInt8) :
    p.keyBackwardBytes X K = ((List.range' 0 p.ske).foldl (p.keyBackwardStep X K) (#[], 0)).1 := by
  unfold keyBackwardBytes keyBackwardStep
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, Nat.sub_zero]
  simp only [Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp]
  show (List.foldl _ ((#[], 0) : Array UInt8 × ℕ) _).1 = _
  congr 1
  apply List.foldl_ext
  intro s j _
  split_ifs <;> rfl

/-- **The bytes of `keyBackwardBytes`**: byte `j` is the inverse affine image of witness byte `j`
plus byte `j mod 4` of the key word `(j / 4) · IWD_INC/32`, plus a round constant every
`RCON_EVERY` bytes. -/
theorem keyBackwardBytes_spec_aux (p : ParamSet) {X K : Array UInt8} (m : ℕ) (hX : m ≤ X.size) :
    let s := (List.range' 0 m).foldl (p.keyBackwardStep X K) (#[], 0)
    s.1.size = m ∧ s.2 = (m / 4) * (p.iwdInc / 8) ∧ ∀ j < m, s.1[j]! = invAffineByte
      (X[j]! ^^^ K[(j / 4) * (p.iwdInc / 8) + j % 4]! ^^^
        if j % p.rconEvery = 0 then rconByte (j / p.rconEvery) else 0) := by
  -- Induction on the bytes: each step appends one byte.
  induction m with
  | zero => simp
  | succ m ih =>
    simp only at ih ⊢
    obtain ⟨hsz, hiwd, hent⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Nat.one_mul]
    generalize (List.range' 0 m).foldl (p.keyBackwardStep X K) (#[], 0) = s at hsz hiwd hent ⊢
    obtain ⟨y, iwd⟩ := s
    simp only at hsz hiwd hent
    have hx1 : (xorBytes (X.extract m (m + 1)) (K.extract (iwd + m % 4) (iwd + m % 4 + 1))).size = 1 := by
      simp [size_xorBytes]; omega
    have hbyte : (xorBytes (X.extract m (m + 1)) (K.extract (iwd + m % 4) (iwd + m % 4 + 1)))[0]! =
        X[m]! ^^^ K[iwd + m % 4]! := by
      rw [getElem!_xorBytes _ _ (by simp; omega),
        getElem!_extract_eq, getElem!_extract_eq, ite_pos_eq (by omega), ite_pos_eq (by omega),
        Nat.add_zero, Nat.add_zero]
    unfold keyBackwardStep
    simp only
    have hsz1 : ∀ (c : Prop) [Decidable c], (if c then
        xorBytes (xorBytes (X.extract m (m + 1)) (K.extract (iwd + m % 4) (iwd + m % 4 + 1)))
          #[rconByte (m / p.rconEvery)]
      else xorBytes (X.extract m (m + 1)) (K.extract (iwd + m % 4) (iwd + m % 4 + 1))).size = 1 := by
      intro c _; split_ifs <;> simp only [size_xorBytes] at hx1 ⊢ <;> exact hx1
    refine ⟨by simp only [Array.size_append, Array.size_map, hsz, hsz1], ?_, fun j hj => ?_⟩
    · split
      · rw [hiwd, show (m + 1) / 4 = m / 4 + 1 by omega]; ring
      · rw [hiwd, show (m + 1) / 4 = m / 4 by omega]
    · rw [getElem!_append_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [ite_pos_eq (by omega), hent j hj]
      · rw [ite_neg_eq (by omega), hsz, Nat.sub_self, getElem!_pos _ 0 (by rw [Array.size_map, hsz1]; omega),
          Array.getElem_map, ← getElem!_pos, ← hiwd]
        split_ifs with hr
        · rw [getElem!_xorBytes _ _ (by rw [hx1]; omega), hbyte]; simp
        · rw [hbyte, UInt8.xor_zero]

/-- The key byte that byte `r` of S-box word `jj` reads: rotated, except on the odd S-box words
of `λ = 256`. -/
def keyRot (p : ParamSet) (jj r : ℕ) : ℕ :=
  if p.lambda = 256 && 4 * jj % 8 ≠ 0 then r else (r + 1) % 4

/-- A fold that conjoins two conditions on each element holds exactly when the start holds and
every element meets both. -/
theorem foldl_and_iff {α : Type} (A B : α → Prop) (l : List α) (z : Prop) :
    l.foldl (fun z x => (z ∧ A x) ∧ B x) z ↔ z ∧ ∀ x ∈ l, A x ∧ B x := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp [and_assoc]

/-- **One S-box word of the key schedule's constraints holds exactly when its four witness
bytes are the inverse-affine images of `S` of the key bytes it reads.** -/
theorem expkeyStep_holds_iff {p : ParamSet} (hp : p ∈ allParamSets) {k wf : Wires}
    {K Wb : Array UInt8} (hk : k.val = bytesBits K) (hw : wf.val = bytesBits Wb)
    (zi : Prop × ℕ) (jj : ℕ) (hi : 8 ∣ zi.2) (ha : zi.2 / 8 + 4 ≤ K.size) (hb : 4 * jj + 4 ≤ Wb.size) :
    (p.expkeyStep p.proverCtx (holdsSink p.field) k wf zi jj).1 ↔
      zi.1 ∧ ∀ r < 4, Wb[4 * jj + r]! = invAffineByte (sub K[zi.2 / 8 + p.keyRot jj r]!) := by
  -- The fold over the four bytes is a conjunction of their constraint pairs.
  have hrot : ∀ r < 4, p.keyRot jj r < 4 := fun r hr => by unfold keyRot; split <;> omega
  have h := foldl_and_iff (fun r =>
      Poly.Top p.field 2 ((Poly.mul p.field (p.proverCtx.conjugates k ((zi.2 + 8 * p.keyRot jj r) / 8))[1]!
          (p.proverCtx.conjugates wf (4 * jj + r))[0]!).add
          (Poly.shift 1 (p.proverCtx.conjugates k ((zi.2 + 8 * p.keyRot jj r) / 8))[0]!)) 0) (fun r =>
      Poly.Top p.field 2 ((Poly.mul p.field (p.proverCtx.conjugates k ((zi.2 + 8 * p.keyRot jj r) / 8))[0]!
          (p.proverCtx.conjugates wf (4 * jj + r))[1]!).add
          (Poly.shift 1 (p.proverCtx.conjugates wf (4 * jj + r))[0]!)) 0) (List.range' 0 4) zi.1
  refine (Iff.of_eq ?_).trans (h.trans ?_)
  · rfl
  refine and_congr Iff.rfl (forall_congr' fun r => ?_)
  simp only [List.mem_range'_1, Nat.zero_add, Nat.zero_le, true_and]
  refine imp_congr_right fun hr => ?_
  rw [show (zi.2 + 8 * p.keyRot jj r) / 8 = zi.2 / 8 + p.keyRot jj r by omega]
  exact keyByte_holds_iff hp hk hw (by have := hrot r hr; omega) (by omega)

/-- **The key schedule's constraints hold exactly when every witness byte of an S-box word is
the inverse-affine image of `S` of the key byte it reads**; they return the key schedule's
words. -/
theorem expkeyConstraints_holds_iff {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    {w : Wires} {D : Array UInt8} (hw : w.val = bytesBits D) (hD : p.lambda / 8 + p.ske ≤ D.size)
    (z : Prop) :
    ((p.expkeyConstraints p.proverCtx (holdsSink p.field) z w).1 ↔ z ∧
      ∀ jj < p.ske / 4, ∀ r < 4,
        (p.keyBackwardBytes (D.extract (p.lambda / 8) (p.lambda / 8 + p.ske)) (p.keyForwardBytes D))[4 * jj + r]! =
          invAffineByte (sub (p.keyForwardBytes D)[4 * (p.nk - 1) + jj * (p.iwdInc / 8) + p.keyRot jj r]!)) ∧
    (p.expkeyConstraints p.proverCtx (holdsSink p.field) z w).2.val = bytesBits (p.keyForwardBytes D) := by
  -- The fold over the S-box words, with the key offset `32 (N_k - 1) + jj · IWD_INC` bits.
  obtain ⟨hl, hinc, -, hnk, -, -, hlast, h4, -⟩ := keyShape p hp hem
  set Fb := p.keyForwardBytes D
  set X := D.extract (p.lambda / 8) (p.lambda / 8 + p.ske)
  set Wb := p.keyBackwardBytes X Fb
  have hk := val_keyexpForward hp hw
  have hX : (w.extract p.lambda (8 * p.ske)).val = bytesBits X :=
    val_extract_of hw (p.lambda / 8) p.ske (lambda_eq p hp) rfl
  have hwf := val_keyexpBackward hp hX hk (by simp [X]; omega)
  have hFs : Fb.size = 16 * (p.rounds + 1) := by
    have h := (keyForwardBytes_spec_aux hp hem hD (4 * (p.rounds + 1) - p.nk) le_rfl).1
    rw [show Fb = _ from keyForwardBytes_eq p D, h]; omega
  have hWs : Wb.size = p.ske := by
    have h := (keyBackwardBytes_spec_aux p (X := X) (K := Fb) p.ske (by simp only [X, Array.size_extract]; omega)).1
    rw [show Wb = _ from keyBackwardBytes_eq p X Fb, h]
  rw [expkeyConstraints_eq]
  refine ⟨?_, hk⟩
  suffices ∀ m ≤ p.ske / 4,
      ((List.range' 0 m).foldl (p.expkeyStep p.proverCtx (holdsSink p.field) (p.keyexpForward w)
        (p.keyexpBackward (w.extract p.lambda (8 * p.ske)) (p.keyexpForward w))) (z, 32 * (p.nk - 1))).2 =
          32 * (p.nk - 1) + m * p.iwdInc ∧
      (((List.range' 0 m).foldl (p.expkeyStep p.proverCtx (holdsSink p.field) (p.keyexpForward w)
        (p.keyexpBackward (w.extract p.lambda (8 * p.ske)) (p.keyexpForward w))) (z, 32 * (p.nk - 1))).1 ↔
        z ∧ ∀ jj < m, ∀ r < 4, Wb[4 * jj + r]! =
          invAffineByte (sub Fb[4 * (p.nk - 1) + jj * (p.iwdInc / 8) + p.keyRot jj r]!)) from
    (this _ le_rfl).2
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h2, h1⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Nat.one_mul]
    generalize (List.range' 0 m).foldl (p.expkeyStep p.proverCtx (holdsSink p.field) (p.keyexpForward w)
        (p.keyexpBackward (w.extract p.lambda (8 * p.ske)) (p.keyexpForward w))) (z, 32 * (p.nk - 1)) = zi
      at h1 h2 ⊢
    have hmul : m * (p.iwdInc / 8) ≤ (p.ske / 4 - 1) * (p.iwdInc / 8) :=
      Nat.mul_le_mul_right _ (by omega)
    have h8 : zi.2 = 8 * (4 * (p.nk - 1) + m * (p.iwdInc / 8)) := by
      rw [h2, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 8 m, Nat.mul_assoc m 8]
      congr 2; omega
    have hoff : zi.2 / 8 = 4 * (p.nk - 1) + m * (p.iwdInc / 8) := by
      rw [h8, Nat.mul_div_cancel_left _ (by norm_num)]
    have hstep := expkeyStep_holds_iff hp hk hwf zi m (by rw [h8]; exact Nat.dvd_mul_right _ _)
      (by rw [hoff, hFs]; omega) (by rw [hWs]; omega)
    refine ⟨by unfold expkeyStep; simp only [h2]; ring, ?_⟩
    rw [hstep, h1, hoff, and_assoc]
    refine and_congr Iff.rfl ⟨fun ⟨ha, hb⟩ jj hj => ?_, fun h => ⟨fun jj hj => h jj (by omega),
      h m (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ha jj hj
    · exact hb

/-! ## The key schedule's recurrence -/

/-- On an S-box word, byte `r` of `keyWordU` is `S` of the key byte that the constraints read,
plus the round constant that `keyexpBackward` adds. -/
theorem keyWordU_sbox {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    (G : Array UInt8) {jj r : ℕ} (hr : r < 4) :
    [(keyWordU p.cipher G (rconByte ((p.nk + jj * (p.iwdInc / 32) - 1) / p.nk))
          (p.nk + jj * (p.iwdInc / 32))).1,
        (keyWordU p.cipher G (rconByte ((p.nk + jj * (p.iwdInc / 32) - 1) / p.nk))
          (p.nk + jj * (p.iwdInc / 32))).2.1,
        (keyWordU p.cipher G (rconByte ((p.nk + jj * (p.iwdInc / 32) - 1) / p.nk))
          (p.nk + jj * (p.iwdInc / 32))).2.2.1,
        (keyWordU p.cipher G (rconByte ((p.nk + jj * (p.iwdInc / 32) - 1) / p.nk))
          (p.nk + jj * (p.iwdInc / 32))).2.2.2][r]! =
      sub G[4 * (p.nk + jj * (p.iwdInc / 32) - 1) + p.keyRot jj r]! ^^^
        if (4 * jj + r) % p.rconEvery = 0 then rconByte ((4 * jj + r) / p.rconEvery) else 0 := by
  -- Case by case on the shape, the word's position modulo `N_k` and the byte.
  obtain ⟨-, -, hsh, -, h256, -, -, -, -, hcnk, -, -⟩ := keyShape p hp hem
  unfold keyWordU keyRot
  simp only [hcnk, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ne_eq]
  have hlam : p.lambda = 256 ↔ p.nk = 8 := h256
  rcases hsh with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [h1, h2, h3] at hlam ⊢ <;>
    split_ifs <;> (try omega) <;> interval_cases r <;> simp <;> (congr 1; omega)

/-- Off the S-box words, `keyWordU` is the previous word. -/
theorem keyWordU_plain {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    (G : Array UInt8) (rc : UInt8) {i r : ℕ} (hi : p.nk ≤ i) (hs : (i - p.nk) % (p.iwdInc / 32) ≠ 0)
    (hr : r < 4) :
    [(keyWordU p.cipher G rc i).1, (keyWordU p.cipher G rc i).2.1, (keyWordU p.cipher G rc i).2.2.1,
        (keyWordU p.cipher G rc i).2.2.2][r]! = G[4 * (i - 1) + r]! := by
  obtain ⟨-, -, hsh, -, -, -, -, -, -, hcnk, -, -⟩ := keyShape p hp hem
  unfold keyWordU
  simp only [hcnk, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
  rcases hsh with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp only [h1, h2] at hs ⊢ <;>
    split_ifs <;> (try omega) <;> interval_cases r <;> rfl

end ParamSet

/-- Word `i` of a key schedule `A`: word `i - N_k` plus `keyWordU`. -/
def KeyRec (s : Shape) (A : Array UInt8) (i : ℕ) : Prop :=
  ∀ b < 4, A[4 * i + b]! = A[4 * (i - s.nk) + b]! ^^^
    [(keyWordU s A (rconByte ((i - 1) / s.nk)) i).1, (keyWordU s A (rconByte ((i - 1) / s.nk)) i).2.1,
      (keyWordU s A (rconByte ((i - 1) / s.nk)) i).2.2.1,
      (keyWordU s A (rconByte ((i - 1) / s.nk)) i).2.2.2][b]!

/-- Two arrays agree below word `N` if they agree on the first `n` words and each later word
agrees once the words before it do. -/
theorem eq_of_words {A B : Array UInt8} {n N : ℕ} (h0 : ∀ x < 4 * n, A[x]! = B[x]!)
    (hstep : ∀ i, n ≤ i → i < N → (∀ x < 4 * i, A[x]! = B[x]!) → ∀ b < 4, A[4 * i + b]! = B[4 * i + b]!) :
    ∀ x < 4 * N, A[x]! = B[x]! := by
  -- Induction on `N`.
  induction N with
  | zero => intro x hx; omega
  | succ N ih =>
    have ih := ih fun i h1 h2 => hstep i h1 (by omega)
    intro x hx
    by_cases hxN : x < 4 * N
    · exact ih x hxN
    by_cases hN : N < n
    · exact h0 x (by omega)
    obtain ⟨b, hb, rfl⟩ : ∃ b < 4, x = 4 * N + b := ⟨x - 4 * N, by omega, by omega⟩
    exact hstep N (by omega) (by omega) ih b hb

/-- **Two arrays with the same key that both follow the key schedule's recurrence agree.** -/
theorem eq_of_keyRec (s : Shape) (hk : 1 ≤ s.nk) {A B : Array UInt8} {N : ℕ}
    (h0 : ∀ x < 4 * s.nk, A[x]! = B[x]!) (hA : ∀ i, s.nk ≤ i → i < N → KeyRec s A i)
    (hB : ∀ i, s.nk ≤ i → i < N → KeyRec s B i) : ∀ x < 4 * N, A[x]! = B[x]! :=
  -- Each word reads only the words before it.
  eq_of_words h0 fun i h1 h2 hlt b hb => by
    rw [hA i h1 h2 b hb, hB i h1 h2 b hb, hlt _ (by omega), keyWordU_congr s _ (by omega) hlt]

/-- `ByteArray.get!` of a byte array is `getElem!` of its data. -/
theorem get!_mk (A : Array UInt8) (x : ℕ) : (ByteArray.mk A).get! x = A[x]! := rfl

/-- XOR cancellation: `b ⊕ ((a ⊕ b ⊕ c) ⊕ c) = a`. -/
theorem xor_xor_cancel (a b c : UInt8) : b ^^^ ((a ^^^ b ^^^ c) ^^^ c) = a := by
  rw [UInt8.xor_assoc (a ^^^ b), UInt8.xor_self, UInt8.xor_zero, ← UInt8.xor_assoc,
    UInt8.xor_comm b a, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- XOR cancellation: `(b ⊕ (a ⊕ c)) ⊕ b ⊕ c = a`. -/
theorem xor_xor_cancel' (a b c : UInt8) : (b ^^^ (a ^^^ c)) ^^^ b ^^^ c = a := by
  rw [UInt8.xor_comm b, UInt8.xor_assoc, UInt8.xor_assoc, ← UInt8.xor_assoc b b, UInt8.xor_self,
    UInt8.zero_xor, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

namespace ParamSet

/-- The AES key schedule of the key in the witness's first `λ/8` bytes. -/
def witnessSchedule (p : ParamSet) (D : Array UInt8) : Array UInt8 :=
  expandKey p.cipher ⟨D.extract 0 (p.lambda / 8)⟩

/-- The witness's key schedule has `16 (R + 1)` bytes, starts with the witness's first `4 N_k`
bytes, and follows the key schedule's recurrence after them. -/
theorem witnessSchedule_spec {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    (D : Array UInt8) :
    (p.witnessSchedule D).size = 16 * (p.rounds + 1) ∧
      (∀ x < 4 * p.nk, (p.witnessSchedule D)[x]! = D[x]!) ∧
      ∀ i, p.nk ≤ i → i < 4 * (p.rounds + 1) → KeyRec p.cipher (p.witnessSchedule D) i := by
  obtain ⟨hl, -, hsh, hnk, -, -, -, -, -, hcnk, hcnb, hcr⟩ := keyShape p hp hem
  have h := expandKey_spec_aux p.cipher (by rw [hcnk]; rcases hsh with h | h | h <;> omega)
    ⟨D.extract 0 (p.lambda / 8)⟩ (p.cipher.nb * (p.cipher.rounds + 1) - p.cipher.nk)
  simp only at h
  rw [← expandKey_eq] at h
  simp only [hcnk, hcnb, hcr] at h
  obtain ⟨hsz, -, hkey, hrec⟩ := h
  refine ⟨by rw [witnessSchedule, hsz]; omega, fun x hx => ?_, fun i h1 h2 b hb => ?_⟩
  · rw [witnessSchedule, hkey x hx, get!_mk, getElem!_extract_eq, ite_pos_eq (by omega), Nat.zero_add]
  · rw [witnessSchedule, hcnk]; exact hrec i h1 (by omega) b hb

/-- The facts about the key schedule's words and bytes that both directions use. -/
theorem keySchedule_facts {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    {D : Array UInt8} (hD : p.lambda / 8 + p.ske ≤ D.size) :
    (p.keyForwardBytes D).size = 16 * (p.rounds + 1) ∧
    (∀ x < 4 * p.nk, (p.keyForwardBytes D)[x]! = D[x]!) ∧
    (∀ i, p.nk ≤ i → i < 4 * (p.rounds + 1) → ¬ (i - p.nk) % (p.iwdInc / 32) = 0 →
      KeyRec p.cipher (p.keyForwardBytes D) i) ∧
    (∀ jj < p.ske / 4, ∀ b < 4, (p.keyForwardBytes D)[4 * (p.nk + jj * (p.iwdInc / 32)) + b]! =
      D[p.lambda / 8 + 4 * jj + b]!) ∧
    (∀ i, p.nk ≤ i → i < 4 * (p.rounds + 1) → (i - p.nk) % (p.iwdInc / 32) = 0 →
      i = p.nk + (i - p.nk) / (p.iwdInc / 32) * (p.iwdInc / 32) ∧ (i - p.nk) / (p.iwdInc / 32) < p.ske / 4) ∧
    (∀ jj < p.ske / 4, p.nk + jj * (p.iwdInc / 32) < 4 * (p.rounds + 1)) ∧
    ∀ jj < p.ske / 4, ∀ r < 4,
      (p.keyBackwardBytes (D.extract (p.lambda / 8) (p.lambda / 8 + p.ske)) (p.keyForwardBytes D))[4 * jj + r]! =
        invAffineByte (D[p.lambda / 8 + 4 * jj + r]! ^^^
          (p.keyForwardBytes D)[4 * (p.nk + jj * (p.iwdInc / 32) - p.nk) + r]! ^^^
          if (4 * jj + r) % p.rconEvery = 0 then rconByte ((4 * jj + r) / p.rconEvery) else 0) := by
  obtain ⟨hl, hinc, hsh, hnk, -, hske, -, h4, -, hcnk, -, -⟩ := keyShape p hp hem
  have hst : (p.nk = 4 ∧ p.iwdInc / 32 = 4) ∨ (p.nk = 6 ∧ p.iwdInc / 32 = 6) ∨
      (p.nk = 8 ∧ p.iwdInc / 32 = 4) := by
    rcases hsh with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  have hfw := keyForwardBytes_spec_aux hp hem hD (4 * (p.rounds + 1) - p.nk) le_rfl
  simp only at hfw
  rw [← keyForwardBytes_eq] at hfw
  obtain ⟨hFs, -, hFk, hFr⟩ := hfw
  set X := D.extract (p.lambda / 8) (p.lambda / 8 + p.ske)
  have hbw := keyBackwardBytes_spec_aux p (X := X) (K := p.keyForwardBytes D) p.ske
    (by simp only [X, Array.size_extract]; omega)
  simp only at hbw
  rw [← keyBackwardBytes_eq] at hbw
  obtain ⟨-, -, hBe⟩ := hbw
  -- the S-box words: `i = N_k + jj · stride` with `jj < ske / 4`
  have hsb : ∀ i, p.nk ≤ i → i < 4 * (p.rounds + 1) → (i - p.nk) % (p.iwdInc / 32) = 0 →
      i = p.nk + (i - p.nk) / (p.iwdInc / 32) * (p.iwdInc / 32) ∧
        (i - p.nk) / (p.iwdInc / 32) < p.ske / 4 := by
    intro i h1 h2 h3
    rw [← hske]
    rcases hst with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h6] at h3 ⊢ <;> omega
  have hbd : ∀ jj < p.ske / 4, p.nk + jj * (p.iwdInc / 32) < 4 * (p.rounds + 1) := by
    intro jj hjj
    have : jj * (p.iwdInc / 32) ≤ (p.ske / 4 - 1) * (p.iwdInc / 32) := Nat.mul_le_mul_right _ (by omega)
    rw [← hske] at hjj this
    rcases hst with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h6] at hjj this ⊢ <;> omega
  refine ⟨by rw [hFs]; omega, hFk, fun i h1 h2 h3 b hb => ?_, fun jj hjj b hb => ?_, hsb, hbd,
    fun jj hjj r hr => ?_⟩
  · rw [hFr i h1 (by omega) b hb, ite_neg_eq h3, keyWordU_plain hp hem _ _ h1 h3 hb, hcnk]
  · rw [hFr (p.nk + jj * (p.iwdInc / 32)) (by omega) (by have := hbd jj hjj; omega) b hb, ite_pos_eq (by simp),
      show p.nk + jj * (p.iwdInc / 32) - p.nk = jj * (p.iwdInc / 32) by omega, Nat.mul_div_cancel _ ?_]
    rcases hst with ⟨_, h6⟩ | ⟨_, h6⟩ | ⟨_, h6⟩ <;> rw [h6] <;> norm_num
  · have hX : X[4 * jj + r]! = D[p.lambda / 8 + 4 * jj + r]! := by
      rw [getElem!_extract_eq, ite_pos_eq (by omega), Nat.add_assoc]
    rw [hBe _ (by omega), hX, show (4 * jj + r) / 4 = jj by omega, show (4 * jj + r) % 4 = r by omega,
      show p.nk + jj * (p.iwdInc / 32) - p.nk = jj * (p.iwdInc / 32) by omega]
    congr 4
    have : p.iwdInc / 8 = 4 * (p.iwdInc / 32) := by omega
    rw [this]; ring

/-- **The key schedule's constraints hold exactly when the witness's S-box words are those of
the AES key schedule of the witness's key**, and then `keyForwardBytes` is that key schedule. -/
theorem keySchedule_iff {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    {D : Array UInt8} (hD : p.lambda / 8 + p.ske ≤ D.size) :
    ((∀ jj < p.ske / 4, ∀ r < 4,
        (p.keyBackwardBytes (D.extract (p.lambda / 8) (p.lambda / 8 + p.ske)) (p.keyForwardBytes D))[4 * jj + r]! =
          invAffineByte (sub (p.keyForwardBytes D)[4 * (p.nk - 1) + jj * (p.iwdInc / 8) + p.keyRot jj r]!)) ↔
      ∀ jj < p.ske / 4, ∀ r < 4,
        D[p.lambda / 8 + 4 * jj + r]! = (p.witnessSchedule D)[4 * (p.nk + jj * (p.iwdInc / 32)) + r]!) ∧
    ((∀ jj < p.ske / 4, ∀ r < 4,
        D[p.lambda / 8 + 4 * jj + r]! = (p.witnessSchedule D)[4 * (p.nk + jj * (p.iwdInc / 32)) + r]!) →
      ∀ x < 16 * (p.rounds + 1), (p.keyForwardBytes D)[x]! = (p.witnessSchedule D)[x]!) := by
  -- Soundness: the constraints make every S-box word follow the recurrence, so the forward
  -- words are the key schedule. Completeness: with the schedule's S-box words in the witness,
  -- the forward words are the schedule, whose recurrence gives the constraints.
  obtain ⟨-, hinc, hsh, hnk, -, -, -, -, -, hcnk, -, -⟩ := keyShape p hp hem
  obtain ⟨hFs, hFk, hFp, hFs', hsb, hbd, hW⟩ := keySchedule_facts hp hem hD
  obtain ⟨hEs, hEk, hEr⟩ := witnessSchedule_spec hp hem D
  have hk1 : 1 ≤ p.cipher.nk := by rw [hcnk]; rcases hsh with h | h | h <;> omega
  have hidx : ∀ jj, 4 * (p.nk - 1) + jj * (p.iwdInc / 8) = 4 * (p.nk + jj * (p.iwdInc / 32) - 1) := by
    intro jj
    have h8 : p.iwdInc / 8 = 4 * (p.iwdInc / 32) := by omega
    rw [h8, show jj * (4 * (p.iwdInc / 32)) = 4 * (jj * (p.iwdInc / 32)) by ring]
    rcases hsh with h | h | h <;> omega
  have h0 : ∀ x < 4 * p.cipher.nk, (p.keyForwardBytes D)[x]! = (p.witnessSchedule D)[x]! :=
    fun x hx => by rw [hcnk] at hx; rw [hFk x hx, hEk x hx]
  have hEsb : ∀ jj < p.ske / 4, ∀ r < 4,
      (p.witnessSchedule D)[4 * (p.nk + jj * (p.iwdInc / 32)) + r]! =
        (p.witnessSchedule D)[4 * (p.nk + jj * (p.iwdInc / 32) - p.nk) + r]! ^^^
          (sub (p.witnessSchedule D)[4 * (p.nk + jj * (p.iwdInc / 32) - 1) + p.keyRot jj r]! ^^^
            if (4 * jj + r) % p.rconEvery = 0 then rconByte ((4 * jj + r) / p.rconEvery) else 0) := by
    intro jj hjj r hr
    have h := hEr _ (by omega) (hbd jj hjj) r hr
    rw [hcnk, keyWordU_sbox hp hem _ hr] at h
    exact h
  have hcomp : (∀ jj < p.ske / 4, ∀ r < 4,
        D[p.lambda / 8 + 4 * jj + r]! = (p.witnessSchedule D)[4 * (p.nk + jj * (p.iwdInc / 32)) + r]!) →
      ∀ x < 16 * (p.rounds + 1), (p.keyForwardBytes D)[x]! = (p.witnessSchedule D)[x]! := by
    intro hE x hx
    refine eq_of_words h0 (N := 4 * (p.rounds + 1)) (fun i h1 h2 hlt b hb => ?_) x (by omega)
    rw [hcnk] at h1
    by_cases h3 : (i - p.nk) % (p.iwdInc / 32) = 0
    · obtain ⟨hi, hjj⟩ := hsb i h1 h2 h3
      generalize (i - p.nk) / (p.iwdInc / 32) = jj at hi hjj
      subst hi
      rw [hFs' jj hjj b hb, hE jj hjj b hb]
    · rw [hFp i h1 h2 h3 b hb, hEr i h1 h2 b hb, hlt _ (by omega),
        keyWordU_congr _ _ (by omega) hlt]
  refine ⟨⟨fun h => ?_, fun hE => ?_⟩, hcomp⟩
  · have hrec : ∀ i, p.cipher.nk ≤ i → i < 4 * (p.rounds + 1) → KeyRec p.cipher (p.keyForwardBytes D) i := by
      intro i h1 h2
      rw [hcnk] at h1
      by_cases h3 : (i - p.nk) % (p.iwdInc / 32) = 0
      · obtain ⟨hi, hjj⟩ := hsb i h1 h2 h3
        generalize (i - p.nk) / (p.iwdInc / 32) = jj at hi hjj
        subst hi
        intro b hb
        have hinj := invAffineByte_injective ((hW jj hjj b hb).symm.trans (h jj hjj b hb))
        rw [hFs' jj hjj b hb, hcnk, keyWordU_sbox hp hem _ hb, ← hidx, ← hinj]
        exact (xor_xor_cancel _ _ _).symm
      · exact hFp i h1 h2 h3
    have heq := eq_of_keyRec p.cipher hk1 h0 hrec fun i h1 h2 => hEr i (by rwa [hcnk] at h1) h2
    intro jj hjj r hr
    rw [← hFs' jj hjj r hr]
    exact heq _ (by have := hbd jj hjj; omega)
  · have heq := hcomp hE
    intro jj hjj r hr
    have hb := hbd jj hjj
    rw [hW jj hjj r hr, hE jj hjj r hr, heq _ (by omega), hidx, heq _ (by unfold keyRot; split <;> omega),
      hEsb jj hjj r hr, xor_xor_cancel']

end ParamSet

end FAEST
