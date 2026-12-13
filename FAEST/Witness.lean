/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Owf

/-!
# The extended witness

The prover's extended witness (specification Section 6.1), as the reference computes it
(`aes.c`, `aes_extend_witness_7` at tag `v3.0.0`):

* for FAEST: the first `N_k` words of the expanded key, then every word of the key schedule
  that enters an S-box (`S_ke / 4` words, from word `N_k` in steps of `6` for `λ = 192` and
  `4` otherwise);
* for FAEST-EM: the secret key itself (the cipher's input; the public input is the key);
* then, for each block, the state after ShiftRows in every even round below `R`.

## Main definitions

* `FAEST.ParamSet.extendWitness` — the extended witness, `ℓ / 8` bytes.
-/

@[expose] public section

namespace FAEST

open VCVio.Algorithms.Rijndael

/-- The states of one block that the witness records: after ShiftRows in the rounds
`2, 4, …` below `R`. -/
def recordedStates (s : Shape) (sched : Array UInt8) (block : ByteArray) : ByteArray :=
  Id.run do
    let mut st := addRoundKey s sched 0 ((Array.range s.blockBytes).map fun i => block.get! i)
    let mut out := ByteArray.empty
    for round in [1:s.rounds] do
      let sr := shiftRows s (subBytes st)
      if round % 2 = 0 then out := out ++ ⟨sr⟩
      st := addRoundKey s sched round (mixColumns sr)
    return out

/-- The extended witness of the secret key `key` for the public input `input`. -/
def ParamSet.extendWitness (p : ParamSet) (key input : ByteArray) : ByteArray :=
  let s := p.cipher
  if p.em then
    -- the public input is the cipher's key, the secret key its input block
    let sched := expandKey s input
    key.extract 0 (p.lambda / 8) ++ recordedStates s sched key
  else
    let sched := expandKey s key
    let nk := p.lambda / 32
    let word (i : Nat) : ByteArray := ⟨sched.extract (4 * i) (4 * i + 4)⟩
    let step := if p.lambda = 192 then 6 else 4
    let keyPart := (List.range nk).foldl (fun acc i => acc ++ word i) ByteArray.empty
    let skePart := (List.range (p.ske / 4)).foldl (fun acc j => acc ++ word (nk + step * j))
      ByteArray.empty
    (owfBlocks p input).foldl (fun acc b => acc ++ recordedStates s sched b)
      (keyPart ++ skePart)

end FAEST
