/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Owf

/-!
# Key generation

FAEST's key generation as the reference performs it (`faest_param.c.in` at tag `v3.0.0`):

1. draw the secret OWF key `k` (`λ / 8` bytes) until bits 0 and 1 of its first byte are not
   both set;
2. draw the OWF input `x` (`owfInputBytes` bytes);
3. the public key is `x ‖ F(k, x)` and the secret key is `x ‖ k`.

The rejection loop of step 1 is written over an abstract source of random bytes (a state and
a draw function), with at most `fuel` attempts, so the model is a total function; the
known-answer tests run it with `keygenFuel = 256` attempts, each of which is rejected with
probability `1 / 4` on uniform bytes.

## Main definitions

* `FAEST.keyAccepted` — the reference's condition on a drawn key.
* `FAEST.drawKey` — the rejection loop.
* `FAEST.keygen` — key generation.
* `FAEST.keysOf` — the key pair of a given OWF key and input.

## Main results

* `FAEST.keyAccepted_drawKey` — a key `drawKey` returns satisfies the condition.
* `FAEST.size_keysOf` — the keys have the parameter set's lengths.
-/

@[expose] public section

namespace FAEST

/-- The reference's condition on a drawn OWF key: bits 0 and 1 of its first byte are not both
set. -/
def keyAccepted (key : ByteArray) : Bool :=
  key.get! 0 &&& 3 != 3

/-- Draw `n`-byte keys from the stream until one is accepted, with at most `fuel` attempts;
`none` if every attempt is rejected. -/
def drawKey {σ : Type} (draw : σ → Nat → ByteArray × σ) (n : Nat) :
    Nat → σ → Option (ByteArray × σ)
  | 0, _ => none
  | fuel + 1, s =>
    let (key, s') := draw s n
    if keyAccepted key then some (key, s') else drawKey draw n fuel s'

/-- A key returned by `drawKey` is accepted. -/
theorem keyAccepted_drawKey {σ : Type} (draw : σ → Nat → ByteArray × σ) (n fuel : Nat)
    (s : σ) (key : ByteArray) (s' : σ) (h : drawKey draw n fuel s = some (key, s')) :
    keyAccepted key = true := by
  -- Induction on the attempts: each either returns an accepted key or recurses.
  induction fuel generalizing s with
  | zero => simp [drawKey] at h
  | succ fuel ih =>
    simp only [drawKey] at h
    split at h
    · simp_all
    · exact ih _ h

/-- The public and secret keys of an OWF key and input: `(x ‖ F(k, x), x ‖ k)`. -/
def keysOf (p : ParamSet) (key input : ByteArray) : ByteArray × ByteArray :=
  (input ++ owf p key input, input ++ key)

/-- The keys have the parameter set's lengths. -/
theorem size_keysOf (p : ParamSet) (hp : p ∈ allParamSets) (key input : ByteArray)
    (hkey : key.size = p.lambda / 8) (hinput : input.size = p.owfInputBytes) :
    (keysOf p key input).1.size = p.pkBytes ∧ (keysOf p key input).2.size = p.skBytes := by
  -- The lengths add, and the OWF output has `owfOutputBytes` bytes.
  simp [keysOf, ByteArray.size_append, size_owf p hp key input hkey, hkey, hinput,
    ParamSet.pkBytes, ParamSet.skBytes]

/-- The number of attempts the known-answer tests allow the key's rejection loop. -/
def keygenFuel : Nat := 256

/-- Key generation over a source of random bytes: the rejection loop for the OWF key, then
the OWF input; the keys and the state after the draws, or `none` if the loop runs out of
attempts. -/
def keygen {σ : Type} (p : ParamSet) (draw : σ → Nat → ByteArray × σ) (s : σ) :
    Option ((ByteArray × ByteArray) × σ) := do
  let (key, s) ← drawKey draw (p.lambda / 8) keygenFuel s
  let (input, s) := draw s p.owfInputBytes
  return (keysOf p key input, s)

end FAEST
