/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import Assay.Kat.Scheme
public import FAEST.KeyGen
public import FAEST.Verify

/-!
# The parameter sets as executable signature schemes

Each parameter set as an `Assay.Kat.SignatureScheme`: key generation (`FAEST.keygen`) on the
NIST generator, signing (`FAEST.sign`) with `ρ` drawn after the keys, verification
(`FAEST.verify`), the sizes of the reference's `api.h` and FAEST's own rejection cases. The
known-answer tests (`scripts/KnownAnswerTests.lean`) and the differential tests against the
reference (`scripts/Differential.lean`) both run these.
-/

@[expose] public section

namespace FAEST.KatScheme

open Assay.Kat

/-- Modified inputs that verification must refuse, specific to FAEST's encoding: a flipped bit
of the OWF output and of each signature field, a changed last byte of the opening (padding,
unless the opening uses all `T_open` nodes), and the next grinding counter. -/
def rejectionCases (p : FAEST.ParamSet) (pk msg sig : ByteArray) : List RejectionCase :=
  let flip (i : Nat) := SignatureScheme.flipBit sig (8 * i + 3)
  let ctr := FAEST.bitsOf (sig.extract p.offCtr (p.offCtr + 4))
  [⟨"a flipped OWF output bit", SignatureScheme.flipBit pk (8 * p.owfInputBytes), msg, sig⟩,
   ⟨"a flipped correction bit", pk, msg, flip 0⟩,
   ⟨"a flipped c_mult bit", pk, msg, flip p.offCMult⟩,
   ⟨"a flipped u_tilde bit", pk, msg, flip p.offUTilde⟩,
   ⟨"a flipped d bit", pk, msg, flip p.offD⟩,
   ⟨"a flipped a_1 bit", pk, msg, flip p.offA1toi⟩,
   ⟨"a flipped bit of the first opened node", pk, msg, flip (p.offDecom + p.tau * p.comBytes)⟩,
   ⟨"a changed last byte of the opening", pk, msg,
     sig.set! (p.offChall3 - 1) (sig.get! (p.offChall3 - 1) ^^^ 1)⟩,
   ⟨"a flipped chall_3 bit", pk, msg, flip p.offChall3⟩,
   ⟨"a flipped iv_pre bit", pk, msg, flip p.offIvPre⟩,
   ⟨"the next counter", pk, msg, sig.extract 0 p.offCtr ++ FAEST.u32le (ctr + 1)⟩]

/-- The runner's view of one parameter set: key generation (`FAEST.keygen`) on the NIST
generator, signing (`FAEST.sign`) with `ρ` drawn after the keys, and verification
(`FAEST.verify`). The CRT tables are derived once, on first use. -/
def scheme (p : FAEST.ParamSet) : SignatureScheme :=
  let tables : Thunk (Option FAEST.Crt.Tables) := Thunk.mk fun _ => p.tables
  { name := p.name
    rspFile := System.FilePath.mk p.name / s!"PQCsignKAT_{p.name}.rsp"
    publicKeyBytes := p.pkBytes
    secretKeyBytes := p.skBytes
    signatureLength := .fixed p.sigBytes
    keygen := FAEST.keygen p Harness.nist.draw
    sign := fun sk msg rng => do
      let t ← tables.get
      let (rho, _) := Harness.nist.draw rng (p.lambda / 8)
      FAEST.sign p t sk msg rho
    verify := fun pk msg sig => match tables.get with
      | some t => FAEST.verify p t pk msg sig
      | none => false
    rejectionCases := rejectionCases p }

/-- The parameter sets the runner checks. -/
def schemes : List SignatureScheme := FAEST.allParamSets.map scheme

end FAEST.KatScheme
