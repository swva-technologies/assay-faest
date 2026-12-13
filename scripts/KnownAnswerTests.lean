import Assay.Kat
import FAEST

/-!
# Known-answer tests

`lake exe kat` checks each parameter set against the reference's `.rsp` file in `kat/reference/`
(fetched by `scripts/fetch_kat.sh`) with `Assay.Kat.Runner`: the layout, the harness's seeds
and messages, the keys, the signed messages, verification and rejection cases. The environment
variables `KAT_KEYGEN_TESTS`, `KAT_SIGN_TESTS`, `KAT_VERIFY_TESTS`, `KAT_REJECT_TESTS`,
`KAT_FIRST` and `KAT_FILES` choose how much to run.
-/

open Assay.Kat

/-- The runner's view of one parameter set. Key generation, signing and verification are not
modelled yet, so only the layout, sizes, seeds and messages are checked (run with
`KAT_KEYGEN_TESTS=0 KAT_SIGN_TESTS=0 KAT_VERIFY_TESTS=0 KAT_REJECT_TESTS=0`). -/
def scheme (p : FAEST.ParamSet) : SignatureScheme where
  name := p.name
  rspFile := System.FilePath.mk p.name / s!"PQCsignKAT_{p.name}.rsp"
  publicKeyBytes := p.pkBytes
  secretKeyBytes := p.skBytes
  signatureLength := .fixed p.sigBytes
  keygen _ := none
  sign _ _ _ := none
  verify _ _ _ := false

/-- The parameter sets the runner checks. -/
def schemes : List SignatureScheme := FAEST.allParamSets.map scheme

def main : IO Unit := do
  if schemes.isEmpty then
    IO.println "no parameter sets yet"
    return
  Runner.run (← Runner.Config.fromEnv { katDir := "kat/reference" }) schemes
