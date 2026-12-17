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

open Assay.Kat FAEST.KatScheme

def main : IO Unit := do
  if schemes.isEmpty then
    IO.println "no parameter sets yet"
    return
  Runner.run (← Runner.Config.fromEnv { katDir := "kat/reference" }) schemes
