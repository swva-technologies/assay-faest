/-
  FAEST on Assay
-/

import Lake
open Lake DSL

package assayFaest where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`weak.linter.docPrime, true⟩
  ]

-- The Assay framework at a pinned commit; Mathlib and VCVio come through it at its pins.
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit.
require assay from git "https://github.com/swva-technologies/assay" @ "4e2a6b941569be332bb2e2ccc22a27e3a663eb56"

@[default_target]
lean_lib FAEST where
  srcDir := "."
  globs := #[.andSubmodules `FAEST]

-- Known-answer tests (`lake exe kat`), on the Assay runner.
lean_exe kat where
  root := `KnownAnswerTests
  srcDir := "scripts"

-- The CRT multiplication tables against the reference's headers (`lake exe crt_tables`).
lean_exe crt_tables where
  root := `CrtTables
  srcDir := "scripts"

-- Differential tests against the reference implementation, built by
-- `scripts/build_reference.sh` under the sanitizers.
lean_exe diff where
  root := `Differential
  srcDir := "scripts"
