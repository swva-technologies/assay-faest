/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtTowers.Eight5
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The tower algorithms of degree 8, irreducibles 10 to 14

The tower check (`FAEST.Crt.towerCheck`) for each listed irreducible of degree 8, one
modulus per theorem (kernel computation). It imports the previous tower module so that Lake
builds the tower checks one module at a time, which bounds their peak memory.
-/

@[expose] public section

namespace FAEST.Crt

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `361` of degree 8 passes its check. -/
theorem towerCheck_361 : towerCheck towerBaseFour [361] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `369` of degree 8 passes its check. -/
theorem towerCheck_369 : towerCheck towerBaseFour [369] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `375` of degree 8 passes its check. -/
theorem towerCheck_375 : towerCheck towerBaseFour [375] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `379` of degree 8 passes its check. -/
theorem towerCheck_379 : towerCheck towerBaseFour [379] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `391` of degree 8 passes its check. -/
theorem towerCheck_391 : towerCheck towerBaseFour [391] = true := by decide +kernel

end FAEST.Crt
