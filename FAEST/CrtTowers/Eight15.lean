/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtTowers.Eight10
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The tower algorithms of degree 8, irreducibles 15 to 19

The tower check (`FAEST.Crt.towerCheck`) for each listed irreducible of degree 8, one
modulus per theorem (kernel computation). It imports the previous tower module so that Lake
builds the tower checks one module at a time, which bounds their peak memory.
-/

@[expose] public section

namespace FAEST.Crt

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `395` of degree 8 passes its check. -/
theorem towerCheck_395 : towerCheck towerBaseFour [395] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `397` of degree 8 passes its check. -/
theorem towerCheck_397 : towerCheck towerBaseFour [397] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `415` of degree 8 passes its check. -/
theorem towerCheck_415 : towerCheck towerBaseFour [415] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `419` of degree 8 passes its check. -/
theorem towerCheck_419 : towerCheck towerBaseFour [419] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `425` of degree 8 passes its check. -/
theorem towerCheck_425 : towerCheck towerBaseFour [425] = true := by decide +kernel

end FAEST.Crt
