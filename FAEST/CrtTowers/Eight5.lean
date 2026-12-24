/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtTowers.Eight0
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The tower algorithms of degree 8, irreducibles 5 to 9

The tower check (`FAEST.Crt.towerCheck`) for each listed irreducible of degree 8, one
modulus per theorem (kernel computation). It imports the previous tower module so that Lake
builds the tower checks one module at a time, which bounds their peak memory.
-/

@[expose] public section

namespace FAEST.Crt

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `319` of degree 8 passes its check. -/
theorem towerCheck_319 : towerCheck towerBaseFour [319] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `333` of degree 8 passes its check. -/
theorem towerCheck_333 : towerCheck towerBaseFour [333] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `351` of degree 8 passes its check. -/
theorem towerCheck_351 : towerCheck towerBaseFour [351] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `355` of degree 8 passes its check. -/
theorem towerCheck_355 : towerCheck towerBaseFour [355] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `357` of degree 8 passes its check. -/
theorem towerCheck_357 : towerCheck towerBaseFour [357] = true := by decide +kernel

end FAEST.Crt
