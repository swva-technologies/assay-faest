/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtTowers.Eight15
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The tower algorithms of degree 8, irreducibles 20 to 24

The tower check (`FAEST.Crt.towerCheck`) for each listed irreducible of degree 8, one
modulus per theorem (kernel computation). It imports the previous tower module so that Lake
builds the tower checks one module at a time, which bounds their peak memory.
-/

@[expose] public section

namespace FAEST.Crt

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `433` of degree 8 passes its check. -/
theorem towerCheck_433 : towerCheck towerBaseFour [433] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `445` of degree 8 passes its check. -/
theorem towerCheck_445 : towerCheck towerBaseFour [445] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `451` of degree 8 passes its check. -/
theorem towerCheck_451 : towerCheck towerBaseFour [451] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `463` of degree 8 passes its check. -/
theorem towerCheck_463 : towerCheck towerBaseFour [463] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `471` of degree 8 passes its check. -/
theorem towerCheck_471 : towerCheck towerBaseFour [471] = true := by decide +kernel

end FAEST.Crt
