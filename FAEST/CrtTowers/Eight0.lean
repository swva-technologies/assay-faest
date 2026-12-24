/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtTowers.Six
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The tower algorithms of degree 8, irreducibles 0 to 4

The tower check (`FAEST.Crt.towerCheck`) for each listed irreducible of degree 8, one
modulus per theorem (kernel computation). It imports the previous tower module so that Lake
builds the tower checks one module at a time, which bounds their peak memory.
-/

@[expose] public section

namespace FAEST.Crt

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `283` of degree 8 passes its check. -/
theorem towerCheck_283 : towerCheck towerBaseFour [283] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `285` of degree 8 passes its check. -/
theorem towerCheck_285 : towerCheck towerBaseFour [285] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `299` of degree 8 passes its check. -/
theorem towerCheck_299 : towerCheck towerBaseFour [299] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `301` of degree 8 passes its check. -/
theorem towerCheck_301 : towerCheck towerBaseFour [301] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `313` of degree 8 passes its check. -/
theorem towerCheck_313 : towerCheck towerBaseFour [313] = true := by decide +kernel

end FAEST.Crt
