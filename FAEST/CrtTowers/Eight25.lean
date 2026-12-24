/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtTowers.Eight20
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The tower algorithms of degree 8, irreducibles 25 to 29

The tower check (`FAEST.Crt.towerCheck`) for each listed irreducible of degree 8, one
modulus per theorem (kernel computation). It imports the previous tower module so that Lake
builds the tower checks one module at a time, which bounds their peak memory.
-/

@[expose] public section

namespace FAEST.Crt

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `477` of degree 8 passes its check. -/
theorem towerCheck_477 : towerCheck towerBaseFour [477] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `487` of degree 8 passes its check. -/
theorem towerCheck_487 : towerCheck towerBaseFour [487] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `499` of degree 8 passes its check. -/
theorem towerCheck_499 : towerCheck towerBaseFour [499] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `501` of degree 8 passes its check. -/
theorem towerCheck_501 : towerCheck towerBaseFour [501] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `505` of degree 8 passes its check. -/
theorem towerCheck_505 : towerCheck towerBaseFour [505] = true := by decide +kernel

end FAEST.Crt
