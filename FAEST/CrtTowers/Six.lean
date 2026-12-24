/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtTowers
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The tower algorithms of degree 6

The tower check (`FAEST.Crt.towerCheck`) for each listed irreducible of degree 6, one
modulus per theorem (kernel computation).
-/

@[expose] public section

namespace FAEST.Crt

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `67` of degree 6 passes its check. -/
theorem towerCheck_67 : towerCheck towerBaseThree [67] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `73` of degree 6 passes its check. -/
theorem towerCheck_73 : towerCheck towerBaseThree [73] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `87` of degree 6 passes its check. -/
theorem towerCheck_87 : towerCheck towerBaseThree [87] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `91` of degree 6 passes its check. -/
theorem towerCheck_91 : towerCheck towerBaseThree [91] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `97` of degree 6 passes its check. -/
theorem towerCheck_97 : towerCheck towerBaseThree [97] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `103` of degree 6 passes its check. -/
theorem towerCheck_103 : towerCheck towerBaseThree [103] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `109` of degree 6 passes its check. -/
theorem towerCheck_109 : towerCheck towerBaseThree [109] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `115` of degree 6 passes its check. -/
theorem towerCheck_115 : towerCheck towerBaseThree [115] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The tower algorithm for the irreducible `117` of degree 6 passes its check. -/
theorem towerCheck_117 : towerCheck towerBaseThree [117] = true := by decide +kernel

end FAEST.Crt
