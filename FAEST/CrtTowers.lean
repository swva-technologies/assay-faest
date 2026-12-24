/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Crt.Algorithms
public import FAEST.CrtModuli
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The F₄ tower algorithms: the check and its fixed parts

For every irreducible `q` of degree 6 or 8, the tower algorithm `towerCoreAlg q` on
`d`-coefficient inputs computes the product modulo `q` on basis pairs. The kernel checks this,
one modulus per theorem, in the modules `FAEST.CrtTowers.Six` and `FAEST.CrtTowers.Eight*`;
they are split, and chained by their imports so that Lake builds them one at a time, to bound
the memory their kernel computations need. This module
holds the check, the irreducibles of degree 6 and 8, and the parts of the tower algorithm that
depend only on the degree (`towerBase 3` and `towerBase 4`), each as a literal proved equal to
what it computes.
-/

@[expose] public section

namespace FAEST.Crt

/-- `towerBase 3`, for the irreducibles of degree 6, as a literal. -/
def towerBaseThree : TowerBase :=
  ⟨#[1, 0, 1, 1], #[#[1, 0, 0], #[1, 1, 1], #[1, 2, 3], #[1, 3, 2], #[0, 0, 1]],
    #[#[0, 1, 1, 1, 1], #[0, 1, 3, 2, 0], #[1, 0, 3, 2, 1]]⟩

/-- `towerBase 4`, for the irreducibles of degree 8, as a literal. -/
def towerBaseFour : TowerBase :=
  ⟨#[1, 0, 1, 2, 1],
    #[#[1, 0, 0, 0], #[1, 1, 1, 1], #[1, 2, 3, 1], #[1, 3, 2, 1], #[0, 0, 0, 1], #[1, 0, 1, 2],
      #[0, 1, 2, 2], #[1, 1, 3, 0]],
    #[#[1, 3, 2, 2, 0, 2, 0, 1], #[3, 0, 2, 2, 1, 0, 1, 3], #[1, 1, 1, 2, 3, 1, 2, 2],
      #[0, 3, 3, 1, 1, 0, 2, 1]]⟩

/-- `towerBase 3` is `towerBaseThree` (kernel computation). -/
theorem towerBase_three : towerBase 3 = towerBaseThree := by decide +kernel

/-- `towerBase 4` is `towerBaseFour` (kernel computation). -/
theorem towerBase_four : towerBase 4 = towerBaseFour := by decide +kernel

/-- The irreducibles of degree 6 (kernel computation). -/
theorem irreduciblesOfDegreeK_six : irreduciblesOfDegreeK 6 =
    #[67, 73, 87, 91, 97, 103, 109, 115, 117] := by
  decide +kernel

/-- The irreducibles of degree 8 (kernel computation). -/
theorem irreduciblesOfDegreeK_eight : irreduciblesOfDegreeK 8 =
    #[283, 285, 299, 301, 313, 319, 333, 351, 355, 357, 361, 369, 375, 379, 391, 395, 397,
    415, 419, 425, 433, 445, 451, 463, 471, 477, 487, 499, 501, 505] := by
  decide +kernel

/-- The check that the tower algorithm `towerCoreAlgOf b q` has `deg q` outputs, each a mask
over its gates, and computes the product modulo `q` on basis pairs, for each `q` in the list.
Irreducible, so that only the kernel unfolds it. -/
@[irreducible] def towerCheck (b : TowerBase) (qs : List Nat) : Bool :=
  qs.all fun q =>
    (towerCoreAlgOf b q).outputs.size == pdeg q &&
    (towerCoreAlgOf b q).outputs.all (· < 2 ^ (towerCoreAlgOf b q).gates.size) &&
    (List.range (pdeg q)).all fun i => (List.range (pdeg q)).all fun j =>
      (towerCoreAlgOf b q).eval (2 ^ i) (2 ^ j) == pmulmod (2 ^ i) (2 ^ j) q

end FAEST.Crt
