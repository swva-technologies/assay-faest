/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Crt.Algorithms
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

/-!
# The F₄ tower algorithms, by kernel computation

For every irreducible `q` of degree 6 or 8, the tower algorithm `towerCoreAlg q` on
`d`-coefficient inputs computes the product modulo `q` on basis pairs. The checks run in the
kernel, three moduli per theorem and one theorem at a time, to bound the memory they use.
-/

@[expose] public section

namespace FAEST.Crt

/-- The check that the tower algorithm on `deg q`-coefficient inputs has `deg q` outputs, each a
mask over its gates, and computes the product modulo `q` on basis pairs, for each `q` in the
list. Irreducible, so that only the kernel unfolds it. -/
@[irreducible] def towerCheck (qs : List Nat) : Bool :=
  qs.all fun q =>
    (towerCoreAlg q).outputs.size == pdeg q &&
    (towerCoreAlg q).outputs.all (· < 2 ^ (towerCoreAlg q).gates.size) &&
    (List.range (pdeg q)).all fun i => (List.range (pdeg q)).all fun j =>
      (towerCoreAlg q).eval (2 ^ i) (2 ^ j) == pmulmod (2 ^ i) (2 ^ j) q

set_option Elab.async false

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 6 at positions 0 to 2
(kernel computation). -/
theorem towerCheck_deg6_0 :
    towerCheck (((irreduciblesOfDegree 6).toList.drop 0).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 6 at positions 3 to 5
(kernel computation). -/
theorem towerCheck_deg6_3 :
    towerCheck (((irreduciblesOfDegree 6).toList.drop 3).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 6 at positions 6 to 8
(kernel computation). -/
theorem towerCheck_deg6_6 :
    towerCheck (((irreduciblesOfDegree 6).toList.drop 6).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 0 to 2
(kernel computation). -/
theorem towerCheck_deg8_0 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 0).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 3 to 5
(kernel computation). -/
theorem towerCheck_deg8_3 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 3).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 6 to 8
(kernel computation). -/
theorem towerCheck_deg8_6 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 6).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 9 to 11
(kernel computation). -/
theorem towerCheck_deg8_9 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 9).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 12 to 14
(kernel computation). -/
theorem towerCheck_deg8_12 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 12).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 15 to 17
(kernel computation). -/
theorem towerCheck_deg8_15 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 15).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 18 to 20
(kernel computation). -/
theorem towerCheck_deg8_18 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 18).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 21 to 23
(kernel computation). -/
theorem towerCheck_deg8_21 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 21).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 24 to 26
(kernel computation). -/
theorem towerCheck_deg8_24 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 24).take 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The towers of the irreducibles of degree 8 at positions 27 to 29
(kernel computation). -/
theorem towerCheck_deg8_27 :
    towerCheck (((irreduciblesOfDegree 8).toList.drop 27).take 3) = true := by
  decide +kernel

end FAEST.Crt
