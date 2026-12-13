/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Crt.Poly

/-!
# Arithmetic over `F₄`, for the tower constructions

`F₄ = F₂[w] / (w² + w + 1)` with the element `u + v w` coded as `u + 2 v`, so addition is
exclusive or. Polynomials over `F₄` are coefficient arrays, lowest degree first. These are the
helpers of the table generator's degree-6 and degree-8 place algorithms (Appendix B.3).

## Main definitions

* `FAEST.Crt.f4mul`, `f4pmul`, `f4pmod`, `f4peval` — arithmetic in `F₄` and `F₄[x]`.
* `FAEST.Crt.f4Irreducibles` — the monic irreducibles of degree `m ≤ 4`, in the generator's
  order.
* `FAEST.Crt.f4MatInv` — matrix inversion over `F₄`.
-/

@[expose] public section

namespace FAEST.Crt

/-- Multiplication in `F₄`. -/
def f4mul (a b : Nat) : Nat :=
  #[#[0, 0, 0, 0], #[0, 1, 2, 3], #[0, 2, 3, 1], #[0, 3, 1, 2]][a]![b]!

/-- `t ^ j` in `F₄`. -/
def f4pow (t j : Nat) : Nat := Id.run do
  let mut r := 1
  for _ in [0:j] do r := f4mul r t
  return r

/-- The product of two polynomials over `F₄`. -/
def f4pmul (a b : Array Nat) : Array Nat := Id.run do
  let mut out := Array.replicate (a.size + b.size - 1) 0
  for i in [0:a.size] do
    if a[i]! != 0 then
      for j in [0:b.size] do
        out := out.set! (i + j) (out[i + j]! ^^^ f4mul a[i]! b[j]!)
  return out

/-- `a mod q` for a monic `q` over `F₄`, as `deg q` coefficients. -/
def f4pmod (a q : Array Nat) : Array Nat := Id.run do
  let dq := q.size - 1
  let mut work := a
  for k in [0:work.size] do
    let i := work.size - 1 - k
    if i ≥ dq then
      let c := work[i]!
      if c != 0 then
        for j in [0:dq + 1] do
          work := work.set! (i - dq + j) (work[i - dq + j]! ^^^ f4mul c q[j]!)
  return ((work ++ Array.replicate dq 0).extract 0 dq)

/-- The value at `t` of a polynomial over `F₄` (Horner). -/
def f4peval (p : Array Nat) (t : Nat) : Nat :=
  p.foldr (fun c r => f4mul r t ^^^ c) 0

/-- The `m`-digit base-4 tuples in lexicographic order (first digit slowest), as
`itertools.product(range(4), repeat=m)` lists them. -/
def f4Tuples (m : Nat) : List (Array Nat) :=
  (List.range (4 ^ m)).map fun k =>
    (Array.range m).map fun j => (k / 4 ^ (m - 1 - j)) % 4

/-- The monic irreducible polynomials of degree `m ≤ 4` over `F₄`, in the generator's order:
no root, and for `m = 4` no monic irreducible quadratic factor. -/
def f4Irreducibles (m : Nat) : List (Array Nat) :=
  let quads := (f4Tuples 2).filterMap fun t =>
    let p := t.push 1
    if (List.range 4).all fun u => f4peval p u != 0 then some p else none
  (f4Tuples m).filterMap fun t =>
    let p := t.push 1
    if (List.range 4).any fun u => f4peval p u == 0 then none
    else if m == 4 && quads.any (fun q => (f4pmod p q).all (· == 0)) then none
    else some p

/-- The columns `x^j mod q` for `j < count`, each with `deg q` coefficients. -/
def f4XPowCols (q : Array Nat) (count : Nat) : Array (Array Nat) := Id.run do
  let dq := q.size - 1
  let mut cur : Array Nat := #[1] ++ Array.replicate (dq - 1) 0
  let mut cols := #[]
  for _ in [0:count] do
    cols := cols.push cur
    cur := f4pmod (#[0] ++ cur) q
  return cols

/-- The inverse of an invertible square matrix over `F₄` (Gauss–Jordan, first nonzero pivot
below the diagonal). -/
def f4MatInv (mat : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let n := mat.size
  let inv : Array Nat := #[0, 1, 3, 2]
  let mut a : Array (Array Nat) := (Array.range n).map fun i =>
    mat[i]! ++ (Array.range n).map fun j => if j == i then 1 else 0
  for c in [0:n] do
    let piv := ((List.range n).find? fun i => i ≥ c && a[i]![c]! != 0).getD c
    let rc := a[piv]!
    a := (a.set! piv a[c]!).set! c rc
    let s := inv[a[c]![c]!]!
    a := a.set! c (a[c]!.map fun v => f4mul s v)
    for i in [0:n] do
      if i != c && a[i]![c]! != 0 then
        let f := a[i]![c]!
        a := a.set! i ((Array.range (2 * n)).map fun j => a[i]![j]! ^^^ f4mul f a[c]![j]!)
  return a.map fun row => row.extract n (2 * n)

end FAEST.Crt
