/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import Init

/-!
# Polynomials over `F₂` and bit vectors, for the CRT tables

The helpers of the specification's table generator (Appendix B and the reference's
`vole_mult_tables.py`): a natural number is a polynomial over `F₂` (bit `i` the coefficient of
`x^i`) or a vector over `F₂` (bit `i` its component `i`), and a matrix over `F₂` is an array of
rows. Every loop is bounded by its input size, so each function is total.

## Main definitions

* `FAEST.Crt.pmul`, `pmod`, `pdivmod`, `pinvmod`, `pgcd` — arithmetic in `F₂[x]`.
* `FAEST.Crt.isIrreducible`, `irreduciblesOfDegree` — Rabin's test and the irreducibles of a
  degree in increasing order.
* `FAEST.Crt.combine`, `parity`, `reductionRows`, `pascalRows`, `leftInverse` — linear algebra
  over `F₂` on bit masks.
-/

@[expose] public section

namespace FAEST.Crt

/-- The degree of a nonzero polynomial (`0` for the zero polynomial). -/
def pdeg (a : Nat) : Nat := a.log2

/-- The product in `F₂[x]` (carry-less multiplication). -/
def pmul (a b : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:b.log2 + 1] do
    if b.testBit i then r := r ^^^ (a <<< i)
  return r

/-- The remainder of `a` modulo a nonzero `m` in `F₂[x]`. -/
def pmod (a m : Nat) : Nat := Id.run do
  let d := pdeg m
  let mut a := a
  for _ in [0:a.log2 + 1] do
    if a != 0 && pdeg a ≥ d then a := a ^^^ (m <<< (pdeg a - d))
  return a

/-- `a * b mod m` in `F₂[x]`. -/
def pmulmod (a b m : Nat) : Nat := pmod (pmul a b) m

/-- Quotient and remainder of `a` by a nonzero `b` in `F₂[x]`. -/
def pdivmod (a b : Nat) : Nat × Nat := Id.run do
  let db := pdeg b
  let mut q := 0
  let mut a := a
  for _ in [0:a.log2 + 1] do
    if a != 0 && pdeg a ≥ db then
      let s := pdeg a - db
      q := q ||| (1 <<< s)
      a := a ^^^ (b <<< s)
  return (q, a)

/-- The greatest common divisor in `F₂[x]` (Euclid; each step lowers the degree). -/
def pgcd (a b : Nat) : Nat := Id.run do
  let mut a := a
  let mut b := b
  for _ in [0:a.log2 + b.log2 + 3] do
    if b != 0 then
      let r := pmod a b
      a := b
      b := r
  return a

/-- The inverse of `a` modulo `m` in `F₂[x]` by the extended Euclidean algorithm, for `a`
coprime to `m`. -/
def pinvmod (a m : Nat) : Nat := Id.run do
  let mut r0 := m
  let mut r1 := pmod a m
  let mut s0 := 0
  let mut s1 := 1
  for _ in [0:m.log2 + 2] do
    if r1 != 0 then
      let (q, r) := pdivmod r0 r1
      r0 := r1
      r1 := r
      let s := s0 ^^^ pmul q s1
      s0 := s1
      s1 := s
  return pmod s0 m

/-- `p ^ e` in `F₂[x]`. -/
def ppow (p e : Nat) : Nat := Id.run do
  let mut r := 1
  for _ in [0:e] do r := pmul r p
  return r

/-- `x ^ (2 ^ k) mod f`. -/
def xPow2k (f k : Nat) : Nat := Id.run do
  let mut r := pmod 2 f
  for _ in [0:k] do r := pmulmod r r f
  return r

/-- The prime factors of `n`, in increasing order. -/
def primeFactors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter fun q =>
    2 ≤ q ∧ n % q = 0 ∧ (List.range q).all fun d => d < 2 ∨ q % d != 0

/-- Rabin's irreducibility test for a polynomial over `F₂`. -/
def isIrreducible (f : Nat) : Bool :=
  let n := pdeg f
  if f < 2 then false
  else if n = 1 then true
  else if f % 2 = 0 then false
  else if xPow2k f n != pmod 2 f then false
  else (primeFactors n).all fun q => pgcd f (pmod (xPow2k f (n / q) ^^^ 2) f) == 1

/-- The irreducible polynomials of degree `d` over `F₂`, in increasing order. -/
def irreduciblesOfDegree (d : Nat) : Array Nat :=
  ((List.range (2 ^ d)).map (· + 2 ^ d)).toArray.filter isIrreducible

/-- The set bits of `x`, in increasing order (read 64 bits at a time). -/
def bits (x : Nat) : List Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut y := x
  let mut base := 0
  for _ in [0:x.log2 / 64 + 1] do
    let w := (y % 2 ^ 64).toUInt64
    if w != 0 then
      for b in [0:64] do
        if (w >>> b.toUInt64) &&& 1 != 0 then out := out.push (base + b)
    y := y >>> 64
    base := base + 64
  return out.toList

/-- The exclusive or of the rows selected by the set bits of `mask`. -/
def combine (mask : Nat) (rows : Array Nat) : Nat :=
  (bits mask).foldl (fun acc i => acc ^^^ rows[i]!) 0

/-- The parity of a 64-bit word. -/
def parity64 (w : UInt64) : Bool :=
  let w := w ^^^ (w >>> 32)
  let w := w ^^^ (w >>> 16)
  let w := w ^^^ (w >>> 8)
  let w := w ^^^ (w >>> 4)
  let w := w ^^^ (w >>> 2)
  let w := w ^^^ (w >>> 1)
  w &&& 1 == 1

/-- The number of set bits of `x`, mod 2 (the parity of the exclusive or of its 64-bit
words). -/
def parity (x : Nat) : Bool := Id.run do
  let mut acc : UInt64 := 0
  let mut y := x
  for _ in [0:x.log2 / 64 + 1] do
    acc := acc ^^^ (y % 2 ^ 64).toUInt64
    y := y >>> 64
  return parity64 acc

/-- The rows of the linear map `(c_0, …, c_{ncols-1}) ↦ (Σ c_j x^j) mod q`: row `i` is the mask
of the inputs that feed coefficient `i`. -/
def reductionRows (q ncols : Nat) : Array Nat := Id.run do
  let d := pdeg q
  let mut rows := Array.replicate d 0
  let mut cur := 1
  for j in [0:ncols] do
    for i in bits cur do
      rows := rows.set! i (rows[i]! ||| (1 <<< j))
    cur := pmod (cur <<< 1) q
  return rows

/-- The substitution `x ↦ x + 1` on polynomials of degree below `e`: row `i` selects the inputs
`j` of which `i` is a submask (Lucas). -/
def pascalRows (e : Nat) : Array Nat :=
  (Array.range e).map fun i =>
    (List.range e).foldl (fun acc j => if i &&& j == i then acc ||| (1 <<< j) else acc) 0

/-- A left inverse of injective rows over `ncols` columns, by Gauss–Jordan elimination with the
first unused pivot row for each column: row `c` of the result is a mask over the input rows
whose exclusive or is the unit vector `c`. Returns zero rows for a column without a pivot. -/
def leftInverse (rows : Array Nat) (ncols : Nat) : Array Nat := Id.run do
  let m := rows.size
  let mut work : Array (Nat × Nat) := (Array.range m).map fun i => (rows[i]!, 1 <<< i)
  let mut used := Array.replicate m false
  let mut pivOf : Array Nat := Array.replicate ncols 0
  for c in [0:ncols] do
    let mut piv : Option Nat := none
    for i in [0:m] do
      if piv.isNone && !used[i]! && work[i]!.1.testBit c then piv := some i
    match piv with
    | none => pure ()
    | some p =>
      used := used.set! p true
      pivOf := pivOf.set! c p
      let (pr, pt) := work[p]!
      for i in [0:m] do
        if i != p && work[i]!.1.testBit c then
          work := work.set! i (work[i]!.1 ^^^ pr, work[i]!.2 ^^^ pt)
  return (Array.range ncols).map fun c => work[pivOf[c]!]!.2

end FAEST.Crt
