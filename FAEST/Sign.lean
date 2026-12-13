/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.KeyGen
public import FAEST.Vole
public import FAEST.Witness
public import FAEST.Prover

/-!
# Signing

FAEST signing (specification Algorithm 7.2), as the reference computes it (`faest_impl.c`,
`faest_sign` at tag `v3.0.0`):

1. `μ = H2_0(owf_in ‖ owf_out ‖ msg)`; `(rootkey, iv_pre) = H3(owf_key ‖ μ ‖ ρ)`;
   `iv = H4(iv_pre ‖ μ)`;
2. the VOLE commitment (`FAEST.ParamSet.voleCommit`);
3. `chall_1 = H2_1(μ ‖ h ‖ c ‖ c_mult ‖ iv_pre)`, the VOLE hashes `ũ` and `Ṽ`, the masked
   witness `d = w ⊕ u`, `chall_2 = H2_2(chall_1 ‖ ũ ‖ Ṽ ‖ d)`;
4. the QuickSilver proof `ã_0, …, ã_6` (`FAEST.ParamSet.proveOwf`);
5. grinding: the least counter whose `chall_3 = H2_3(chall_2 ‖ ã_0 ‖ ã_1..6 ‖ ctr)` has its
   top `w_grind` bits zero and opens the commitment within `T_open` nodes;
6. the signature `c ‖ c_mult ‖ ũ ‖ d ‖ ã_1..6 ‖ decom ‖ chall_3 ‖ iv_pre ‖ ctr`.

## Main definitions

* `FAEST.ParamSet.tables` — the parameter set's CRT tables.
* `FAEST.ParamSet.decodeChallenge` — the hidden leaf of each small tree.
* `FAEST.sign` — signing with explicit randomness `ρ`.
-/

@[expose] public section

namespace FAEST

/-- The CRT tables of a parameter set, derived (`FAEST.Crt.deriveTables`). -/
def ParamSet.tables (p : ParamSet) : Option Crt.Tables :=
  (Crt.tableSpecOf p).bind Crt.deriveTables

/-- The hidden leaf of each small tree from `chall_3`: `k` bits for each of the first `τ₁`
trees, then `k - 1` bits for each other tree. -/
def ParamSet.decodeChallenge (p : ParamSet) (chall3 : ByteArray) : Array Nat :=
  let x := bitsOf chall3
  (Array.range p.tau).map fun i =>
    let lo := if i < p.tau1 then i * p.k else p.tau1 * p.k + (i - p.tau1) * (p.k - 1)
    slice x lo (p.depth i)

/-- Whether the top `w_grind` bits of `chall_3` are zero. -/
def ParamSet.grindOk (p : ParamSet) (chall3 : ByteArray) : Bool :=
  slice (bitsOf chall3) (p.lambda - p.wGrind) p.wGrind = 0

/-- The bound on the grinding counter (the reference loops without one). -/
def grindFuel : Nat := 2 ^ 24

/-- The field elements as a byte string, `λ/8` bytes each. -/
def ParamSet.elemsBytes (p : ParamSet) (xs : Array Nat) : ByteArray :=
  xs.foldl (fun acc x => acc ++ bytesOf x (p.lambda / 8)) ByteArray.empty

/-- FAEST signing of `msg` under the secret key `sk = owf_in ‖ owf_key`, with the CRT tables
`t` and the randomness `ρ`; `none` if the grinding counter runs past `grindFuel`. -/
def sign (p : ParamSet) (t : Crt.Tables) (sk msg rho : ByteArray) : Option ByteArray :=
  Id.run do
    let lb := p.lambda / 8
    let owfIn := sk.extract 0 p.owfInputBytes
    let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
    let owfOut := owf p owfKey owfIn
    let witness := p.extendWitness owfKey owfIn
    let mu := p.hash (owfIn ++ owfOut ++ msg) 8 (2 * lb)
    let h3 := p.hash (owfKey ++ mu ++ rho) 3 (lb + ivBytes)
    let rootKey := h3.extract 0 lb
    let ivPre := h3.extract lb (lb + ivBytes)
    let iv := p.hash (ivPre ++ mu) 4 ivBytes
    let vc := p.voleCommit t rootKey iv
    let chall1 := p.hash (mu ++ vc.bavc.h ++ vc.c ++ vc.cMult ++ ivPre) 9 (8 * lb + 8)
    let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
    let uTilde := p.elemsBytes (p.voleHash chall1 (uBits ++ vc.uBar))
    let vTilde := p.elemsBytes (p.voleHash chall1 (vc.vRows ++ vc.vBar))
    let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
    let chall2 := p.hash (chall1 ++ uTilde ++ vTilde ++ d) 10 (3 * lb + 8)
    let a := p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut chall2
    let a1toi := p.elemsBytes (a.extract 1 7)
    let pre3 := chall2 ++ bytesOf a[0]! lb ++ a1toi
    for ctr in [0:grindFuel] do
      let chall3 := p.hash (pre3 ++ u32le ctr) 11 lb
      if p.grindOk chall3 then
        if let some decom := p.bavcOpen vc.bavc (p.decodeChallenge chall3) then
          return some (vc.c ++ vc.cMult ++ uTilde ++ d ++ a1toi ++ decom ++ chall3 ++ ivPre ++
            u32le ctr)
    return none

end FAEST
