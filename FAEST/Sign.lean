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
* `FAEST.sign` — signing with explicit randomness `ρ`.
-/

@[expose] public section

namespace FAEST

/-- The CRT tables of a parameter set, derived (`FAEST.Crt.deriveTables`). -/
def ParamSet.tables (p : ParamSet) : Option Crt.Tables :=
  (Crt.tableSpecOf p).bind Crt.deriveTables

/-- Whether the top `w_grind` bits of `chall_3` are zero. -/
def ParamSet.grindOk (p : ParamSet) (chall3 : ByteArray) : Bool :=
  slice (bitsOf chall3) (p.lambda - p.wGrind) p.wGrind = 0

/-- The bound on the grinding counter (the reference loops without one). -/
def grindFuel : Nat := 2 ^ 24

/-- The field elements as a byte string, `λ/8` bytes each. -/
def ParamSet.elemsBytes (p : ParamSet) (xs : Array Nat) : ByteArray :=
  xs.foldl (fun acc x => acc ++ bytesOf x (p.lambda / 8)) ByteArray.empty

/-- The opening for `chall_3`, if `chall_3` passes the grinding check: the check comes first, so a
rejected counter builds no opening. -/
def ParamSet.grindOpen (p : ParamSet) (bavc : Bavc) (chall3 : ByteArray) : Option ByteArray :=
  if p.grindOk chall3 then p.bavcOpen bavc (p.decodeChallenge chall3) else none

/-- Grinding with `H2_3` given as a function: from counter `ctr`, for at most `fuel` counters,
the first whose `chall_3 = H2_3(pre_3 ‖ ctr)` passes the grinding check and opens the
commitment; its opening, `chall_3` and the counter. -/
def ParamSet.grindWith (p : ParamSet) (hash11 : ByteArray → ByteArray) (bavc : Bavc)
    (pre3 : ByteArray) : ℕ → ℕ → Option (ByteArray × ByteArray × ℕ)
  | 0, _ => none
  | fuel + 1, ctr =>
    let chall3 := hash11 (pre3 ++ u32le ctr)
    match p.grindOpen bavc chall3 with
    | some decom => some (decom, chall3, ctr)
    | none => p.grindWith hash11 bavc pre3 fuel (ctr + 1)

/-- FAEST signing with the hashes `H_sep` given as functions `hash sep`. -/
def ParamSet.signWith (p : ParamSet) (t : Crt.Tables) (hash : ℕ → ByteArray → ByteArray) (sk msg rho : ByteArray) :
    Option ByteArray :=
  let lb := p.lambda / 8
  let owfIn := sk.extract 0 p.owfInputBytes
  let owfKey := sk.extract p.owfInputBytes (p.owfInputBytes + lb)
  let owfOut := owf p owfKey owfIn
  let witness := p.extendWitness owfKey owfIn
  let mu := hash 8 (owfIn ++ owfOut ++ msg)
  let h3 := hash 3 (owfKey ++ mu ++ rho)
  let rootKey := h3.extract 0 lb
  let ivPre := h3.extract lb (lb + ivBytes)
  let iv := hash 4 (ivPre ++ mu)
  let vc := p.voleCommitWith (hash 0) (hash 1) (hash 5) t rootKey iv
  let chall1 := hash 9 (mu ++ vc.bavc.h ++ vc.c ++ vc.cMult ++ ivPre)
  let uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0
  let uTilde := p.elemsBytes (p.voleHash chall1 (uBits ++ vc.uBar))
  let vTilde := p.elemsBytes (p.voleHash chall1 (vc.vRows ++ vc.vBar))
  let d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8)
  let chall2 := hash 10 (chall1 ++ uTilde ++ vTilde ++ d)
  let a := p.proveOwf witness vc.vRows vc.uBar vc.vBar owfIn owfOut chall2
  let a1toi := p.elemsBytes (a.extract 1 7)
  let pre3 := chall2 ++ bytesOf a[0]! lb ++ a1toi
  (p.grindWith (hash 11) vc.bavc pre3 grindFuel 0).map fun (decom, chall3, ctr) =>
    vc.c ++ vc.cMult ++ uTilde ++ d ++ a1toi ++ decom ++ chall3 ++ ivPre ++ u32le ctr

/-- FAEST signing of `msg` under the secret key `sk = owf_in ‖ owf_key`, with the CRT tables
`t` and the randomness `ρ`; `none` if the grinding counter runs past `grindFuel`. -/
def sign (p : ParamSet) (t : Crt.Tables) (sk msg rho : ByteArray) : Option ByteArray :=
  p.signWith t p.shakeHash sk msg rho

end FAEST
