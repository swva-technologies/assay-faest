import FAEST

/-!
# The CRT multiplication tables against the reference

`lake exe crt_tables` derives the eight table sets of `VOLECommit` (`FAEST.Crt.deriveTables`)
and checks, for each,

* that every word equals the reference's header `kat/reference/tables/tables_<name>.h`
  (fetched from the pinned round-3 package by `scripts/fetch_kat.sh`), in the header's order;
* that the stored `W_CRT` is the CRT lift of the tree moduli (`Tables.crtLiftHolds`);
* that the tables compute `u · Δ mod p` on every basis pair (`Tables.basisIdentityHolds`);

and, for every parameter set, that its tables have one gate per bit of `c_mult` and one tree
modulus per small tree, of the tree's depth (`FAEST.ParamSet.tableShapeHolds`).
-/

open FAEST.Crt

/-- The 64-bit words of a reference header: every `0x…ULL` literal, in order. -/
def headerWords (text : String) : List Nat :=
  ((text.splitOn "0x").drop 1).filterMap fun t =>
    let hex := t.takeWhile Char.isHexDigit
    if (t.drop hex.positions.length).startsWith "ULL" then
      some (hex.foldl (fun acc c =>
        acc * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10))
        0)
    else none

def main : IO UInt32 := do
  let algs := buildAlgs placeBound
  let mut failures := 0
  for s in tableSpecs do
    let path : System.FilePath := "kat/reference/tables" / s!"tables_{s.name}.h"
    let ref := headerWords (← IO.FS.readFile path)
    let t0 ← IO.monoMsNow
    match deriveTablesWith algs s with
    | none =>
      IO.println s!"{s.name}: FAIL (no set of places reaches degree λ - 1)"
      failures := failures + 1
    | some t =>
      let words := t.words
      let t1 ← IO.monoMsNow
      IO.println s!"{s.name}: derived {words.length} words in {t1 - t0} ms"
      let same := words == ref
      let lift := t.crtLiftHolds
      let identity := t.basisIdentityHolds (fieldModulus s.lam)
      let ok := same && lift && identity
      let t2 ← IO.monoMsNow
      IO.println s!"{s.name}: {if ok then "ok" else "FAIL"} ({t.f.size} gates, {words.length} words; reference words {if same then "equal" else "differ"}, CRT lift {lift}, basis identity {identity}; checked in {t2 - t1} ms)"
      (← IO.getStdout).flush
      if !ok then failures := failures + 1
  IO.println s!"{tableSpecs.length - failures}/{tableSpecs.length} table sets match"
  let mut shapeFailures := 0
  for p in FAEST.allParamSets do
    let ok := match p.tables with
      | some t => p.tableShapeHolds t
      | none => false
    if !ok then
      IO.println s!"{p.name}: FAIL (table shape: gates, tree moduli and their degrees)"
      shapeFailures := shapeFailures + 1
  IO.println s!"{FAEST.allParamSets.length - shapeFailures}/{FAEST.allParamSets.length} parameter sets have the tables' shape"
  return if failures = 0 && shapeFailures = 0 then 0 else 1
