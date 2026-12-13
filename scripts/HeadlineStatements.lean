import FAEST

/-!
# Headline statement freeze

Each `example` restates a headline theorem of `FAEST` and proves it by the theorem itself.
If a pull request changes what a headline theorem claims, this file stops compiling, and the
edit to it is where reviewers see the change of claim. CI runs
`lake env lean scripts/HeadlineStatements.lean`. List each theorem of `docs/API_SURFACE.md`
here as it is proved.
-/

namespace FAEST

/-! ## Parameters -/

example :
    allParamSets.map (fun p => (p.ell, p.nLeafCom)) = table32.map fun t => (t.1, t.2.1) :=
  ell_eq_table

example :
    allParamSets.map (fun p => (p.pkBytes, p.sigBytes)) = table32.map (fun t => t.2.2) ∧
      ∀ p ∈ allParamSets, p.sigBits % 8 = 0 :=
  sizes_eq_table

example :
    allParamSets.map (fun p => (p.ell, p.lke, p.lenc, p.owfInputBytes, p.owfOutputBytes,
      p.pkBytes, p.skBytes, p.sigBytes)) = referenceSizes :=
  owf_eq_reference

example :
    allParamSets.map ParamSet.constraints =
      [1121, 1121, 1985, 1985, 2537, 2537, 721, 721, 1297, 1297, 2017, 2017] :=
  constraints_eq_table

end FAEST
