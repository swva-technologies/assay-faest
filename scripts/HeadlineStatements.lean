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

/-! ## The one-way function and key generation -/

example (p : ParamSet) (hp : p ∈ allParamSets) (key input : ByteArray)
    (hkey : key.size = p.lambda / 8) :
    (owf p key input).size = p.owfOutputBytes :=
  size_owf p hp key input hkey

example {σ : Type} (draw : σ → Nat → ByteArray × σ) (n fuel : Nat) (s : σ) (key : ByteArray)
    (s' : σ) (h : drawKey draw n fuel s = some (key, s')) :
    keyAccepted key = true :=
  keyAccepted_drawKey draw n fuel s key s' h

example (p : ParamSet) (hp : p ∈ allParamSets) (key input : ByteArray)
    (hkey : key.size = p.lambda / 8) (hinput : input.size = p.owfInputBytes) :
    (keysOf p key input).1.size = p.pkBytes ∧ (keysOf p key input).2.size = p.skBytes :=
  size_keysOf p hp key input hkey hinput

/-! ## The CRT multiplication tables -/

example : ∀ p ∈ allParamSets, (Crt.tableSpecOf p).isSome :=
  Crt.tableSpecOf_isSome

example : ∀ s ∈ Crt.tableSpecs,
    ((Crt.treeSpec s.lam s.tau s.wgrind).map fun (d, c) => d * c).sum = s.lam - s.wgrind ∧
      ((Crt.treeSpec s.lam s.tau s.wgrind).map (·.2)).sum = s.tau :=
  Crt.treeSpec_covers

/-! ## The fields -/

example (p : ParamSet) (hp : p ∈ allParamSets) : Irreducible p.field.modulus :=
  irreducible_field hp

example (p : ParamSet) (hp : p ∈ allParamSets) :
    letI := Fact.mk (irreducible_field hp)
    Nonempty (AdjoinRoot p.field.modulus ≃ₐ[ZMod 2] GaloisField 2 p.lambda) :=
  nonempty_algEquiv_galoisField hp

example (p : ParamSet) (hp : p ∈ allParamSets) :
    Polynomial.aeval (p.field.elem p.betaRoot) Assay.BinaryField.field8.modulus = 0 :=
  aeval_betaRoot hp

example (p : ParamSet) (hp : p ∈ allParamSets) (b : Nat) (hb : b < 256) :
    p.field.elem (p.byteCombineBits b) = byteEmbedding hp (Assay.BinaryField.field8.elem b) :=
  elem_byteCombineBits hp hb

example (p : ParamSet) (hp : p ∈ allParamSets) (a b : Nat) (ha : a < 256) (hb : b < 256)
    (h : p.byteCombineBits a = p.byteCombineBits b) : a = b :=
  byteCombineBits_injective hp ha hb h

example (p : ParamSet) (hp : p ∈ allParamSets) (a b : Nat) (ha : a < 256) (hb : b < 256) :
    p.field.elem (p.byteCombineBits (Assay.BinaryField.field8.mulBits a b)) =
      p.field.elem (p.byteCombineBits a) * p.field.elem (p.byteCombineBits b) :=
  elem_byteCombineBits_mul hp ha hb

example (p : ParamSet) (hp : p ∈ allParamSets) (b : Nat) (hb : b < 256) :
    p.field.elem (p.byteCombineSq (byteBits b)) = p.field.elem (p.byteCombineBits b) ^ 2 :=
  elem_byteCombineSq hp hb

example (p : ParamSet) (iv : ByteArray) (seeds : Array ByteArray) (i : ℕ)
    (hs : seeds.size = 2 ^ p.depth i) :
    Assay.Vole.natBits (p.convertToVole iv seeds i).1 =
        Assay.Vole.voleU (fun x : Fin (2 ^ p.depth i) => leafString p iv seeds i x) ∧
      (p.convertToVole iv seeds i).2.size = p.depth i ∧
      ∀ j : Fin (p.depth i), Assay.Vole.natBits (p.convertToVole iv seeds i).2[(j : ℕ)]! =
        Assay.Vole.voleV (Assay.Vole.leafLabel _)
          (fun x : Fin (2 ^ p.depth i) => leafString p iv seeds i x) j :=
  convertToVole_prover p iv seeds i hs

example (p : ParamSet) (iv : ByteArray) (pseeds vseeds : Array ByteArray) (chall3 c : ByteArray)
    (i : ℕ) (hi : i < p.tau) (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!)
    (d : ℕ) (hd : d < p.depth i) :
    Assay.Vole.natBits
        (p.verifierRows iv vseeds (p.decodeChallenge chall3) c)[∑ t ∈ Finset.range i, p.depth t + d]! =
      Assay.Vole.natBits (p.smallVoles iv pseeds).2[∑ t ∈ Finset.range i, p.depth t + d]! +
        Assay.Vole.bitZ ((bitsOf chall3).testBit (∑ t ∈ Finset.range i, p.depth t + d)) •
          (Assay.Vole.natBits (p.smallVoles iv pseeds).1[i]! +
            Assay.Vole.natBits (if i = 0 then 0
              else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))) :=
  verifierRows_decodeChallenge p iv pseeds vseeds chall3 c i hi hs hseeds d hd

example (p : ParamSet) (hp : p ∈ allParamSets) (t : Crt.Tables) (iv : ByteArray)
    (pseeds vseeds : Array ByteArray) (chall3 c : ByteArray)
    (hs : ∀ t < p.tau, p.leafOffset t + p.width t ≤ pseeds.size)
    (hseeds : ∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
      vseeds[p.leafOffset i + x]! = pseeds[p.leafOffset i + x]!)
    (hcons : ∀ i < p.tau, ∀ x < p.ell,
      ((p.smallVoles iv pseeds).1[i]! ^^^ (if i = 0 then 0
        else bitsOf (c.extract ((i - 1) * (p.ell / 8)) (i * (p.ell / 8))))).testBit x =
        (p.smallVoles iv pseeds).1[0]!.testBit x)
    (x : ℕ) (hx : x < p.ell) :
    (p.liftColumns t (columnsOf (p.verifierRows iv vseeds (p.decodeChallenge chall3) c)
        p.ellHat))[x]! =
      (p.liftColumns t (columnsOf (p.smallVoles iv pseeds).2 p.ellHat))[x]! ^^^
        (if (p.smallVoles iv pseeds).1[0]!.testBit x then
          matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind))
            (p.lambda - p.wGrind) else 0) :=
  liftColumns_verifierRows p hp t iv pseeds vseeds chall3 c hs hseeds hcons x hx

-- The VOLE hash is Assay's polynomial-evaluation hash, element by element.
example {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (sd : ByteArray) {xs : Array Nat} {N : ℕ} (hN : 1 ≤ N) (hxs : xs.size = N + 4) (r : Fin 4) :
    p.field.elem (p.voleHash sd xs)[(r : ℕ)]! =
      Assay.Vole.hashF (Assay.Vole.polyHash (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
        (p.voleHashKey sd)) (fun i : Fin (N + 4) => p.field.elem xs[(i : ℕ)]!) r :=
  elem_voleHash hp sd hN hxs r

-- Over uniform challenge bytes, the VOLE hash sends a nonzero input to zero for few challenges.
example {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    [DecidableEq (AdjoinRoot p.field.modulus)] (N : ℕ) :
    Assay.Vole.CatchesNonzero (AdjoinRoot p.field.modulus)
      (fun c : p.Challenge => Assay.Vole.polyHash (N := N)
        (fun q : Fin 4 → AdjoinRoot p.field.modulus => q) (p.voleHashKey c.1))
      ((N - 1) * 2 ^ (4 * p.lambda) * 2 ^ (8 * (3 * (p.lambda / 8) + 8)) +
        2 ^ p.lambda * 2 ^ (8 * (3 * (p.lambda / 8) + 8))) :=
  catchesNonzero_voleHashChallenge hp N

-- The points s_1, ..., s_4 are independent, and with their randomness the share is about 2^-4λ.
example {p : ParamSet} (hp : p ∈ allParamSets) : Function.Injective p.restPoints :=
  restPoints_injective hp

example {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    [DecidableEq (AdjoinRoot p.field.modulus)] (N : ℕ) :
    Assay.Vole.CatchesNonzero (AdjoinRoot p.field.modulus)
      (fun c : p.Challenge => Assay.Vole.polyHash (N := N)
        (fun q : Fin 4 → AdjoinRoot p.field.modulus => q) (p.voleHashKey c.1))
      ((N - 1) * 2 ^ (4 * p.lambda) * (N - 1) ^ 4 +
        2 ^ p.lambda * 2 ^ (8 * (3 * (p.lambda / 8) + 8))) :=
  catchesNonzero_voleHashChallenge_points hp N

-- The ZK hash batches the coefficient vectors by the two-point vector of chall_2.
example {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (r : p.ChallengeRest) (vs : List (Array Nat)) (x1 : Array Nat) {d : ℕ} (hd : d < 7) :
    p.field.elem (((p.zkHashInit r.1).updateAll vs).finalize x1)[d]! =
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][d]! +
        p.field.elem x1[d]! :=
  elem_finalize_updateAll hp r vs x1 hd

-- Few challenges chall_2 cancel a nonzero vector of n coefficients.
example {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)] (n : ℕ) :
    Assay.Vole.BatchesNonzero (p.zkBatch n)
      ((n - 1) * 2 ^ (2 * p.lambda) * 2 ^ 64 + 2 ^ (2 * p.lambda) * 2 ^ 64) :=
  batchesNonzero_zkBatch hp n

-- Every sink takes the same constraint list.
example (p : ParamSet) {σ : Type} (ctx : ProverCtx) (s : ConstraintSink σ) (z : σ) (w : Wires)
    (owfIn owfOut : ByteArray) :
    p.owfConstraints ctx s z w owfIn owfOut = s.feed z (p.owfConstraintList ctx w owfIn owfOut) :=
  p.owfConstraints_eq_feed ctx s z w owfIn owfOut

-- The prover's coefficients: the batched coefficient vectors plus the mask polynomial.
example {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (r : p.ChallengeRest) (witness : ByteArray) (tags uBar vBar : Array Nat)
    (owfIn owfOut : ByteArray) {d : ℕ} (hd : d < 7) :
    let vs := (p.constraintList p.proverCtx (p.proverWires witness tags) owfIn owfOut).map
      coeffVector
    p.field.elem (p.proveOwf witness tags uBar vBar owfIn owfOut r.1)[d]! =
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][d]! +
        (Assay.Vole.maskPoly p.maskRows
          (fun i => p.field.elem vBar[(i : ℕ)]!) (fun i => p.field.elem uBar[(i : ℕ)]!)).coeff d :=
  elem_proveOwf hp r witness tags uBar vBar owfIn owfOut hd

-- The verifier's check: Σ ã_i Δ^i is the batched constraint values plus the masks at Δ.
example {p : ParamSet} (hp : p ∈ allParamSets) [Fact (Irreducible p.field.modulus)]
    (r : p.ChallengeRest) (d : ByteArray) (qRows qBar : Array Nat) (delta : Nat)
    (owfIn owfOut a1toi : ByteArray) (a0 : AdjoinRoot p.field.modulus) :
    let vs := (p.constraintList p.proverCtx (p.verifierWires d qRows) owfIn owfOut).map
      (valueVector p.field delta (p.field.pow delta 5))
    p.field.elem (p.verifyOwf d qRows qBar delta owfIn owfOut r.1 a1toi) = a0 ↔
      ∑ j : Fin vs.length, p.zkBatch vs.length r j * p.field.elem vs[j][0]! +
          ∑ i ∈ Finset.range 6, p.field.elem qBar[i]! * p.field.elem delta ^ i =
        a0 + ∑ i ∈ Finset.range 6,
          p.field.elem (p.elemAt a1toi i) * p.field.elem delta ^ (i + 1) :=
  elem_verifyOwf_eq_iff hp r d qRows qBar delta owfIn owfOut a1toi a0

-- The round-by-round errors of FAEST's proof.
example {p : ParamSet} {X : Type} [Fintype X] (hp : p ∈ allParamSets) (n N : ℕ) :
    Assay.MultiRound.responseError X p.Challenge p.ChallengeRest (p.voleHashExceptions N)
        (p.zkBatchExceptions n) 7 0 =
        ((Fintype.card X ^ 3 * p.voleHashExceptions N : ℕ) : ENNReal) / 2 ^ (8 * p.lambda + 64) ∧
    Assay.MultiRound.responseError X p.Challenge p.ChallengeRest (p.voleHashExceptions N)
        (p.zkBatchExceptions n) 7 1 =
        1 / 2 ^ p.lambda + ((n * (n - 1) : ℕ) : ENNReal) / 2 ^ (p.lambda + 64) ∧
    Assay.MultiRound.responseError X p.Challenge p.ChallengeRest (p.voleHashExceptions N)
        (p.zkBatchExceptions n) 7 2 = 7 / (Fintype.card X : ENNReal) :=
  responseError_faest hp n N

-- EUF-NMA of FAEST's proof in the random-oracle model, generic in the constraints.
open Assay.MultiRound RoundByRound OracleComp in
example {p : ParamSet} [Fact (Irreducible p.field.modulus)]
    [Fintype (AdjoinRoot p.field.modulus)] [SampleableType p.Challenge]
    [SampleableType p.ChallengeRest] {N n : ℕ} {S X : Type} [Fintype X] [SampleableType X]
    (hp : p ∈ allParamSets)
    (f : S → Fin n → MvPolynomial (Fin (N + 4)) (AdjoinRoot p.field.modulus))
    (mask : S → Fin (7 - 1) → Fin (N + 4) → AdjoinRoot p.field.modulus)
    (ι : X → AdjoinRoot p.field.modulus)
    [DecidableEq (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).FSQuery]
    [∀ context message, Decidable
      ((responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).rejects context message)]
    (hf : ∀ s j, (f s j).totalDegree ≤ 7) (hι : Function.Injective ι)
    {PK M : Type} {r : PK → (Fin (N + 4) → AdjoinRoot p.field.modulus) → Bool}
    (hr : GenerableRelation PK (Fin (N + 4) → AdjoinRoot p.field.modulus) r)
    (statement : PK → M → S)
    (hrel : ∀ pk message w, Assay.Vole.Satisfies (K := AdjoinRoot p.field.modulus)
      (f (statement pk message)) w → r pk w = true)
    (forger : PK → OracleComp
      (unifSpec + (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).fsSpec)
      (M × (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι).FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← nmaExperiment (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι)
        hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (responseGames 7 (p.voleHashFamily N) (p.zkBatch n) f mask ι) r
            statement forger)}[b = true] +
        ((q + 3 : ℕ) : ENNReal) * ⨆ round, responseError X p.Challenge p.ChallengeRest
          (p.voleHashExceptions N) (p.zkBatchExceptions n) 7 round :=
  prEvent_nmaExperiment_faest_le hp f mask ι hf hι hr statement hrel forger hq

-- The verifier's VOLE is the response that the seeds off the hidden leaves commit to.
example {p : ParamSet} {t : Crt.Tables} {iv chall3 decom c cMult : ByteArray}
    {r : VoleReconstruction} (hr : p.voleReconstruct t iv chall3 decom c cMult = some r) :
    ∃ seeds, p.bavcReconstruct decom (p.decodeChallenge chall3) iv = some (r.h, seeds) ∧
      r.delta = matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda ∧
      ∀ seeds' : Array ByteArray,
        (∀ i < p.tau, ∀ x < 2 ^ p.depth i, x ≠ (p.decodeChallenge chall3)[i]! →
          seeds[p.leafOffset i + x]! = seeds'[p.leafOffset i + x]!) →
        (r.qRows, r.qBar) = p.voleResponse (p.shakeHash 5) t iv chall3 seeds' c cMult :=
  voleReconstruct_eq_some hr

-- For a fixed IV and tree, few values of uhash make a leaf commitment ambiguous.
open Classical in
example {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false) (iv : ByteArray) (i : ℕ) :
    (Finset.univ.filter fun u : {b : ByteArray // b.size = 3 * (p.lambda / 8)} =>
      ∃ r r' : {b : ByteArray // b.size = p.lambda / 8},
        (p.leafCommit r.1 iv u.1 i).1 ≠ (p.leafCommit r'.1 iv u.1 i).1 ∧
          (p.leafCommit r.1 iv u.1 i).2 = (p.leafCommit r'.1 iv u.1 i).2).card ≤
      2 ^ (2 * p.lambda) :=
  card_ambiguousUhash_le hp hem iv i

-- The extractor reads the seeds of an accepted reconstruction back from the known H1 queries.
example {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false)
    {hash0 hash1 : ByteArray → ByteArray} {known : Set ByteArray}
    {decom iv h : ByteArray} {hidden : Array ℕ} {seeds : Array ByteArray}
    (hr : p.bavcReconstructWith hash0 hash1 decom hidden iv = some (h, seeds))
    (hq : ∀ qs, p.bavcQueries hash0 hash1 decom hidden iv = some qs → ∀ x ∈ qs, x ∈ known)
    (hsize : ∀ x, (hash1 x).size = p.h1Bytes) (hinj : Set.InjOn hash1 known)
    (hdecom : p.tau * p.comBytes ≤ decom.size)
    (hamb : ∀ i < p.tau, ∀ r r' : ByteArray, r.size = p.lambda / 8 → r'.size = p.lambda / 8 →
      (p.leafCommit r iv (hash0 iv) i).2 = (p.leafCommit r' iv (hash0 iv) i).2 →
        (p.leafCommit r iv (hash0 iv) i).1 = (p.leafCommit r' iv (hash0 iv) i).1)
    {i j : ℕ} (hi : i < p.tau) (hj : j < p.width i) (hji : j ≠ hidden[i]!) :
    p.extractedSeed known hash1 h iv (hash0 iv) i j = some seeds[p.leafOffset i + j]! :=
  extractedSeed_eq hp hem hr hq hsize hinj hdecom hamb hi hj hji

-- An accepted reconstruction is the extracted response at its challenge.
example {p : ParamSet} (hp : p ∈ allParamSets)
    {hash0 hash1 hash5 : ByteArray → ByteArray} {known : Set ByteArray} {t : Crt.Tables}
    {iv chall3 decom c cMult : ByteArray} {r : VoleReconstruction}
    (hr : p.voleReconstructWith hash0 hash1 hash5 t iv chall3 decom c cMult = some r)
    (hq : ∀ qs, p.bavcQueries hash0 hash1 decom (p.decodeChallenge chall3) iv = some qs →
      ∀ x ∈ qs, x ∈ known)
    (hsize : ∀ x, (hash1 x).size = p.h1Bytes) (hinj : Set.InjOn hash1 known)
    (hdecom : p.tau * p.comBytes ≤ decom.size)
    (hamb : ∀ i < p.tau, ∀ r r' : ByteArray, r.size = p.lambda / 8 → r'.size = p.lambda / 8 →
      (p.leafCommit r iv (hash0 iv) i).2 = (p.leafCommit r' iv (hash0 iv) i).2 →
        (p.leafCommit r iv (hash0 iv) i).1 = (p.leafCommit r' iv (hash0 iv) i).1) :
    p.extractedResponse hash5 t known hash1 r.h iv (hash0 iv) c cMult chall3 =
      some (r.qRows, r.qBar) :=
  extractedResponse_eq hp hr hq hsize hinj hdecom hamb

-- Extractable binding with random oracles: a break has probability at most
-- (τ + 1) Q² / 2^(2λ) + Q τ / 2^λ.
open OracleSpec OracleComp ENNReal in
example {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = false) {σ : Type}
    (adv : BindingAdversary p σ) (hash5 : ByteArray → ByteArray) (t : Crt.Tables) {qc qo : ℕ}
    (hc : IsQueryBoundP adv.commit (fun t => t.isRight = true) qc)
    (ho : ∀ st, IsQueryBoundP (adv.opening st) (fun t => t.isRight = true) qo) :
    Pr{let z ← adv.experiment}[p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      (p.tau + 1) * ((qc + qo + p.tau + 4 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
        ((qc + qo + p.tau + 4 : ℕ) : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹) :=
  prEvent_bindingBreak_le hp hem adv hash5 t hc ho

-- In every parameter set, with no ambiguous leaf commitment among the known inputs (no
-- condition on H0), an accepted reconstruction is the extracted response.
example {p : ParamSet} (hp : p ∈ allParamSets)
    {hash0 hash1 hash5 : ByteArray → ByteArray} {known : Set ByteArray} {t : Crt.Tables}
    {iv chall3 decom c cMult : ByteArray} {r : VoleReconstruction}
    (hr : p.voleReconstructWith hash0 hash1 hash5 t iv chall3 decom c cMult = some r)
    (hq : ∀ qs, p.bavcQueries hash0 hash1 decom (p.decodeChallenge chall3) iv = some qs →
      ∀ x ∈ qs, x ∈ known)
    (hsize : ∀ x, (hash1 x).size = p.h1Bytes) (hinj : Set.InjOn hash1 known)
    (hdecom : p.tau * p.comBytes ≤ decom.size)
    (hamb : ¬ p.LeafAmbiguous known iv (hash0 iv)) :
    p.extractedResponse hash5 t known hash1 r.h iv (hash0 iv) c cMult chall3 =
      some (r.qRows, r.qBar) :=
  extractedResponse_eq_of_not_leafAmbiguous hp hr hq hsize hinj hdecom hamb

-- Extractable binding of the FAEST-EM VOLE commitment: (τ + 1) Q² / 2^(2λ) plus the named
-- almost-injectivity adversary's success (spec Definition 10.13).
open OracleSpec OracleComp ENNReal in
example {p : ParamSet} (hp : p ∈ allParamSets) (hem : p.em = true) {σ : Type}
    (adv : BindingAdversary p σ) (hash5 : ByteArray → ByteArray) (t : Crt.Tables) {qc qo : ℕ}
    (hc : IsQueryBoundP adv.commit (fun t => t.isRight = true) qc)
    (ho : ∀ st, IsQueryBoundP (adv.opening st) (fun t => t.isRight = true) qo) :
    Pr{let z ← adv.experiment}[p.BindingBreak hash5 t z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2] ≤
      (p.tau + 1) * ((qc + qo + p.tau + 4 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
        Pr{let z ← adv.injectivityAdversary}[p.InjectivityWin z] :=
  prEvent_bindingBreak_le_em hp hem adv hash5 t hc ho

-- The one-way function's constraints hold on wires of bits exactly when every constraint
-- polynomial vanishes at the bits.
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets) {w : Wires}
    (hv : w.val.size = p.ell) (ht : w.tag.size = p.ell) (hb : ∀ i : ℕ, w.val[i]! ≤ 1)
    (owfIn owfOut : ByteArray) :
    p.owfConstraints p.proverCtx (holdsSink p.field) True w owfIn owfOut ↔
      ∀ j, MvPolynomial.eval (fun i : Fin p.ell => p.field.elem w.val[i.1]!)
        (p.constraintPolys owfIn owfOut j) = 0 :=
  ParamSet.owfConstraints_holds_iff_eval hp hv ht hb owfIn owfOut

-- Every constraint polynomial has total degree at most 7.
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    (x y : ByteArray) (j : Fin (p.constraintCount x y)) :
    (p.constraintPolys x y j).totalDegree ≤ 7 :=
  ParamSet.totalDegree_constraintPolys_le hp x y j

-- Soundness of the circuit: a binary witness at which every constraint polynomial vanishes holds
-- a key that the one-way function maps from the input to the output.
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    (x y : ByteArray) (hx : x.size = 4 * p.nst) (hy : y.size = 4 * p.nst * p.beta)
    (w : Fin p.ell → AdjoinRoot p.field.modulus) (hbin : ∀ i, w i = 0 ∨ w i = 1)
    (h : ∀ j, MvPolynomial.eval w (p.constraintPolys x y j) = 0) :
    owf p (p.witnessKey w) x = y :=
  ParamSet.owf_witnessKey hp x y hx hy w hbin h

-- Completeness of the circuit: the bits of the extended witness of an accepted key satisfy every
-- constraint polynomial for the input and the one-way function's output.
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    {key x : ByteArray} (hkey : key.size = p.lambda / 8) (hx : x.size = p.owfInputBytes)
    (hacc : keyAccepted key = true) :
    Assay.Vole.Satisfies (K := AdjoinRoot p.field.modulus) (p.constraintPolys x (owf p key x))
      (p.extendedBits key x) :=
  ParamSet.satisfies_extendedBits hp hkey hx hacc
-- The derived tables pass the lift check: the tree moduli are distinct irreducibles.
example {p : ParamSet} {t : Crt.Tables} (htab : p.tables = some t) : t.crtLiftHolds = true :=
  ParamSet.crtLiftHolds_tables htab

-- The derived tables compute the product of `F_{2^λ}`: `Tables.mul u Δ'` is `u · (W_CRT · Δ')`.
example {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables} (htab : p.tables = some t)
    {u d : ℕ} (hu : u < 2 ^ p.lambda) (hd : d < 2 ^ (p.lambda - p.wGrind)) :
    p.field.elem (t.mul u d) = p.field.elem u * p.field.elem (matMulTbl t.wCrt d p.lambda) :=
  elem_tables_mul hp htab hu hd

-- The derived tree moduli: one per small tree, of the tree's depth.
example {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables} (htab : p.tables = some t) :
    t.moduli.size = p.tau ∧ ∀ k < p.tau, Crt.pdeg t.moduli[k]! = p.depth k :=
  tables_moduli_shape hp htab

-- The table code's irreducibility test is correct (Rabin's test).
example {f : ℕ} (h : Crt.isIrreducible f = true) : Irreducible (Assay.toPoly f) :=
  Crt.irreducible_of_isIrreducible h

-- The CRT lift makes the key map injective on the grinding-valid challenges.
example {p : ParamSet} (hp : p ∈ allParamSets) {t : Crt.Tables} (htab : p.tables = some t) :
    Function.Injective (p.deltaKey t) :=
  deltaKey_injective hp htab

-- There are 2^(λ - w_grind) grinding-valid challenges.
example {p : ParamSet} (hp : p ∈ allParamSets) :
    Fintype.card p.GrindChallenge = 2 ^ (p.lambda - p.wGrind) :=
  card_grindChallenge hp

-- On grinding-valid challenges the raw key map (a bijection onto the field) is the verifier's key.
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    {t : Crt.Tables} (htab : p.tables = some t) (c : p.RawChallenge) (hc : p.grindOk c.1 = true) :
    p.rawKey hp t c = p.deltaKey t ⟨c, hc⟩ :=
  rawKey_eq_deltaKey hp htab c hc

example {p : ParamSet} (hp : p ∈ allParamSets) : Fintype.card p.RawChallenge = 2 ^ p.lambda :=
  card_rawChallenge hp

/-! ## The byte-level verifier as the protocol's check -/

-- `verify` is the verifier with SHAKE as its hash functions.
example (p : ParamSet) (t : Crt.Tables) (pk msg sig : ByteArray) :
    verify p t pk msg sig =
      p.verifyWith t (fun sep x => p.hash x sep (p.hashLen sep)) pk msg sig :=
  verify_eq_verifyWith p t pk msg sig

-- An accepted signature is an accepting transcript of the response protocol at `rawKey chall_3`.
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    {t : Crt.Tables} (htab : p.tables = some t) {hash : ℕ → ByteArray → ByteArray}
    (hsize : ∀ x, (hash 10 x).size = 3 * (p.lambda / 8) + 8) {pk msg sig : ByteArray}
    (h : p.verifyWith t hash pk msg sig = true) :
    ∃ (hs : (p.sigFields sig).chall3.size = p.lambda / 8) (vr : VoleReconstruction),
      p.grindOk (p.sigFields sig).chall3 = true ∧
      p.voleReconstructWith (hash 0) (hash 1) (hash 5) t
          (p.verifierIv hash (p.verifierMu hash pk msg) (p.sigFields sig))
          (p.sigFields sig).chall3 (p.sigFields sig).decom (p.sigFields sig).c
          (p.sigFields sig).cMult = some vr ∧
      let chall1 := p.verifierChall1 hash (p.verifierMu hash pk msg) vr.h (p.sigFields sig)
      let chall2 := p.verifierChall2 hash chall1 vr (p.sigFields sig)
      let a0 := p.verifierA0 pk chall2 vr (p.sigFields sig)
      hash 11 (chall2 ++ bytesOf a0 (p.lambda / 8) ++ (p.sigFields sig).a1toi ++
          (p.sigFields sig).ctr) = (p.sigFields sig).chall3 ∧
      Assay.Vole.ResponseAccepts (d := 7) (p.transcriptConstraints (p.pkIn pk) (p.pkOut pk))
        (Assay.Vole.polyHash (fun q : Fin 4 → AdjoinRoot p.field.modulus => q)
          (p.voleHashKey chall1))
        (p.zkBatch _ ⟨chall2, hsize _⟩) p.transcriptMasks
        (fun _ => some (p.keyVector vr.qRows vr.qBar)) (p.hashValues (p.sigFields sig).uTilde)
        (p.hashValues (p.verifierDHash chall1 vr (p.sigFields sig).uTilde))
        (p.correction (p.sigFields sig).d) (p.checkCoefficients a0 (p.sigFields sig).a1toi)
        (p.rawKey hp t) ⟨(p.sigFields sig).chall3, hs⟩ :=
  verifyWith_accepts hp htab hsize h

/-! ## EUF-NMA of the byte-level signatures -/

open OracleSpec OracleComp RoundByRound Assay Assay.MultiRound Assay.RandomOracle ENNReal in
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    (t : Crt.Tables) (hem : p.em = false) (htab : p.tables = some t)
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.owfRelation)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← byteNmaExperiment p hash5 t hr.gen forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) p.owfRelation (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t forger pk))}[
              b = true] +
        ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
          p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
            (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            (2 * (2 ^ p.lambda)⁻¹)) +
        ((p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹ +
          ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) * (p.tau * (2 ^ p.lambda)⁻¹)) :=
  prEvent_byteNmaExperiment_le_owf hp hash5 t hem htab hr forger hq

-- EUF-NMA of FAEST-EM: key recovery for E_x(k) ⊕ k, and the binding term with the named
-- almost-injectivity adversary in place of the H0 term.
open OracleSpec OracleComp RoundByRound Assay Assay.MultiRound Assay.RandomOracle ENNReal in
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hp : p ∈ allParamSets)
    (t : Crt.Tables) (hem : p.em = true) (htab : p.tables = some t)
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.emRelation)
    (forger : ByteArray → OracleComp (unifSpec + p.byteSpec) (ByteArray × ByteArray)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← byteNmaExperiment p hash5 t hr.gen forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (p.byteGames hp t) p.emRelation (fun pk (_ : ByteArray) => pk)
            fun pk => (p.byteGames hp t).chainAdversary (p.chainForger hp hash5 t forger pk))}[
              b = true] +
        ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (⨆ round, responseError p.RawChallenge
          p.Challenge p.ChallengeRest (p.voleHashExceptions (p.ell + 6))
            (p.zkBatchExceptions p.byteCount) 7 round) +
        (((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * (2 ^ p.lambda)⁻¹ +
          ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) * ((4 * (q + (p.tau + 7)) + 3 : ℕ) : ℝ≥0∞) *
            (2 * (2 ^ p.lambda)⁻¹)) +
        (Pr{let z ← p.nmaInjectivityAdversary hash5 t hr.gen forger}[p.InjectivityWin z] +
          (p.tau + 1) * ((4 * (q + (p.tau + 7)) : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ (2 * p.lambda))⁻¹) :=
  prEvent_byteNmaExperiment_le_em_owf hp hash5 t hem htab hr forger hq

-- In FAEST-EM the one-way function's relation is E_x(k) ⊕ k = y.
example {p : ParamSet} [Fact (Irreducible p.field.modulus)] (hem : p.em = true) :
    p.owfRelation = p.emRelation :=
  owfRelation_eq_emRelation hem

/-! ## EUF-CMA of the byte-level signatures, under the signing simulator assumption -/

open OracleSpec OracleComp Assay.RandomOracle ENNReal in
example (p : ParamSet) (t : Crt.Tables) (gen : ProbComp (ByteArray × ByteArray))
    (adv : SignatureAlg.UnforgeableAdversary (p.byteSigAlg hash5 t gen)) {N qH qH3 : ℕ} {ε : ℝ≥0∞}
    (hN : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSignQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) N)
    (hH3 : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => isSaltedCmaQuery p.byteSpec p.RandValue ByteArray ByteArray q = true) qH3)
    (hH : ∀ pk, IsQueryBoundP (adv.main pk)
      (fun q => cmaHashQuery p.cmaSpec ByteArray ByteArray q = true) qH)
    (hsim : 𝒟[cmaExperiment gen (p.verifyCma hash5 t) (p.signerOn hash5 t p.progSignImpl) adv.main]
        {true} ≤
      Pr{let b ← signerGame gen (fun pk _ => progSigner (p.simSign hash5 t pk)) adv.main
          (forgeryJudge (p.verifyCma hash5 t))}[b = true] + ε) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaSpec) adv ≤
      Pr{let b ← byteNmaExperiment p hash5 t gen
          (fun pk => (·.1) <$> overlayForger (p.simSign hash5 t pk) (adv.main pk))}[b = true] +
        ((qH + N * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost + ε +
        (N * qH + N.choose 2 * (2 + grindFuel : ℕ)) * p.programCost +
        (qH3 * (2 * N / 256 ^ (p.lambda / 8)) + N.choose 2 / 256 ^ (p.lambda / 8)) :=
  p.unforgeableAdvantage_le_byteNma hash5 t gen adv hN hH3 hH hsim

-- The programming signer draws its grinding challenges first, in distribution.
example (p : ParamSet) (t : Crt.Tables) (pk sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    p.signerOn hash5 t p.progSignImpl pk sk msg c =ᵈ p.grindFirstSigner hash5 t pk sk msg c :=
  p.signerOn_progSignImpl_evalDistEq hash5 t pk sk msg c

-- The programming signer (grinding drawn first) samples the GGM tree's view.
open OracleSpec OracleComp Assay.RandomOracle in
example (p : ParamSet) (t : Crt.Tables) (hp : p ∈ allParamSets)
    (pk sk msg : ByteArray) (c : p.cmaSpec.QueryCache) :
    p.grindFirstSigner hash5 t pk sk msg c =ᵈ
      samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
        (fun _ sk _ s V => p.treeSignerFinish hash5 t sk s V) p.treeView pk sk msg c :=
  p.grindFirstSigner_evalDistEq hash5 t hp pk sk msg c

-- The GGM paths to the hidden leaves and the hidden seeds are pseudorandom, for the signer.
open OracleSpec OracleComp Assay.RandomOracle ENNReal in
example (p : ParamSet) (t : Crt.Tables) (hp : p ∈ allParamSets)
    {α : Type} (keygen : ProbComp (ByteArray × ByteArray))
    (main : ByteArray → OracleComp ((unifSpec + p.cmaSpec) + (ByteArray →ₒ ByteArray)) α)
    (judge : ByteArray → α → QueryLog (ByteArray →ₒ ByteArray) →
      OracleComp (unifSpec + p.cmaSpec) Bool) (D : ℕ) :
    Pr{let b ← signerGame keygen (p.grindFirstSigner hash5 t) main judge}[b = true] ≤
      Pr{let b ← signerGame keygen
          (samplingSigner (fun _ sk msg c => p.treeSignerStart sk msg c)
            (fun _ sk _ s V => p.treeSignerFinish hash5 t sk s V) (p.treeViewHybrid D))
          main judge}[b = true] +
        ∑ d ∈ Finset.range D, chalAdvantage (keyedReal p.prgAt) (keyedIdeal idealBytes)
          (simulateQ (chalRelay (KeyedTree.treeRelay
            (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) idealBytes d))
            (signerReduction keygen (fun _ sk msg c => p.treeSignerStart sk msg c)
              (fun _ sk _ s V => p.treeSignerFinish hash5 t sk s V) main judge)) :=
  p.signerGame_grindFirstSigner_le hash5 t hp keygen main judge D

-- EUF-CMA with `H5` as a random oracle, reduced to two named key-recovery solvers (no simulator
-- assumption).
open OracleSpec OracleComp Assay.RandomOracle ENNReal in
example (p : ParamSet) (t : Crt.Tables) (hp : p ∈ allParamSets) (hem : p.em = false)
    (htab : p.tables = some t)
    (hgates : t.f.size = p.nMult) [Fact (Irreducible p.field.modulus)]
    (gen : ProbComp (ByteArray × ByteArray)) (key0 : ByteArray)
    (hkey0 : key0.size = p.lambda / 8)
    (hgen : ∀ keys ∈ support gen, keys.2.size = p.owfInputBytes + p.lambda / 8 ∧
      keyAccepted (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true ∧
      (p.extendWitness (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
        (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      (p.extendWitness key0 (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      keys.1 = keys.2.extract 0 p.owfInputBytes ++ owf p (keys.2.extract p.owfInputBytes
        (p.owfInputBytes + p.lambda / 8)) (keys.2.extract 0 p.owfInputBytes))
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.owfRelation)
    (hpk : Prod.fst <$> hr.gen = Prod.fst <$> gen)
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldSignQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldHashQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qH)
    {D : ℕ} (hD : 4 * p.leaves ≤ 2 ^ D) :
    Pr{let b ← p.h5CmaExperiment t gen main}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr (p.h5KfSolver t hp D key0 main)}[b = true] +
        Pr{let b ← hardRelationExperiment hr (p.overlapSolver t D key0 main)}[b = true] +
        ∑ d ∈ Finset.range D, chalAdvantage (keyedReal p.prgAt) (keyedIdeal idealBytes)
          (simulateQ (chalRelay (KeyedTree.treeRelay
            (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) idealBytes d))
            (p.h5SignerReduction t gen main)) +
        p.byteNmaError (qH + qS * (p.tau + 6)) +
        ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost +
        2 * ((qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost) +
        (qH * (2 * qS / 256 ^ (p.lambda / 8)) + qS.choose 2 / 256 ^ (p.lambda / 8)) +
        (qS * qH + qS.choose 2 * 2) * (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹ +
        qS * (2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹) :=
  p.prEvent_h5CmaExperiment_le t hp hem htab hgates gen key0 hkey0 hgen hr hpk main hS hH
    hD

-- EUF-CMA of the FAEST-EM sets with `H5` as a random oracle, reduced to EM key recovery
-- (`E_x(k) ⊕ k = y`) by two named solvers, and the PRG's almost-injectivity game.
open OracleSpec OracleComp Assay.RandomOracle ENNReal in
example (p : ParamSet) (t : Crt.Tables) (hp : p ∈ allParamSets) (hem : p.em = true)
    (htab : p.tables = some t)
    (hgates : t.f.size = p.nMult) [Fact (Irreducible p.field.modulus)]
    (gen : ProbComp (ByteArray × ByteArray)) (key0 : ByteArray)
    (hkey0 : key0.size = p.lambda / 8)
    (hgen : ∀ keys ∈ support gen, keys.2.size = p.owfInputBytes + p.lambda / 8 ∧
      keyAccepted (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8)) = true ∧
      (p.extendWitness (keys.2.extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8))
        (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      (p.extendWitness key0 (keys.2.extract 0 p.owfInputBytes)).size = p.ell / 8 ∧
      keys.1 = keys.2.extract 0 p.owfInputBytes ++ owf p (keys.2.extract p.owfInputBytes
        (p.owfInputBytes + p.lambda / 8)) (keys.2.extract 0 p.owfInputBytes))
    (hr : GenerableRelation ByteArray (p.byteGames hp t).Witness p.emRelation)
    (hpk : Prod.fst <$> hr.gen = Prod.fst <$> gen)
    (main : ByteArray → OracleComp ((unifSpec + (p.cmaSpec + p.h5Spec)) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldSignQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (IsWorldHashQuery p.cmaSpec ByteArray ByteArray p.H5In H5Out) qH)
    {D : ℕ} (hD : 4 * p.leaves ≤ 2 ^ D) :
    Pr{let b ← p.h5CmaExperiment t gen main}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr (p.h5KfSolver t hp D key0 main)}[b = true] +
        Pr{let b ← hardRelationExperiment hr (p.overlapSolver t D key0 main)}[b = true] +
        ∑ d ∈ Finset.range D, chalAdvantage (keyedReal p.prgAt) (keyedIdeal idealBytes)
          (simulateQ (chalRelay (KeyedTree.treeRelay
            (fun z : ByteArray × Array ℕ × ByteArray => p.ggmTree z.1 z.2.1 z.2.2) idealBytes d))
            (p.h5SignerReduction t gen main)) +
        Pr{let z ← p.h5InjectivityAdversary t gen D key0 main}[p.InjectivityWin z] +
        p.byteNmaErrorEm (qH + qS * (p.tau + 6)) +
        ((qH + qS * 3 + 3 : ℕ) : ℝ≥0∞) ^ 2 * p.collisionCost +
        2 * ((qS * qH + qS.choose 2 * (2 + grindFuel : ℕ)) * p.programCost) +
        (qH * (2 * qS / 256 ^ (p.lambda / 8)) + qS.choose 2 / 256 ^ (p.lambda / 8)) +
        (qS * qH + qS.choose 2 * 2) * (2 ^ (8 * ivBytes) : ℝ≥0∞)⁻¹ +
        qS * (2 * (2 ^ p.lambda : ℝ≥0∞)⁻¹) :=
  p.prEvent_h5CmaExperiment_le_em t hp hem htab hgates gen key0 hkey0 hgen hr hpk main hS hH
    hD

/-! ## The batch vector commitment's opening -/

example (p : ParamSet) (hp : p ∈ allParamSets) {hidden : Array ℕ} (hval : p.ValidHidden hidden)
    {hash0 hash1 : ByteArray → ByteArray} {rootKey iv decom : ByteArray}
    (h : p.bavcOpen (p.bavcCommitWith hash0 hash1 rootKey iv) hidden = some decom) :
    ∃ seeds, p.bavcReconstructWith hash0 hash1 decom hidden iv =
        some ((p.bavcCommitWith hash0 hash1 rootKey iv).h, seeds) ∧
      ∀ i < p.tau, ∀ x < p.width i, x ≠ hidden[i]! →
        seeds[p.leafOffset i + x]! =
          (p.bavcCommitWith hash0 hash1 rootKey iv).seeds[p.leafOffset i + x]! :=
  p.bavcReconstructWith_bavcOpen hp hval h


/-! ## Honest signatures verify -/

example (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hgates : t.f.size = p.nMult) {key x msg rho sig : ByteArray}
    (hkey : key.size = p.lambda / 8) (hx : x.size = p.owfInputBytes)
    (hacc : keyAccepted key = true) (hsig : sign p t (x ++ key) msg rho = some sig) :
    verify p t (x ++ owf p key x) msg sig = true :=
  verify_sign p hp htab hgates hkey hx hacc hsig

example (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hgates : t.f.size = p.nMult) {σ : Type}
    {draw : σ → ℕ → ByteArray × σ} (hdraw : ∀ s n, (draw s n).1.size = n) {s s' : σ}
    {pk sk msg rho sig : ByteArray} (hgen : keygen p draw s = some ((pk, sk), s'))
    (hsig : sign p t sk msg rho = some sig) :
    verify p t pk msg sig = true :=
  verify_sign_keygen p hp htab hgates hdraw hgen hsig

end FAEST
