/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.BavcCorrectness
public import FAEST.HonestTranscript
public import FAEST.ByteLink
public import FAEST.ByteProgram

/-!
# Honest signatures verify

A signature that signing returns, under the secret key `owf_in ‖ k` of an accepted key `k`,
verifies under the public key `owf_in ‖ owf(k, owf_in)`, for every parameter set with its CRT
tables, and for any hash functions with the output lengths signing uses.

* Grinding returns a `chall_3` that passes the grinding check and opens the commitment, and is
  the hash of the transcript with its counter (`grindWith_eq_some`).
* The signature's fields are the signer's values, at the layout's offsets.
* The opening reconstructs the commitment and the seeds off the hidden leaves
  (`bavcReconstructWith_bavcOpen`), so the verifier's rows are correlated with the prover's, and
  its `ṽ` and `ã_0` are the prover's (`honest_dHash`, `honest_a0`).

## Main results

* `FAEST.ParamSet.verifyWith_signWith` — honest signatures verify, for hash functions with the
  output lengths signing uses.
* `FAEST.verify_sign` — honest signatures verify, with the SHAKE hashes.
-/

@[expose] public section

open Assay
open Assay.Kat.Bytes (sum_range_length_mono extract_append_of_le)

namespace FAEST

variable {p : ParamSet}

/-! ## Grinding -/

/-- **Grinding's result**: `chall_3` is the hash of the transcript with the returned counter,
passes the grinding check, and opens the commitment. -/
theorem ParamSet.grindWith_eq_some {hash11 : ByteArray → ByteArray} {bavc : Bavc}
    {pre3 : ByteArray} :
    ∀ (fuel ctr0 : ℕ) {decom chall3 : ByteArray} {ctr : ℕ},
      p.grindWith hash11 bavc pre3 fuel ctr0 = some (decom, chall3, ctr) →
      chall3 = hash11 (pre3 ++ u32le ctr) ∧ p.grindOk chall3 = true ∧
        p.bavcOpen bavc (p.decodeChallenge chall3) = some decom
  | 0, _, _, _, _, h => by simp [ParamSet.grindWith] at h
  | fuel + 1, ctr0, decom, chall3, ctr, h => by
    -- Either this counter's challenge opens the commitment, or a later one does.
    unfold ParamSet.grindWith at h
    dsimp only at h
    split at h
    · next decom' hopen =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold ParamSet.grindOpen at hopen
      by_cases hg : p.grindOk (hash11 (pre3 ++ u32le ctr0)) = true
      · simp only [hg, ↓reduceIte] at hopen
        exact ⟨rfl, hg, hopen⟩
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hopen
    · exact ParamSet.grindWith_eq_some fuel (ctr0 + 1) h

/-! ## The commitment's seeds -/

/-- The prover's seeds hold every leaf of every small tree. -/
theorem ParamSet.leafOffset_add_width_le_seeds (hash0 hash1 : ByteArray → ByteArray)
    (rootKey iv : ByteArray) {i : ℕ} (hi : i < p.tau) :
    p.leafOffset i + p.width i ≤ (p.bavcCommitWith hash0 hash1 rootKey iv).seeds.size := by
  -- The seeds are the trees' leaves flattened; the first `i + 1` trees fit.
  have h := sum_range_length_mono (fun i => (p.commitLeaves (p.ggmNodes rootKey iv) iv
    (if p.em then ByteArray.empty else hash0 iv) i).map Prod.fst) (Nat.succ_le_of_lt hi)
  simp only [ParamSet.bavcCommitWith, List.flatMap_map, List.size_toArray,
    Assay.Kat.Bytes.length_flatMap_range]
  simp only [ParamSet.commitLeaves, List.length_map, List.length_range, List.range_succ,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at h ⊢
  rw [p.leafOffset_eq_sum]
  exact h

/-! ## The signature's size -/

/-- Appending `n`-byte encodings, one per entry, adds `n` bytes per entry. -/
theorem size_foldl_bytesOf (n : ℕ) (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : ByteArray),
      (l.foldl (fun c i => c ++ bytesOf (f i) n) acc).size = acc.size + n * l.length
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, size_foldl_bytesOf n f l, ByteArray.size_append, bytesOf, size_toLE,
      List.length_cons]
    ring

/-- The corrections `c` take `ℓ/8` bytes for each tree after the first. -/
theorem size_voleCommitG_c (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) :
    (p.voleCommitG t hi bavc sv gv).c.size = (p.tau - 1) * (p.ell / 8) := by
  rw [voleCommitG_c, size_foldl_bytesOf (p.ell / 8)
    (fun i => slice sv.1[0]! 0 p.ell ^^^ slice sv.1[i]! 0 p.ell)]
  simp [Nat.mul_comm]

/-- The corrections `c_mult` take `⌈n_mult / 8⌉` bytes for each of the ten masks. -/
theorem size_voleCommitG_cMult (p : ParamSet) (t : Crt.Tables) (hi : ByteArray) (bavc : Bavc)
    (sv : Array ℕ × Array ℕ) (gv : Array (ℕ × ℕ)) :
    (p.voleCommitG t hi bavc sv gv).cMult.size = nMaskCount * ((p.nMult + 7) / 8) := by
  unfold ParamSet.voleCommitG
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, bind_pure_comp, map_pure]
  rw [← Array.foldl_toList]
  exact (size_foldl_bytesOf _ (fun x => x) _ _).trans (by simp [nMaskCount, Nat.mul_comm])

/-- Field elements as bytes take `λ/8` bytes each. -/
theorem ParamSet.size_elemsBytes (p : ParamSet) (xs : Array ℕ) :
    (p.elemsBytes xs).size = (p.lambda / 8) * xs.size := by
  rw [ParamSet.elemsBytes, ← Array.foldl_toList]
  exact (size_foldl_bytesOf _ (fun x => x) _ _).trans (by simp)

/-- **The signature's layout**: nine fields of the layout's sizes make a signature of
`sigBytes` bytes, and the verifier reads them back. -/
theorem ParamSet.sigFields_append (hp : p ∈ allParamSets)
    {c cm ut d a dec ch iv ct : ByteArray} (hc : c.size = (p.tau - 1) * (p.ell / 8))
    (hcm : cm.size = nMaskCount * ((p.nMult + 7) / 8)) (hut : ut.size = 4 * (p.lambda / 8))
    (hd : d.size = p.ell / 8) (ha : a.size = 6 * (p.lambda / 8))
    (hdec : dec.size = p.tau * p.comBytes + p.tOpen * (p.lambda / 8))
    (hch : ch.size = p.lambda / 8) (hiv : iv.size = ivBytes) (hct : ct.size = 4) :
    (c ++ cm ++ ut ++ d ++ a ++ dec ++ ch ++ iv ++ ct).size = p.sigBytes ∧
      p.sigFields (c ++ cm ++ ut ++ d ++ a ++ dec ++ ch ++ iv ++ ct) =
        ⟨c, cm, ut, d, a, dec, ch, iv, ct⟩ := by
  -- Each field is the block between two offsets, the sums of the sizes before it.
  have hempty : ∀ {b : ByteArray} {i j : ℕ}, min j b.size ≤ i →
      b.extract i j = ByteArray.empty :=
    fun h => ByteArray.extract_eq_empty_iff.2 h
  have hwhole : ∀ {b : ByteArray} {i j : ℕ}, i = 0 → b.size ≤ j → b.extract i j = b := by
    intro b i j hi h
    subst hi
    have := ByteArray.extract_zero_max_size (a := b) (i := j)
    rwa [max_eq_left h] at this
  have hoff := (ell_mod_eight_and_offCtr p hp).2
  simp only [ParamSet.offCtr, ParamSet.offIvPre, ParamSet.offChall3, ParamSet.offDecom,
    ParamSet.offA1toi, ParamSet.offD, ParamSet.offUTilde, ParamSet.offCMult] at hoff
  refine ⟨by simp only [ByteArray.size_append]; omega, ?_⟩
  simp only [ParamSet.sigFields, ParamSet.offCtr, ParamSet.offIvPre, ParamSet.offChall3,
    ParamSet.offDecom, ParamSet.offA1toi, ParamSet.offD, ParamSet.offUTilde, ParamSet.offCMult,
    SigFields.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := omega) only [ByteArray.extract_append, ByteArray.size_append, hc, hcm, hut, hd,
      ha, hdec, hch, hiv, hempty, hwhole,
      ByteArray.append_empty, ByteArray.empty_append]

/-! ## Honest signatures verify -/

/-- **Honest signatures verify**, for hash functions with the output lengths signing uses: a
signature that signing returns under the secret key `x ‖ k`, for an accepted key `k`, verifies
under the public key `x ‖ owf(k, x)`. -/
theorem ParamSet.verifyWith_signWith (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hgates : t.f.size = p.nMult)
    (hash : ℕ → ByteArray → ByteArray)
    (h3len : ∀ y, (hash 3 y).size = p.lambda / 8 + ivBytes)
    (h10len : ∀ y, (hash 10 y).size = 3 * (p.lambda / 8) + 8)
    (h11len : ∀ y, (hash 11 y).size = p.lambda / 8)
    {key x msg rho sig : ByteArray} (hkey : key.size = p.lambda / 8)
    (hx : x.size = p.owfInputBytes) (hacc : keyAccepted key = true)
    (hsig : p.signWith t hash (x ++ key) msg rho = some sig) :
    p.verifyWith t hash (x ++ owf p key x) msg sig = true := by
  have : Fact (Irreducible p.field.modulus) := ⟨irreducible_field hp⟩
  have hin : (x ++ key).extract 0 p.owfInputBytes = x :=
    Assay.Kat.Bytes.extract_prefix_of_size _ _ hx
  have hk : (x ++ key).extract p.owfInputBytes (p.owfInputBytes + p.lambda / 8) = key :=
    ByteArray.extract_append_eq_right hx.symm (by rw [hx, hkey])
  unfold ParamSet.signWith at hsig
  simp only [hin, hk] at hsig
  obtain ⟨⟨decom, chall3, ctr⟩, hg, rfl⟩ := Option.map_eq_some_iff.1 hsig
  obtain ⟨hch3, hgok, hopen⟩ := p.grindWith_eq_some _ _ hg
  clear hg hsig
  set lb := p.lambda / 8 with hlb
  set mu := hash 8 (x ++ owf p key x ++ msg) with hmu
  set h3 := hash 3 (key ++ mu ++ rho) with hh3
  set rootKey := h3.extract 0 lb with hroot
  set ivPre := h3.extract lb (lb + ivBytes) with hivPre
  set iv := hash 4 (ivPre ++ mu) with hiv
  set bavc := p.bavcCommitWith (hash 0) (hash 1) rootKey iv with hbavc
  set hi := p.prg rootKey iv (2 ^ 31 - 1) ((nMaskCount * p.wGrind + 7) / 8) with hhi
  set sv := p.smallVoles iv bavc.seeds with hsv
  set vc := p.voleCommitG t hi bavc sv (p.gateValues (hash 5) t iv sv) with hvc
  have hvcw : p.voleCommitWith (hash 0) (hash 1) (hash 5) t rootKey iv = vc := rfl
  rw [hvcw] at hch3 hopen ⊢
  set chall1 := hash 9 (mu ++ vc.bavc.h ++ vc.c ++ vc.cMult ++ ivPre) with hchall1
  set uBits := (Array.range p.ell).map fun i => if bit vc.u i then 1 else 0 with huBits
  set uTilde := p.elemsBytes (p.voleHash chall1 (uBits ++ vc.uBar)) with huTilde
  set vTilde := p.elemsBytes (p.voleHash chall1 (vc.vRows ++ vc.vBar)) with hvTilde
  set witness := p.extendWitness key x with hwitness
  set d := bytesOf (bitsOf witness ^^^ vc.u) (p.ell / 8) with hd
  set chall2 := hash 10 (chall1 ++ uTilde ++ vTilde ++ d) with hchall2
  set a := p.proveOwf witness vc.vRows vc.uBar vc.vBar x (owf p key x) chall2 with ha
  set a1toi := p.elemsBytes (a.extract 1 7) with ha1toi
  dsimp only
  -- The hidden leaves are in their trees, and the opening reconstructs the commitment.
  have hval : p.ValidHidden (p.decodeChallenge chall3) := fun i hi =>
    decodeChallenge_lt p chall3 i hi
  obtain ⟨seeds', hrec, hseeds⟩ := p.bavcReconstructWith_bavcOpen hp hval hopen
  -- The fields' sizes.
  have hasz : a.size = 7 := by
    rw [ha, p.proveOwf_eq]; simp [ZkHash.finalize]
  have hcs : vc.c.size = (p.tau - 1) * (p.ell / 8) := size_voleCommitG_c p t _ _ _ _
  have hcms : vc.cMult.size = nMaskCount * ((p.nMult + 7) / 8) := size_voleCommitG_cMult p t _ _ _ _
  have huts : uTilde.size = 4 * lb := p.size_elemsBytes_four _
  have hds : d.size = p.ell / 8 := size_toLE _ _
  have has : a1toi.size = 6 * lb := by
    rw [ha1toi, p.size_elemsBytes, Array.size_extract, hasz]; simp only [min_self, hlb]; ring
  have hdecs := p.size_bavcOpen hp hval hopen
  have hchs : chall3.size = lb := by rw [hch3]; exact h11len _
  have hivs : ivPre.size = ivBytes := by
    rw [hivPre, ByteArray.size_extract, hh3, h3len]; omega
  obtain ⟨hsize, hfields⟩ := p.sigFields_append hp hcs hcms huts hds has hdecs hchs hivs
    (size_u32le ctr)
  -- The public key's parts.
  have howf := size_owf p hp key x hkey
  have hpkIn : p.pkIn (x ++ owf p key x) = x := Assay.Kat.Bytes.extract_prefix_of_size _ _ hx
  have hpkOut : p.pkOut (x ++ owf p key x) = owf p key x :=
    ByteArray.extract_append_eq_right hx.symm (by rw [hx, howf]; rfl)
  have hmu' : p.verifierMu hash (x ++ owf p key x) msg = mu := by
    rw [ParamSet.verifierMu, hpkIn, hpkOut]
  refine (verifyWith_eq_true_iff p t hash _ _ _).2 ⟨by
    rw [ByteArray.size_append, hx, howf]; rfl, hsize, ?_, ?_⟩
  · rw [hfields]; exact hgok
  rw [hfields, hmu']
  simp only [ParamSet.verifierIv]
  -- The verifier's rows are correlated with the prover's: its seeds agree off the hidden leaves.
  set Q := p.verifierRows iv seeds' (p.decodeChallenge chall3) vc.c with hQdef
  have hQ : p.RowsCorrelated chall3 vc.c Q sv :=
    verifierRows_rowsCorrelated p iv bavc.seeds seeds' chall3 vc.c
      (fun i hi => p.leafOffset_add_width_le_seeds (hash 0) (hash 1) rootKey iv hi)
      (fun i hi y hy hne => hseeds i hi y hy hne)
  refine ⟨_, by unfold ParamSet.voleReconstructWith; rw [hrec]; rfl, ?_⟩
  have hD := honest_dHash hp htab hgates (hash 5) hi bavc iv sv Q chall3 chall1 bavc.h hQ
  have hA := honest_a0 hp htab hgates (hash 5) hi bavc iv sv Q chall3 ⟨chall2, h10len _⟩ hQ hkey
    hx hacc
  simp only at hD hA
  conv_rhs => rw [hch3]
  simp only [ParamSet.verifierChall2, ParamSet.verifierChall1, ParamSet.verifierA0, hpkIn, hpkOut]
  erw [hD]
  change hash 11 (chall2 ++ bytesOf (p.verifyOwf d
    (p.voleResponse (hash 5) t iv chall3 seeds' vc.c vc.cMult).1
    (p.voleResponse (hash 5) t iv chall3 seeds' vc.c vc.cMult).2
    (matMulTbl t.wCrt (slice (bitsOf chall3) 0 (p.lambda - p.wGrind)) p.lambda) x (owf p key x)
    chall2 a1toi) lb ++ a1toi ++ u32le ctr) = _
  erw [hA]

/-- The SHAKE hash returns the requested number of bytes. -/
theorem ParamSet.size_hash (p : ParamSet) (input : ByteArray) (sep len : ℕ) :
    (p.hash input sep len).size = len := by
  unfold ParamSet.hash
  split <;> simp

/-- **Honest signatures verify**: a signature that `sign` returns under the secret key `x ‖ k`,
for an accepted key `k`, verifies under the public key `x ‖ owf(k, x)`, with the SHAKE hashes
and the parameter set's CRT tables. -/
theorem verify_sign (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hgates : t.f.size = p.nMult) {key x msg rho sig : ByteArray}
    (hkey : key.size = p.lambda / 8) (hx : x.size = p.owfInputBytes)
    (hacc : keyAccepted key = true) (hsig : sign p t (x ++ key) msg rho = some sig) :
    verify p t (x ++ owf p key x) msg sig = true :=
  p.verifyWith_signWith hp htab hgates _ (fun y => p.size_hash y 3 _) (fun y => p.size_hash y 10 _)
    (fun y => p.size_hash y 11 _) hkey hx hacc hsig

/-- A key that `drawKey` returns has the requested length, for a source of that many bytes. -/
theorem size_drawKey {σ : Type} {draw : σ → ℕ → ByteArray × σ}
    (hdraw : ∀ s n, (draw s n).1.size = n) (n : ℕ) :
    ∀ (fuel : ℕ) (s s' : σ) (key : ByteArray), drawKey draw n fuel s = some (key, s') →
      key.size = n
  | 0, _, _, _, h => by simp [drawKey] at h
  | fuel + 1, s, s', key, h => by
    unfold drawKey at h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hdraw s n
    · exact size_drawKey hdraw n fuel _ s' key h

/-- **Honest signatures verify under generated keys**: for keys from `keygen` over a source of
random bytes of the requested lengths, every signature that `sign` returns verifies. -/
theorem verify_sign_keygen (p : ParamSet) (hp : p ∈ allParamSets) {t : Crt.Tables}
    (htab : p.tables = some t) (hgates : t.f.size = p.nMult) {σ : Type}
    {draw : σ → ℕ → ByteArray × σ} (hdraw : ∀ s n, (draw s n).1.size = n) {s s' : σ}
    {pk sk msg rho sig : ByteArray} (hgen : keygen p draw s = some ((pk, sk), s'))
    (hsig : sign p t sk msg rho = some sig) :
    verify p t pk msg sig = true := by
  -- The drawn key is accepted and of length `λ/8`; the input has `owfInputBytes` bytes.
  unfold keygen at hgen
  obtain ⟨⟨key, s1⟩, hkey, hrest⟩ := Option.bind_eq_some_iff.1 hgen
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hrest
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hrest
  exact verify_sign p hp htab hgates (size_drawKey hdraw _ _ _ _ _ hkey) (hdraw s1 _)
    (keyAccepted_drawKey draw _ _ _ _ _ hkey) hsig

end FAEST
