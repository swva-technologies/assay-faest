/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.CrtInterpolation

/-!
# The knapsack search over places

`Crt.crtSearch` picks the places of the CRT multiplication algorithm: a knapsack over groups of
options (the place at infinity, `x`, `x + 1`, and powers of irreducibles that are not tree
moduli). This file proves what it returns.

## Main results

* `FAEST.Crt.crtSearch_spec` — the picks are good places (valid kinds, irreducible moduli that
  are not tree moduli, degrees within the bound), their keys are distinct, and their degrees
  cover the target.
-/

@[expose] public section

namespace FAEST.Crt
open Assay

/-- The class of a pick: the group of the knapsack it comes from (infinity, `x`, `x + 1`, and
the irreducible places by degree). -/
def pickClass (pk : Pick) : ℕ :=
  match pk.kind with
  | .inf => 0
  | .lin => pk.poly - 1
  | .irr => pdeg pk.poly + 1

/-- The place of a pick: its kind and polynomial. -/
def pickKey (pk : Pick) : PlaceKind × ℕ := (pk.kind, pk.poly)

/-- The degree a pick contributes: its modulus' degree, or its order at infinity. -/
def pickDegree (pk : Pick) : ℕ := pdeg (pickModulus pk) + pickInfOrder pk

/-- A pick the search may return: correct residue algorithm, polynomial `0` at infinity, and an
irreducible place of degree at least 2 that is not a tree modulus. -/
def GoodPick (ms : Array ℕ) (na nb : ℕ) (pk : Pick) : Prop :=
  PickOk pk na nb ∧ (pk.kind = .inf → pk.poly = 0) ∧
    (pk.kind = .irr → 2 ≤ pdeg pk.poly ∧ pk.poly ∉ ms)

/-- An option of a group of class `κ`: good picks of that class at distinct places, and its
degree their total degree. -/
def OptGood (ms : Array ℕ) (na nb κ : ℕ) (o : KnapOption) : Prop :=
  (∀ pk ∈ o.2.2, pickClass pk = κ ∧ GoodPick ms na nb pk) ∧ (o.2.2.map pickKey).Nodup ∧
    o.1 = (o.2.2.map pickDegree).sum

/-- A state of the search after the groups of classes `S`: good picks of those classes at
distinct places, and its degree their total degree, capped at `target`. -/
def StateInv (ms : Array ℕ) (na nb target : ℕ) (S : List ℕ) (st : ℕ × ℕ × List Pick) : Prop :=
  (∀ pk ∈ st.2.2, pickClass pk ∈ S ∧ GoodPick ms na nb pk) ∧ (st.2.2.map pickKey).Nodup ∧
    st.1 = min (st.2.2.map pickDegree).sum target

/-- The state invariant survives adding a class to the used ones. -/
theorem stateInv_mono {ms : Array ℕ} {na nb target : ℕ} {S : List ℕ} {st : ℕ × ℕ × List Pick}
    (h : StateInv ms na nb target S st) (κ : ℕ) : StateInv ms na nb target (κ :: S) st :=
  ⟨fun pk hpk => ⟨List.mem_cons_of_mem _ (h.1 pk hpk).1, (h.1 pk hpk).2⟩, h.2⟩

/-- Adding a good option from an unused class keeps the state invariant. -/
theorem stateInv_step {ms : Array ℕ} {na nb target κ : ℕ} {S : List ℕ}
    {st : ℕ × ℕ × List Pick} {o : KnapOption} (h : StateInv ms na nb target S st)
    (ho : OptGood ms na nb κ o) (hκ : κ ∉ S) :
    StateInv ms na nb target (κ :: S)
      (min (st.1 + o.1) target, st.2.1 + o.2.1, st.2.2 ++ o.2.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨o1, o2, o3⟩ := ho
  refine ⟨fun pk hpk => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hpk with hpk | hpk
    · exact ⟨List.mem_cons_of_mem _ (h1 pk hpk).1, (h1 pk hpk).2⟩
    · exact ⟨by rw [(o1 pk hpk).1]; exact List.mem_cons_self, (o1 pk hpk).2⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h2, o2, fun a ha b hb hab => ?_⟩
    obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 ha
    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.1 hb
    have hc : pickClass pa = pickClass pb := by
      simp only [pickKey, Prod.mk.injEq] at hab
      simp only [pickClass, hab.1, hab.2]
    exact hκ (by rw [← (o1 pb hpb).1, ← hc]; exact (h1 pa hpa).1)
  · simp only [List.map_append, List.sum_append]
    omega

/-- The groups built so far, with their classes: each option of group `i` is good for class
`cls[i]`, and the classes are distinct. -/
def GroupsInv (ms : Array ℕ) (na nb : ℕ) (groups : Array (List KnapOption)) (cls : List ℕ) :
    Prop :=
  cls.Nodup ∧ List.Forall₂ (fun κ g => ∀ o ∈ g, OptGood ms na nb κ o) cls groups.toList

/-- A pool of irreducible places of degree `d`: distinct irreducibles of degree `d`, none a tree
modulus, with `2 ≤ d ≤ 10`. -/
def PoolGood (ms : Array ℕ) (p : ℕ × Array ℕ) : Prop :=
  2 ≤ p.1 ∧ p.1 ≤ placeBound ∧ p.2.toList.Nodup ∧ ∀ q ∈ p.2, q ∈ irreduciblesOfDegree p.1 ∧ q ∉ ms

/-- Adding a group of good options for a new class keeps the groups invariant. -/
theorem groupsInv_push {ms : Array ℕ} {na nb κ : ℕ} {groups : Array (List KnapOption)}
    {cls : List ℕ} {g : List KnapOption} (h : GroupsInv ms na nb groups cls) (hκ : κ ∉ cls)
    (hg : ∀ o ∈ g, OptGood ms na nb κ o) : GroupsInv ms na nb (groups.push g) (cls ++ [κ]) := by
  refine ⟨List.nodup_append.2 ⟨h.1, List.nodup_singleton κ, ?_⟩, ?_⟩
  · intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb; subst hab; exact hκ ha
  · rw [Array.toList_push]
    exact List.rel_append h.2 (List.Forall₂.cons hg List.Forall₂.nil)

/-- The grouping loop keeps the groups invariant. -/
theorem groupsInv_forIn {ms : Array ℕ} {na nb : ℕ} :
    ∀ (pools : List (ℕ × Array ℕ))
      (f : ℕ × Array ℕ → Array (List KnapOption) → Id (ForInStep (Array (List KnapOption)))),
      (∀ x ∈ pools, ∀ groups, Id.run (f x groups) = ForInStep.yield groups ∨
        ∃ og, Id.run (f x groups) = ForInStep.yield (groups.push og) ∧
          ∀ o ∈ og, OptGood ms na nb (x.1 + 1) o) →
      (pools.map (·.1)).Nodup → ∀ groups cls, GroupsInv ms na nb groups cls →
      (∀ p ∈ pools, p.1 + 1 ∉ cls) → ∃ cls', GroupsInv ms na nb (Id.run (forIn pools groups f)) cls'
  | [], _, _, _, groups, cls, h, _ => ⟨cls, h⟩
  | x :: l, f, hf, hnd, groups, cls, h, hfresh => by
    rw [List.forIn_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrest : ∀ y ∈ l, ∀ g, Id.run (f y g) = ForInStep.yield g ∨
        ∃ og, Id.run (f y g) = ForInStep.yield (g.push og) ∧ ∀ o ∈ og, OptGood ms na nb (y.1 + 1)
            o :=
      fun y hy => hf y (List.mem_cons_of_mem _ hy)
    rcases hf x List.mem_cons_self groups with hx | ⟨og, hx, hog⟩
    · simp only [Id.run, bind] at hx ⊢
      rw [hx]
      exact groupsInv_forIn l f hrest hnd.2 groups cls h
        fun p hp => hfresh p (List.mem_cons_of_mem _ hp)
    · simp only [Id.run, bind] at hx ⊢
      rw [hx]
      refine groupsInv_forIn l f hrest hnd.2 _ _
        (groupsInv_push h (hfresh x List.mem_cons_self) hog) fun p hp hmem => ?_
      rcases List.mem_append.1 hmem with hc | hc
      · exact hfresh p (List.mem_cons_of_mem _ hp) hc
      · rw [List.mem_singleton] at hc
        exact hnd.1 (List.mem_map.2 ⟨p, hp, by omega⟩)

/-- The state invariant survives enlarging the used classes. -/
theorem stateInv_subset {ms : Array ℕ} {na nb target : ℕ} {S S' : List ℕ}
    {st : ℕ × ℕ × List Pick} (h : StateInv ms na nb target S st) (hS : S ⊆ S') :
    StateInv ms na nb target S' st :=
  ⟨fun pk hpk => ⟨hS (h.1 pk hpk).1, (h.1 pk hpk).2⟩, h.2⟩

/-- The knapsack loop over the groups keeps the state invariant. -/
theorem stateInv_forIn {ms : Array ℕ} {na nb target : ℕ}
    (f : List KnapOption → Array (ℕ × ℕ × List Pick) → Id (ForInStep (Array (ℕ × ℕ × List Pick))))
    (hf : ∀ g κ S dp, (∀ o ∈ g, OptGood ms na nb κ o) → κ ∉ S →
      (∀ st ∈ dp, StateInv ms na nb target S st) →
      ∀ st ∈ (Id.run (f g dp)).value, StateInv ms na nb target (κ :: S) st) :
    ∀ (L : List (List KnapOption)) (cls S : List ℕ) (dp : Array (ℕ × ℕ × List Pick)),
      List.Forall₂ (fun κ g => ∀ o ∈ g, OptGood ms na nb κ o) cls L → (cls ++ S).Nodup →
      (∀ st ∈ dp, StateInv ms na nb target S st) →
      ∀ st ∈ Id.run (forIn L dp f), StateInv ms na nb target (cls ++ S) st
  | [], cls, S, dp, h2, _, hdp => by
    obtain rfl := List.forall₂_nil_right_iff.1 h2
    exact hdp
  | g :: L, cls, S, dp, h2, hnd, hdp => by
    obtain ⟨κ, cls', hg, h2', rfl⟩ := List.forall₂_cons_right_iff.1 h2
    rw [List.forIn_cons]
    have hκ : κ ∉ S := fun h => (List.nodup_cons.1 hnd).1 (List.mem_append_right _ h)
    have hstep := hf g κ S dp hg hκ hdp
    have hsub : κ :: S ⊆ (κ :: cls') ++ S := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_append_right _ hx
    simp only [Id.run, bind] at hstep ⊢
    cases hfg : f g dp with
    | done b =>
      rw [hfg] at hstep
      exact fun st hst => stateInv_subset (hstep st hst) hsub
    | yield b =>
      rw [hfg] at hstep
      intro st hst
      have := stateInv_forIn f hf L cls' (κ :: S) b h2'
        (List.perm_middle.nodup_iff.2 hnd) hstep st hst
      exact stateInv_subset this fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_append_right _ hx

/-- The constant polynomial `1` has degree zero. -/
theorem pdeg_one : pdeg 1 = 0 := rfl

/-- The options at infinity and at `x`, `x + 1` are good. -/
theorem optGood_lin {ms : Array ℕ} {na nb : ℕ} (hna : placeBound ≤ na) (hnb : placeBound ≤ nb)
    (short : ℕ → ℕ) {kind : PlaceKind} {poly : ℕ}
    (hk : (kind = .inf ∧ poly = 0) ∨ (kind = .lin ∧ (poly = 2 ∨ poly = 3))) :
    ∀ o ∈ (List.range placeBound).map (fun i => (i + 1, short (i + 1), [Pick.mk kind poly (i +
        1)])),
      OptGood ms na nb (pickClass ⟨kind, poly, 1⟩) o := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
  rw [List.mem_range] at hi
  refine ⟨fun pk hpk => ?_, by simp, ?_⟩
  · rw [List.mem_singleton] at hpk
    subst hpk
    refine ⟨by simp [pickClass], ?_, ?_, ?_⟩
    · refine ⟨by simp, ?_⟩
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, hp⟩
      · exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
      · exact ⟨by simp only; omega, hp⟩
    · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> simp
    · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> simp
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp [pickDegree, pickModulus, pickInfOrder, pdeg_one]
    · simp [pickDegree, pickModulus, pickInfOrder, ppow_two, pdeg_two_pow]
    · simp [pickDegree, pickModulus, pickInfOrder, pdeg_ppow_three]

/-- A power of an irreducible that is not a tree modulus is a good place. -/
theorem goodPick_irr {ms : Array ℕ} {na nb d e q : ℕ} (hd : 2 ≤ d) (he1 : 1 ≤ e)
    (he : d * e ≤ placeBound) (hq : q ∈ irreduciblesOfDegree d) (hqm : q ∉ ms) :
    pickClass ⟨.irr, q, e⟩ = d + 1 ∧ GoodPick ms na nb ⟨.irr, q, e⟩ := by
  have hdeg := pdeg_of_mem_irreduciblesOfDegree hq
  refine ⟨by simp [pickClass, hdeg], ⟨he1, by rw [hdeg]; exact hq, by rw [hdeg]; exact he⟩,
    by simp, fun _ => ⟨by rw [hdeg]; exact hd, hqm⟩⟩

/-- The degree of a power of an irreducible place. -/
theorem pickDegree_irr {d e q : ℕ} (hq : q ∈ irreduciblesOfDegree d) :
    pickDegree ⟨.irr, q, e⟩ = d * e := by
  have hq0 : q ≠ 0 := by
    have := (mem_irreduciblesOfDegree.1 hq).1; have := Nat.one_le_two_pow (n := d); omega
  simp [pickDegree, pickModulus, pickInfOrder, pdeg_ppow hq0, pdeg_of_mem_irreduciblesOfDegree hq]

/-- The options from the degree-2 irreducible are good. -/
theorem optGood_irrTwo {ms : Array ℕ} {na nb : ℕ} {pool : Array ℕ} (hp : PoolGood ms (2, pool))
    (hs : pool.size ≠ 0) (cost : Pick → ℕ) :
    ∀ o ∈ ((List.range (placeBound + 1)).filter fun e => decide (1 ≤ e ∧ 2 * e ≤ placeBound)).map
      (fun e => (2 * e, cost ⟨.irr, pool[0]!, e⟩, [Pick.mk .irr pool[0]! e])),
      OptGood ms na nb (2 + 1) o := by
  intro o ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at he
  have hmem : pool[0]! ∈ pool := by
    rw [getElem!_pos pool 0 (by omega)]; exact Array.getElem_mem _
  obtain ⟨hq, hqm⟩ := hp.2.2.2 _ hmem
  refine ⟨fun pk hpk => ?_, by simp, ?_⟩
  · rw [List.mem_singleton] at hpk
    subst hpk
    exact goodPick_irr (le_refl 2) he.2.1 he.2.2 hq hqm
  · simp [pickDegree_irr hq]

/-- The options from irreducibles of degree at least 3 are good. -/
theorem optGood_irrLarge {ms : Array ℕ} {na nb d : ℕ} {pool : Array ℕ}
    (hp : PoolGood ms (d, pool)) (bound : ℕ) (cost : ℕ → ℕ) :
    ∀ o ∈ (List.range (min pool.size bound)).map (fun i => ((i + 1) * d, cost i,
      (List.range (i + 1)).map fun j => Pick.mk .irr pool[j]! 1)),
      OptGood ms na nb (d + 1) o := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
  rw [List.mem_range] at hi
  have hmem : ∀ j < i + 1, pool[j]! ∈ pool := fun j hj => by
    rw [getElem!_pos pool j (by omega)]; exact Array.getElem_mem _
  refine ⟨fun pk hpk => ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpk
    rw [List.mem_range] at hj
    obtain ⟨hq, hqm⟩ := hp.2.2.2 _ (hmem j hj)
    exact goodPick_irr hp.1 le_rfl (by have := hp.2.1; omega) hq hqm
  · rw [List.map_map]
    apply List.Nodup.map_on _ List.nodup_range
    intro j hj k hk hjk
    simp only [Function.comp, pickKey, Prod.mk.injEq, true_and] at hjk
    rw [List.mem_range] at hj hk
    rw [getElem!_pos pool j (by omega), getElem!_pos pool k (by omega)] at hjk
    rw [← Array.getElem_toList, ← Array.getElem_toList] at hjk
    exact (List.Nodup.getElem_inj_iff hp.2.2.1).1 hjk
  · rw [List.map_map]
    have : ∀ j ∈ List.range (i + 1), (pickDegree ∘ fun j => Pick.mk .irr pool[j]! 1) j = d := by
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp]
      rw [pickDegree_irr (hp.2.2.2 _ (hmem j hj)).1, mul_one]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, List.length_range,
      smul_eq_mul]

/-- **The search returns distinct good places that cover the target degree.** -/
theorem crtSearch_spec {ms : Array ℕ} {na nb target : ℕ} {full short : ℕ → ℕ}
    {pools : List (ℕ × Array ℕ)} {c : ℕ} {picks : List Pick} (hna : placeBound ≤ na)
    (hnb : placeBound ≤ nb) (hnd : (pools.map (·.1)).Nodup) (hpools : ∀ p ∈ pools, PoolGood ms p)
    (h : crtSearch full short target placeBound placeBound pools = some (c, picks)) :
    (∀ pk ∈ picks, GoodPick ms na nb pk) ∧ (picks.map pickKey).Nodup ∧
      target ≤ (picks.map pickDegree).sum := by
  unfold crtSearch at h
  simp only [Id.run, bind, pure] at h
  generalize hA : forIn (m := Id) [(PlaceKind.inf, 0), (PlaceKind.lin, 2), (PlaceKind.lin, 3)]
    (#[] : Array (List KnapOption)) _ = A at h
  generalize hB : forIn (m := Id) pools A _ = B at h
  obtain ⟨st, hfind, hst⟩ := Option.map_eq_some_iff.1 h
  have hmem := Array.mem_of_find?_eq_some hfind
  have hpred := Array.find?_some hfind
  simp only [Prod.mk.injEq] at hst
  obtain ⟨-, rfl⟩ := hst
  rw [beq_iff_eq] at hpred
  rw [← Array.forIn_toList] at hmem
  -- The groups.
  have hAinv : GroupsInv ms na nb A [0, 1, 2] := by
    rw [← hA]
    have hne : ∀ g : ℕ → KnapOption, ((List.range placeBound).map g).isEmpty = false := by
      simp [placeBound]
    simp only [List.forIn_cons, List.forIn_nil, bind, pure, hne, Bool.not_false,
      ite_true]
    have h0 : GroupsInv ms na nb #[] [] := ⟨List.nodup_nil, List.Forall₂.nil⟩
    have h1 := groupsInv_push h0 (List.not_mem_nil) (optGood_lin hna hnb short
      (Or.inl ⟨rfl, rfl⟩))
    have h2 := groupsInv_push h1 (by simp [pickClass]) (optGood_lin hna hnb short
      (kind := .lin) (poly := 2) (Or.inr ⟨rfl, Or.inl rfl⟩))
    have h3 := groupsInv_push h2 (by simp [pickClass]) (optGood_lin hna hnb short
      (kind := .lin) (poly := 3) (Or.inr ⟨rfl, Or.inr rfl⟩))
    simpa [pickClass] using h3
  obtain ⟨cls, hBinv⟩ : ∃ cls, GroupsInv ms na nb B cls := by
    rw [← hB]
    refine groupsInv_forIn pools _ ?_ hnd A [0, 1, 2] hAinv ?_
    · intro x hx groups
      obtain ⟨d, pool⟩ := x
      have hp := hpools _ hx
      dsimp only
      split_ifs with hs h2 hne hne'
      · subst h2
        right
        exact ⟨_, rfl, optGood_irrTwo hp (by simpa using hs) _⟩
      · left; rfl
      · right
        exact ⟨_, rfl, optGood_irrLarge hp _ _⟩
      · left; rfl
      · left; rfl
    · intro p hp
      have := (hpools p hp).1
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hinv := stateInv_forIn (ms := ms) (na := na) (nb := nb) (target := target) _ ?_ B.toList
    cls [] _ hBinv.2 (by simpa using hBinv.1) (by
      intro st hst
      simp only [List.mem_toArray, List.mem_singleton] at hst
      subst hst
      exact ⟨by simp, by simp, by simp⟩) st hmem
  · refine ⟨fun pk hpk => (hinv.1 pk hpk).2, hinv.2.1, ?_⟩
    have := hinv.2.2
    omega
  · intro g κ S dp hg hκ hdp
    have hx := fun x (hx : x ∈ dp.toList) => hdp x (Array.mem_toList_iff.1 hx)
    simp only [Id.run, ForInStep.value]
    rw [← Array.forIn_toList]
    refine forIn_id_invariant (fun ndp => ∀ st ∈ ndp, StateInv ms na nb target (κ :: S) st) _ _ _
      (fun st hst => stateInv_mono (hdp st hst) κ) ?_
    intro x hxm ndp hndp
    simp only [Id.run, ForInStep.value]
    refine forIn_id_invariant (fun ndp => ∀ st ∈ ndp, StateInv ms na nb target (κ :: S) st) _ _ _
      hndp ?_
    intro o ho ndp' hndp'
    have hnew := stateInv_step (hx x hxm) (hg o ho) hκ
    simp only [Id.run]
    split
    · intro st hst
      rcases Array.mem_push.1 hst with hst | rfl
      · exact hndp' st hst
      · exact hnew
    · split
      · intro st hst
        rcases Array.mem_or_eq_of_mem_setIfInBounds hst with hst | rfl
        · exact hndp' st hst
        · exact hnew
      · exact hndp'
end FAEST.Crt
