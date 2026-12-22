/-
  assay-faest - FAEST signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import FAEST.Verify
public import Assay.BinaryField.Words

/-!
# Every sink takes the same constraints

The constraint system (`FAEST.ParamSet.owfConstraints`) is written once, generic in where each
constraint goes (`FAEST.ConstraintSink`): the prover's sink hashes a constraint's coefficients,
the verifier's its value at `Δ`. The system's control flow never reads the sink's state, so
running it on any sink is feeding that sink one list of constraints, the one the recording sink
`ConstraintSink.collect` keeps (`owfConstraints_eq_feed`). The proof is naturality: a map of
states that commutes with taking a constraint commutes with the whole system
(`owfConstraints_map`), through loops in `Id` that keep a relation between their states
(Assay's `forIn_range_rel`).

## Main definitions

* `FAEST.ConstraintSink.Hom` — a map of sink states that commutes with taking a constraint.
* `FAEST.ConstraintSink.collect`, `FAEST.ConstraintSink.feed` — recording the constraints, and
  feeding a recorded list to a sink.
* `FAEST.ParamSet.owfConstraintList` — the one-way function's constraints on given wires.

## Main results

* `FAEST.ParamSet.owfConstraints_map` — the constraint system commutes with maps of sinks.
* `FAEST.ParamSet.owfConstraints_eq_feed` — every sink takes the recorded constraints.
-/

@[expose] public section

namespace FAEST

/-- A map between the states of two sinks that commutes with taking a constraint. -/
structure ConstraintSink.Hom {σ τ : Type} (s : ConstraintSink σ) (t : ConstraintSink τ) where
  /-- The map on states. -/
  toFun : σ → τ
  /-- It commutes with a constraint of degree two. -/
  deg2 : ∀ z c, toFun (s.deg2 z c) = t.deg2 (toFun z) c
  /-- It commutes with a constraint of degree seven. -/
  deg7 : ∀ z c, toFun (s.deg7 z c) = t.deg7 (toFun z) c

namespace ParamSet

variable (p : ParamSet)

/-- The encryption constraints of a block commute with maps of sinks. -/
theorem encConstraints_map {σ τ : Type} (ctx : ProverCtx) {s : ConstraintSink σ}
    {t : ConstraintSink τ} (φ : ConstraintSink.Hom s t) (z : σ) (input output w k : Wires) :
    φ.toFun (p.encConstraints ctx s z input output w k) =
      p.encConstraints ctx t (φ.toFun z) input output w k := by
  -- The outer loop keeps `φ` between the states and the same AES state; the inner loop `φ`.
  unfold encConstraints
  refine Assay.forIn_range_rel
    (fun (x : σ × Wires) (y : τ × Wires) => φ.toFun x.1 = y.1 ∧ x.2 = y.2)
    _ _ _ _ _ ⟨rfl, rfl⟩ ?_ |>.1
  rintro r - ⟨x, st⟩ ⟨y, st'⟩ ⟨hxy, rfl⟩
  dsimp only at hxy ⊢
  simp only [Id.run_bind]
  split <;> refine ⟨Assay.forIn_range_rel (fun x y => φ.toFun x = y) _ _ _ _ _ hxy ?_, rfl⟩ <;>
    exact fun j _ x y hxy => by simp only [Assay.ForInStep.Rel, Id.run, pure]; rw [φ.deg7, hxy]

/-- The key schedule's constraints commute with maps of sinks; the round keys do not depend on
the sink. -/
theorem expkeyConstraints_map {σ τ : Type} (ctx : ProverCtx) {s : ConstraintSink σ}
    {t : ConstraintSink τ} (φ : ConstraintSink.Hom s t) (z : σ) (w : Wires) :
    Prod.map φ.toFun id (p.expkeyConstraints ctx s z w) =
      p.expkeyConstraints ctx t (φ.toFun z) w := by
  -- The outer loop keeps `φ` between the states and the same word index; the inner loop `φ`.
  unfold expkeyConstraints
  dsimp only
  simp only [Id.run_bind, Id.run_pure, Prod.map_apply, id]
  congr 1
  refine (Assay.forIn_range_rel
    (fun (x : σ × ℕ) (y : τ × ℕ) => φ.toFun x.1 = y.1 ∧ x.2 = y.2)
    _ _ _ _ _ ⟨rfl, rfl⟩ ?_).1
  rintro jj - ⟨x, st⟩ ⟨y, st'⟩ ⟨hxy, rfl⟩
  dsimp only at hxy ⊢
  simp only [Id.run_bind]
  refine ⟨Assay.forIn_range_rel (fun x y => φ.toFun x = y) _ _ _ _ _ hxy ?_, rfl⟩
  exact fun j _ x y hxy => by
    simp only [Assay.ForInStep.Rel, Id.run, pure]; rw [φ.deg2, φ.deg2, hxy]

/-- **The constraint system commutes with maps of sinks.** -/
theorem owfConstraints_map {σ τ : Type} (ctx : ProverCtx) {s : ConstraintSink σ}
    {t : ConstraintSink τ} (φ : ConstraintSink.Hom s t) (z : σ) (w : Wires)
    (owfIn owfOut : ByteArray) :
    φ.toFun (p.owfConstraints ctx s z w owfIn owfOut) =
      p.owfConstraints ctx t (φ.toFun z) w owfIn owfOut := by
  -- The key bit constraint, the key schedule (`expkeyConstraints_map`), then each block
  -- (`encConstraints_map`).
  unfold owfConstraints
  dsimp only
  split
  · simp only [Id.run_bind, Id.run_pure]
    refine (Assay.forIn_range_rel
      (fun (x : σ × Wires) (y : τ × Wires) => φ.toFun x.1 = y.1 ∧ x.2 = y.2)
      _ _ _ _ _ ⟨φ.deg2 _ _, rfl⟩ ?_).1
    rintro b - ⟨x, st⟩ ⟨y, st'⟩ ⟨hxy, rfl⟩
    dsimp only at hxy ⊢
    split <;> exact ⟨by rw [p.encConstraints_map ctx φ, hxy], rfl⟩
  · simp only [Id.run_bind, Id.run_pure]
    have hk := p.expkeyConstraints_map ctx φ (s.deg2 z (Poly.mul ctx.F (w.poly 0) (w.poly 1))) w
    rw [φ.deg2] at hk
    rw [← hk]
    refine (Assay.forIn_range_rel
      (fun (x : σ × Wires) (y : τ × Wires) => φ.toFun x.1 = y.1 ∧ x.2 = y.2)
      _ _ _ _ _ ⟨rfl, rfl⟩ ?_).1
    rintro b - ⟨x, st⟩ ⟨y, st'⟩ ⟨hxy, rfl⟩
    dsimp only at hxy ⊢
    split <;> exact ⟨by rw [p.encConstraints_map ctx φ, hxy]; rfl, rfl⟩
end ParamSet

/-- A constraint taken by a sink: of degree seven (`true`) or two (`false`), and its polynomial. -/
abbrev Constraint := Bool × Poly

/-- The sink that records the constraints in order. -/
def ConstraintSink.collect : ConstraintSink (List Constraint) :=
  ⟨fun l c => l ++ [(false, c)], fun l c => l ++ [(true, c)]⟩

/-- Take one recorded constraint. -/
def ConstraintSink.take {σ : Type} (s : ConstraintSink σ) (z : σ) (c : Constraint) : σ :=
  if c.1 then s.deg7 z c.2 else s.deg2 z c.2

/-- Take the recorded constraints in order, from the state `z`. -/
def ConstraintSink.feed {σ : Type} (s : ConstraintSink σ) (z : σ) (l : List Constraint) : σ :=
  l.foldl s.take z

/-- Feeding the record is a map of sinks. -/
def ConstraintSink.feedHom {σ : Type} (s : ConstraintSink σ) (z : σ) :
    ConstraintSink.Hom ConstraintSink.collect s where
  toFun := s.feed z
  deg2 l c := by simp [ConstraintSink.feed, ConstraintSink.collect, ConstraintSink.take]
  deg7 l c := by simp [ConstraintSink.feed, ConstraintSink.collect, ConstraintSink.take]

/-- Feeding two lists is feeding their concatenation. -/
theorem ConstraintSink.feed_append {σ : Type} (s : ConstraintSink σ) (z : σ)
    (l₁ l₂ : List Constraint) : s.feed z (l₁ ++ l₂) = s.feed (s.feed z l₁) l₂ := by
  -- A fold over an append.
  simp [ConstraintSink.feed, List.foldl_append]

namespace ParamSet

variable (p : ParamSet)

/-- The one-way function's constraints on the wires `w`, in the order the sinks take them. -/
def owfConstraintList (ctx : ProverCtx) (w : Wires) (owfIn owfOut : ByteArray) :
    List Constraint :=
  p.owfConstraints ctx .collect [] w owfIn owfOut

/-- **Every sink takes the same constraints**: running the constraint system on a sink is
feeding it the recorded list. -/
theorem owfConstraints_eq_feed {σ : Type} (ctx : ProverCtx) (s : ConstraintSink σ) (z : σ)
    (w : Wires) (owfIn owfOut : ByteArray) :
    p.owfConstraints ctx s z w owfIn owfOut = s.feed z (p.owfConstraintList ctx w owfIn owfOut) :=
  (p.owfConstraints_map ctx (s.feedHom z) [] w owfIn owfOut).symm

end ParamSet

end FAEST
