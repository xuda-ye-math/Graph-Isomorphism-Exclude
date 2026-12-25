module

public import GIReduce.Auxiliary.Projection.State

@[expose] public section

/-!
# One complete pair of projection tests

Both projections see the same target and the same old algebras.
Failure ends the computation immediately. Only a pair of successes
can change the origin.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace State

variable [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
variable {p k m j : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
  (a : Basis (Fin m) F A.coeff) (c : Basis (Fin j) F B.coeff)
variable (R : State A B x y l r n)

def advance (u : R.stage.Passes R.target l) (v : R.stage.flip.Passes R.target r) :
    State A B x y l r n :=
  let h := R.live.advance u.unit v.unit u.identity v.identity
  ⟨R.stage.next,shift R.target (extend u.unit) (extend v.unit),
    ⟨u.record (R.records.right.algebra b c).2 (R.records.right.size b c),
     v.record (R.records.left.algebra b a).2 (R.records.left.size b a)⟩,
    h.1,h.2.trans R.same⟩

abbrev Step := Outcome A B x y l r n ⊕
  {T : State A B x y l r n // T.stage = R.stage.next}

def round (hl : listGroup l = ⊤) (hr : listGroup r = ⊤) : R.Step := by
  let := Module.Finite.of_basis b
  let E := R.records.right.algebra b c
  match Stage.trial d b a E.2 R.target l hl (S := R.stage) with
  | .proper hm =>
    refine .inl (.left ⟨R.target,R.stage.E,E,R.records.right.size b c,
      R.stage.cross.right _,hm,?_⟩)
    rintro _ ⟨⟨g,z⟩,h,rfl⟩
    exact (R.still h).1
  | .pass u =>
    let D := R.records.left.algebra b a
    match Stage.trial d b c D.2 R.target r hr (S := R.stage.flip) with
    | .proper hm =>
      refine .inl (.right ⟨R.target,R.stage.D,D,R.records.left.size b a,
        R.stage.flip.cross.right _,hm,?_⟩)
      rintro _ ⟨⟨g,z⟩,h,rfl⟩
      exact (R.still h).2
    | .pass v =>
      exact .inr ⟨R.advance b a c u v,rfl⟩

def finish (hs : R.stage.Stable) : Outcome A B x y l r n := by
  let D := (R.records.left.algebra b a).2
  let C := Coordinates.fromBasis b
  match hu : cyclicUnit d D C x R.target with
  | none =>
    apply Outcome.empty
    rw [← R.same]
    apply R.live.reject hs
    intro he
    have he' := (cyclicUnit_iff d D C x R.target).mpr
      (by rw [Side.rows_space,Side.rows_space]; exact he)
    simp [hu] at he'
  | some u =>
    refine .common ⟨R,hs,u,?_⟩
    have hh := cyclicUnit_correct d D C x R.target
    rw [hu] at hh
    exact hh

end State

end GI.Auxiliary.Projection
