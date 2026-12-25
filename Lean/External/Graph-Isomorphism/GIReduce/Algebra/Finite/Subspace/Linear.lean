module

public import GIReduce.Algebra.Finite.Subspace.Transport
public import GIReduce.Algebra.Finite.ScalarRestriction
public import GIReduce.Algebra.Finite.LinearService

@[expose] public section

/-!
# Returning a solvable linear service reply

Prime-field restriction multiplies the dimension by the extension
degree. The row procedure takes the supplied coordinate systems and a
selector. The abstract service chooses coordinates from the bases.
-/

namespace GI.FiniteAlgebra.Transport.LinearQuestion

open Module Dispatch

universe u v w
variable {F : Type*} {H : Type u} {V : Type v} {P : Type w}
  [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
  [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)

section Input
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Coordinates (ZMod p) F) (a : Coordinates F V)

def frame : Frame.{u,v} p P :=
  let : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : Module.Finite F V := Module.Finite.of_basis q.basis
  let : Finite V := Module.finite_of_finite F
  let := q.solvable
  { G := H, V := V, π := q.faithful, faithful := q.injective, points := q.points,
    full := q.complete, gens := q.generators, generated := q.generated,
    action := restrict (ZMod p) q.action, coords := expanded d a,
    solvable := (restrict (ZMod p) q.action).from_source }

def task : Rows (q.frame d a) :=
  ⟨expandRows (V := V) d.gens q.source,expandRows (V := V) d.gens q.target⟩

omit [DecidableEq P] in
theorem task_exact : (q.task d a).solutions = q.solutions := by
  let : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact Set.ext fun g => expandRows_iff d q.action q.source q.target g

omit [DecidableEq P] in
theorem frame_dimension : (q.frame d a).dimension = finrank (ZMod p) F * q.dimension := by
  let : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  rw [Frame.dimension_eq]
  change finrank (ZMod p) V = _
  rw [← finrank_mul_finrank (ZMod p) F V,finrank_eq_card_basis q.basis,Fintype.card_fin]

variable (σ : Selector.{u,v} p P)

def solve : q.Reply :=
  let r := (q.task d a).solve σ
  { answer := (r.shorten q.faithful q.points q.injective q.complete).answer
    correct := (r.shorten q.faithful q.points q.injective q.complete).correct.trans
      (q.task_exact d a)
    short := fun _ => r.short q.faithful q.points q.injective q.complete }

theorem solve_work :
    let n := finrank (ZMod p) F * q.dimension
    ((q.task d a).solve σ).work ≤ (n+1)^30 * ((n^2+1)^30+1) := by
  rw [← q.frame_dimension d a]
  exact (q.task d a).solve_work σ

noncomputable def solvableReply : q.Reply :=
  q.solve d (Coordinates.fromBasis q.basis) σ

end Input

noncomputable def structuralReply : q.Reply :=
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
  q.solvableReply (Coordinates.fromBasis (finBasis (ZMod (ringChar F)) F)) (structural _ _)

end GI.FiniteAlgebra.Transport.LinearQuestion
