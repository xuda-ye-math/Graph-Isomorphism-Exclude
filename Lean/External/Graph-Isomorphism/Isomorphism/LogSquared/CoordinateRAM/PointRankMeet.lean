module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankLetters
public import Isomorphism.LogSquared.FrameRAM.MarkService
public import Isomorphism.LogSquared.CoordinateRAM.PointEqualizer

@[expose] public section

/-! # Supply coset intersections for every embedded subgroup of a root frame comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

open PrefixRead BranchPlan.Reached GI.LogSquared.Positions

abbrev compose (t : Query) {J : Type} [Group J] (u : J →* t.node.H) :=
  (assignment t.a.D).comp u

theorem compInj (t : Query) {J : Type} [Group J] (u : J →* t.node.H)
    (hu : Function.Injective u) : Function.Injective (t.compose u) :=
  ((heavyCore t.a.D).subtype_injective.comp (coordinates t.a.D).symm.injective).comp hu

def meet (t : Query) : t.node.Meets := fun u hu =>
  intersections t.a.D (t.compose u) t.layout t.a.s (t.compInj u hu)

theorem meetRead (h : Displayed Γ q) :
    Node.Intersections Γ (a := fun i => (q i).node) (fun i => (q i).meet) := by
  intro β Δ e inc J _ u hu
  have d := h.pull inc
  refine ⟨d.board.names.total,fun i => (q (e i)).node.faithful.comp (hu i),?_⟩
  intro γ Ω j k y hl hr
  have z := d.pull k
  exact z.board.names.toLengths.equalize z.board.room
    (fun i => (q (e (j i))).layout) (fun i => (q (e (j i))).compose (u (j i)))
    (fun i => (q (e (j i))).compInj _ (hu (j i))) y hl hr

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
