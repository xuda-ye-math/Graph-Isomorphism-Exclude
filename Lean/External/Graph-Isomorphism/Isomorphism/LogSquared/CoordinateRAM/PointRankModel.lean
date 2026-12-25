module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankMeet
public import Isomorphism.LogSquared.FrameRAM.ImageProject

@[expose] public section

/-! # Extend the heavy action to the whole initial panel, including its trivial passive factor -/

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

def world (t : Query) : Node.Model t.node where
  perm := (action t.a).comp (MonoidHom.fst _ _)
  faithful := by
    intro g h e
    exact Prod.ext (faithful t.a e) (Equiv.ext fun _ => @Subsingleton.elim Unit _ _ _)
  agrees _ := rfl

abbrev masked (t : Query) (B : Finset t.node.v.P.I) (g : HeavyProduct t.a.D) :
    HeavyProduct t.a.D := fun j : t.node.v.P.I => if j ∈ B then 1 else g j

def marked (t : Query) (B : Finset t.node.v.P.I) (c : t.a.Cell) : Prop :=
  ∃ j : Fin t.sitesAt.length, t.sitesAt.get j ∈ B ∧
    ((t.a.numberAt (t.sitesAt.get j).val).val = c.1.val)

theorem marked_iff (t : Query) (B : Finset t.node.v.P.I) (c : t.a.Cell) :
    t.marked B c ↔ ∃ j : Heavy t.a.A t.a.w t.a.u, j ∈ B ∧ j.val = t.a.axis c.1 := by
  have eq (j : Heavy t.a.A t.a.w t.a.u) :
      (t.a.numberAt j.val).val = c.1.val ↔ j.val = t.a.axis c.1 := by
    rw [← RosterRead.axis_rank t.a c.1,Fin.val_inj]
    exact (Ordered.number t.a.places).injective.eq_iff
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨_,hj,(eq _).mp he⟩
  rintro ⟨k,hk,he⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show k ∈ t.sitesAt from suborder_full _ _ _)
  exact ⟨j,hj.symm ▸ hk,(eq _).mpr ((congrArg Subtype.val hj).trans he)⟩

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
