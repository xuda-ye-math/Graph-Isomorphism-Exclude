module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankProfile

@[expose] public section

/-! # The first frame stays inside the budget of the displayed chart -/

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

attribute [local instance] Node.restrict GI.LogSquared.FrameRAM.Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

def within (t : Query) (s : Node.Profile) : Prop :=
  s.z = t.node.z ∧ s.degree = t.node.degree ∧ Group.IsSolvable s.passive ∧
    Nonempty (s.Record t.radius t.family.widthSum (t.radius*t.family.widthSum))

theorem rootWithin (t : Query) : t.within t.node.profile :=
  ⟨rfl,rfl,row_solvable t.a.D t.layout t.model t.b t.left t.right,⟨t.firstRecord⟩⟩

theorem within_restrict {t : Query} {s w : Node.Profile} (h : t.within s)
    (e : s.Restricts w) : t.within w := by
  have d := e.record h.2.2.2
  obtain ⟨J,hJ,rfl⟩ := e
  have _ := h.2.2.1
  exact ⟨h.1,h.2.1,Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective hJ),d⟩

theorem within_delete {t : Query} {s w : Node.Profile} (h : t.within s)
    (e : s.Deletes w) : t.within w := by
  have d := e.record h.2.2.2
  have hs := e.solvable h.2.2.1
  obtain ⟨B,J,hJ,rfl⟩ := e
  exact ⟨h.1,h.2.1,hs,d⟩

theorem within_turn {t : Query} {v : GI.LogSquared.FrameRAM.Node}
    (h : t.within v.profile) (g : v.StrictInput) :
    ∃ a : v.profile.Record t.radius t.family.widthSum (t.radius*t.family.widthSum),
      Nonempty (v.Turn a) := by
  obtain ⟨a⟩ := h.2.2.2
  have ht : v.z.t = DualAxis.threshold := (congrArg Limits.t h.1).trans t.firstThreshold
  exact ⟨a,v.turn a t.main t.covers t.radius_le ht.ge g⟩

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
