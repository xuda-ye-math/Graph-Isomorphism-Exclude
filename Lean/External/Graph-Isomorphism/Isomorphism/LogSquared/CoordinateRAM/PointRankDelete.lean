module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankModel

@[expose] public section

/-! # Delete exactly the labeled cells of a batch from the heavy action -/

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

variable (t : Query) (B : Finset t.node.v.P.I) (g : HeavyProduct t.a.D)
    (c : t.a.Cell)

theorem base_delete (h : t.marked B c) :
    (assignment t.a.D (t.masked B g)).val.base (t.a.axis c.1) = 1 := by
  obtain ⟨j,hj,e⟩ := (t.marked_iff B c).mp h
  rw [← e]
  change ((coordinates t.a.D).symm (t.masked B g)).val.val.base j.val = _
  have he : t.masked B g j = 1 := ite_eq_left hj
  rw [coordinates_base,he,map_one]
  rfl

theorem base_keep (h : ¬t.marked B c) :
    (assignment t.a.D (t.masked B g)).val.base (t.a.axis c.1) =
      (assignment t.a.D g).val.base (t.a.axis c.1) := by
  let y := t.a.axis c.1
  by_cases hy : Nat.clog 2 (t.a.u+2) ≤ t.a.w (t.a.A.color y)
  · let j : Heavy t.a.A t.a.w t.a.u := ⟨y,hy⟩
    have e : j ∉ B := fun hj => h ((t.marked_iff B c).mpr ⟨j,hj,rfl⟩)
    change ((coordinates t.a.D).symm (t.masked B g)).val.val.base j.val =
      ((coordinates t.a.D).symm g).val.val.base j.val
    have he : t.masked B g j = g j := ite_eq_right e
    rw [coordinates_base,coordinates_base,he]
  change GI.LogSquared.Positions.Mixed.Chart.baseAt t.a.D
    (fun j => t.a.D.encode _ (t.masked B g j)) y =
      GI.LogSquared.Positions.Mixed.Chart.baseAt t.a.D (fun j => t.a.D.encode _ (g j)) y
  simp only [GI.LogSquared.Positions.Mixed.Chart.baseAt,dite_eq_right hy]

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
