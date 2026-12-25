module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankEntry
public import Isomorphism.LogSquared.FrameRAM.MarkScan

@[expose] public section

/-! # Use the same ordered alphabets for the initial heavy action -/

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

def book (t : Query) : t.node.Book t.sitesAt where
  vec := t.a.vectorList
  dual := t.a.formList
  pos := Roster.position (Hit.sites t.a)
  index := Roster.retrieve (Hit.sites t.a)

def namedElement (t : Query) (g : t.node.H) : Main t.a.D :=
  ⟨assignment t.a.D g,Subgroup.mem_iInf.mpr (assignment_fixed t.a.D g)⟩

theorem localAt (t : Query) (g : HeavyProduct t.a.D) (i : Heavy t.a.A t.a.w t.a.u) :
    t.a.localElement i (t.namedElement g) = g i := by
  change ((coordinates t.a.D).symm g).val.val.base i.val (t.a.A.color i.val) = _
  rw [coordinates_base]
  exact (t.a.D.encode (t.a.A.color i.val)).symm_apply_apply (g i)

set_option maxHeartbeats 700000 in
theorem rowAt (t : Query) (g : HeavyProduct t.a.D) (x : t.node.axes.Frame) :
    t.namedElement g ∈ (globalHeavy t.a.D).row x ↔ g ∈ t.node.axes.row x := by
  erw [Named.row_eq,Named.row_eq,Subgroup.mem_inf,Subgroup.mem_inf,
    Tests.mem,Tests.mem,Tests.mem,Tests.mem]
  have e (i : t.node.v.P.I) :
      (t.node.axes.action i).act g⁻¹ =
        ((t.a.localChart i).matrix (g i)).val.mulVecLin := by
    symm
    change _ = ((GI.LogSquared.Positions.Mixed.Chart.linear t.a.D (t.a.A.color i.val))
      ((g⁻¹ i)⁻¹)).toLinearMap
    erw [Pi.inv_apply,inv_inv]
    rfl
  apply and_congr
  · apply forall_congr'
    intro v
    apply forall_congr'
    intro _
    erw [← Subgroup.inv_mem_iff (x := t.namedElement g),← Subgroup.inv_mem_iff (x := g)]
    change ((globalHeavy t.a.D).action v.1).act (t.namedElement g)⁻¹ v.2 = v.2 ↔ _
    erw [t.a.forward,localAt,← e]
    rfl
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  change (((globalHeavy t.a.D).action v.1).act (t.namedElement g)⁻¹).dualMap v.2 = v.2 ↔ _
  erw [t.a.forward,localAt,← e]
  rfl

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
