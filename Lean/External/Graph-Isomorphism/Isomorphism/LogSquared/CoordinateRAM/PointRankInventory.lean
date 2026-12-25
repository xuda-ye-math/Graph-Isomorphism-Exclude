module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankIncident
public import Isomorphism.LogSquared.CoordinateRAM.PointRankLevels
public import Isomorphism.LogSquared.FrameRAM.LocalRestore

@[expose] public section

/-! # The displayed query is the empty-pool inventory -/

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

open GI.LogSquared.Positions GI.LogSquared.FrameRAM.Node.Cascade.Dual
open Node.Local PrefixRead

variable (t : Query)

def inventory : Inventory t.node.profile t.radius t.family.widthSum
    (t.radius*t.family.widthSum) where
  recd := t.firstRecord
  single := inferInstanceAs (Unique Unit)
  labels k := (t.chart k).labels
  vectors k := (t.chart k).vectors
  forms k := t.forms k
  sites := ⟨[],(fun k => nomatch k.val),List.nodup_nil⟩
  old k := nomatch k.val
  points k := nomatch k.val
  tests k := nomatch k.val

theorem inventoryFront (k : Heavy t.a.A t.a.w t.a.u) :
    t.inventory.front k = ⟨t.chart k,t.forms k⟩ := by
  have eq : (t.firstRecord.atlas.slots (show t.node.profile.P.I from k)).matrix =
      (t.chart k).act :=
    MonoidHom.ext fun g => LinearEquiv.ext (t.inheritedMatrix k g)
  unfold Inventory.front
  change Tables.mk { t.chart k with act :=
    (t.firstRecord.atlas.slots (show t.node.profile.P.I from k)).matrix }
    (t.forms k) = _
  rw [eq]

theorem inventoryCost : t.inventory.bitCost = t.rate.passive := by
  change 66 * ∑ i : Empty, passiveWidth (emptyFamily t.a.p t.radius i) = 0
  simp

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
