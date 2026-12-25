module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossJoint

@[expose] public section

/-! # The declared maximum score for all re-entry problems -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
variable (c : Cross)
theorem half :
    (∑ j, (c.takeFirst.piece c.site c.projection c.account j).weight) ≤ c.u / 2 :=
  (@Pick.half _ _ _ _ _ _ _ _ _ _ _ _ _ _ c.site c.projection c.pass c.takeFirst
    (fun i => (c.slot i).indices) _ c.account _ c.leaderType
    (fun i => (c.slot i).simple) (fun i => (c.slot i).perfect) (fun i => (c.slot i).finite)
    c.finiteGroup c.A c.fields _ c.main c.imagesOnto (data_small c.data.passive)
      c.strict c.threshold).trans (Nat.div_le_div_right c.data.score)
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
