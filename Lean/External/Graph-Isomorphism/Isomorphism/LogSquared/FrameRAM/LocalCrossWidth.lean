module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossJoint
public import GIReduce.LogSquared.Positions.TreeDualPickWidth

@[expose] public section

/-! # The width of a child with its full correlated passive group -/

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

abbrev fixed (i : c.I) := (c.slot i).fixed
abbrev old := c.b.recd.B
abbrev next := Sum.elim c.old c.fixed
abbrev background := nextPassive c.data.passive c.fixed c.site c.projection c.pass

theorem size :
    currentWidth (c.takeFirst.piece c.site c.projection c.account) (Sum.elim c.old c.fixed) ≤
      c.width :=
  c.takeFirst.width c.fixed c.site c.projection c.account (B := c.old)
    (fun i => (c.slot i).price)
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
