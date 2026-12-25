module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossFront
public import Isomorphism.LogSquared.FrameRAM.LocalCrossRearCodes

@[expose] public section

/-! # The ordered child inherits the local width and half the active score -/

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
open ListedPair.Strata ListedPair.Strata.Layout
variable (c : Cross)

theorem front_score : c.front.score ≤ c.u / 2 := c.half

theorem next_width : currentWidth c.front.b c.rear.B ≤ c.width := c.size

def board (fit : c.W ≤ 2^c.r*c.r) : Board where
  p := c.v.p
  r := c.r
  W := c.W
  u := c.u / 2
  d := c.front
  s := c.rear
  pos := Inventory.positive c.large
  fits := fit
  total := c.next_width.trans c.data.sum
  score := c.front_score
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
