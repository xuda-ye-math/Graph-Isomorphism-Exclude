module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJoint

@[expose] public section

/-! # One common action at the selected simple factors -/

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
def junction (d : c.Split) (fit : c.W ≤ 2^c.r*c.r) : Junction where
  q := c.board fit
  S := c.group
  n := c.v.degree
  action := c.action
  faithful := c.v.faithful.comp c.group.subtype_injective
  seeds := c.generators d
  top := c.top d
  π := c.quotient
  onto := c.onto
  D := c.group ⧸ c.drop.ker
  δ := c.δ
  M := c.mass
  layer := c.layer
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
