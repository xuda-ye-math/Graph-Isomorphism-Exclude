module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossWidth
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutConcatenate

@[expose] public section

/-! # Keep the old passive list and the new nonzero fixed spaces in order -/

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

abbrev support := Supported c.fixed
abbrev forget : c.support → c.I := Subtype.val

def stationary : PassiveList c.fixed where
  sites := Subtable.table c.forget c.sites Subtype.val_injective
  labels j := (c.localAt j.val).quiet.labels
  vectors j := (c.localAt j.val).quiet.vectors
  forms j := (c.localAt j.val).fixedForms

def previous : PassiveList c.old where
  sites := c.b.sites
  labels := c.b.old
  vectors := c.b.points
  forms := c.b.tests

def rear : Rear c.v.p c.r :=
  (c.previous.merge c.stationary).rear c.background c.b.single

theorem rear_pool : c.rear.pool = c.b.pool ++ c.stationary.pool :=
  c.previous.pool_merge c.stationary
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
