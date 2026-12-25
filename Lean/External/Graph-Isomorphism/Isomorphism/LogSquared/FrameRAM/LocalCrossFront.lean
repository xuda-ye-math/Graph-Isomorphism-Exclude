module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossHalf
public import Isomorphism.LogSquared.FrameRAM.LocalCrossWidth
public import Isomorphism.LogSquared.FrameRAM.LocalCrossLeaders
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEncode

@[expose] public section

/-! # Ordering the next active family by the first occurrence of its kernel -/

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

def front : Front c.v.p c.r where
  I := c.L
  T j := (c.localAt (c.foremost j).1).k.T (c.foremost j).2
  group j := inferInstanceAs (Group (c.chosen j).deck.G)
  eqT _ := Classical.typeDecidableEq _
  b j := (c.localAt (c.foremost j).1).piece (c.foremost j).2
  sites := c.order
  labels j := (c.chosen j).labels
  vectors j := (c.chosen j).base.vectors
  forms j := (c.chosen j).forms
  names j := (c.chosen j).vectors
  tests j := (c.chosen j).tests

end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
