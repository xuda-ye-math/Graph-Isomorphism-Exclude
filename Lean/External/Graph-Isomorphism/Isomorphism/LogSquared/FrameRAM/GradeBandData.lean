module

public import Isomorphism.LogSquared.FrameRAM.GradePull
public import Isomorphism.LogSquared.FrameRAM.BandProjection

@[expose] public section

/-! # Use the actual ticket space and the opposite operator algebra as the band input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open BasisRAM
attribute [local instance] slotAlg

attribute [local instance] oppositeRing oppositeGroup oppositeAlg opScalars opModule opTower
  coreRing coreGroup

open GI.LogSquared.Positions GI.Service
attribute [local instance] finiteSpace Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite

variable {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    {w : b.Hit} {x : b.Mark} {t : b.group} {u : Numbering x}
    (s : List b.group) (hs : listGroup s = locker x) (j : u.Ticket D w t)

abbrev bandData : @Bands.Data b.node.p _ (corner x)ᵐᵒᵖ (Blocks.Sections.Tail.group j.coset)
    (oppositeRing x) _ (oppositeAlg x) j.input where
  m := _
  n := (layerAxis s hs j).1
  algebra := opBasis x s hs
  base := (layerAxis s hs j).2
  jac := jac x s hs
  radical := jac_span x s hs
  rows := layerBand s hs j
  spans := layerBand_span s hs j

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
