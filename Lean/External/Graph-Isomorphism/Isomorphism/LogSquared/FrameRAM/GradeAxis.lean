module

public import Isomorphism.LogSquared.FrameRAM.GradeAction

@[expose] public section

/-! # Use the local prime basis on the exact aligned input to the next layer -/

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

abbrev Numbering.stageCover (u : Numbering x) (D : b.node.Book l) (w : b.Hit) :
    Blocks.Sections.Cover (corner x)ᵐᵒᵖ b.node.Z (image x) b.U :=
  u.cover D w

abbrev Numbering.live (j : u.Ticket D w t) :
    (u.stageCover D w).Ticket (window x s hs 0).x (w.destination t) := j

abbrev layerAxis : IndexedBasis b.node.Z j.input.W :=
  ⟨_, (window x s hs 0).inputBasis (Numbering.live s hs j)⟩

def layerBand : List j.input.W := (window x s hs 0).rowsAt (Numbering.live s hs j)

theorem layerBand_span :
    rowSpan b.node.Z (layerBand s hs j) = j.input.band.restrictScalars b.node.Z :=
  (window x s hs 0).rowsAt_span (Numbering.live s hs j)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
