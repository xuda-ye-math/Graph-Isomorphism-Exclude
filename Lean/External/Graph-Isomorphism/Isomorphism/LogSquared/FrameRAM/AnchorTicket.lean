module

public import Isomorphism.LogSquared.FrameRAM.Anchor
public import Isomorphism.LogSquared.FrameRAM.ShelfInput

@[expose] public section

/-! # Embed each actual ticket in the image used by its parent -/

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

attribute [local instance] finiteCorner residue_normal Splitting.Reduction.finiteResidue
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction Blocks.Motion Blocks.Sections

attribute [local instance] finiteImage semiCorner

def anchor (p : b.node.Model) : Anchor x p where
  A := (corner x)ᵐᵒᵖ
  G := Tail.group j.coset
  ring := oppositeRing x
  algebra := oppositeAlg x
  finiteA := finiteCorner x
  layer := j.input
  N := (residue x).subgroupOf (Tail.group j.coset)
  bound := b.period
  z := record s hs j
  embed := (Tail.group j.coset).subtype
  injective := (Tail.group j.coset).subtype_injective

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
