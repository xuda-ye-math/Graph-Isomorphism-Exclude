module

public import Isomorphism.LogSquared.FrameRAM.GradeOrdered
public import Isomorphism.LogSquared.FrameRAM.FactorArrow

@[expose] public section

/-! # The ordered field action of a live ticket -/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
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

abbrev Numbering.tailLaw (j : u.Ticket D w t) :
    Law (A := (corner x)ᵐᵒᵖ) (G := Tail.group j.coset) j.input.action.twist
      ((residue x).subgroupOf (Tail.group j.coset)) :=
  Law.ticket (U := u.cover D w) (u.law D w) j

abbrev factorBasis := reducedBasis (opBasis x s hs)
abbrev factorIndex := Index (factorBasis s hs)
abbrev factorLayout := plan (opBasis x s hs)

abbrev factorMotion :=
  motion (opBasis x s hs) (Numbering.tailLaw j)

theorem semiCorner (x : b.Mark) : IsSemisimpleRing
    ((corner x)ᵐᵒᵖ ⧸ Ring.jacobson (corner x)ᵐᵒᵖ) := inferInstance
attribute [local instance] semiCorner

abbrev stepFactor (g : Tail.group j.coset) (r : factorIndex s hs) : factorIndex s hs :=
  (factorMotion s hs j).action.act r (QuotientGroup.mk' _ g)

abbrev stepField (g : Tail.group j.coset) (r : factorIndex s hs) :=
  (FieldAction.hit_iff.mp (show (factorMotion s hs j).action.act r
    (QuotientGroup.mk' _ g) = stepFactor s hs j g r from rfl)).arrow

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
