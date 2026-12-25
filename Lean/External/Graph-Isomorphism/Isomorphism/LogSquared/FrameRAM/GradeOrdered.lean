module

public import Isomorphism.LogSquared.FrameRAM.GradeTwist

@[expose] public section

/-! # Supply all live tickets with one ordered semisimple presentation -/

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

theorem finiteCorner (x : b.Mark) : Finite (corner x)ᵐᵒᵖ := by
  have : Finite (corner x) := Blocks.Operators.finite (localRing x)
  exact Finite.of_injective unop unop_injective

attribute [local instance] finiteCorner residue_normal
open Splitting.Reduction Blocks.Motion

def Numbering.orderedPieces (j : u.Ticket D w t) : u.Pieces D w t j :=
  presentation (opBasis x s hs) (Law.ticket (U := u.cover D w) (u.law D w) j)

def Numbering.orderedGrades (u : Numbering x) (D : b.node.Book l) (w : b.Hit) (t : b.group) :
    u.Grades D w t :=
  u.setup D w t (fun q => Numbering.orderedPieces s hs q)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
