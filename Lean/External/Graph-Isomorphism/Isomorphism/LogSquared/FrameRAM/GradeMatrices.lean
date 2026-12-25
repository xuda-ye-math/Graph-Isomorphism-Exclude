module

public import Isomorphism.LogSquared.FrameRAM.GradeBandMove
public import Isomorphism.LogSquared.FrameRAM.GradeBandEnds
public import Isomorphism.LogSquared.FrameRAM.MultiplicityChart

@[expose] public section

/-! # Build every live grade with the computed multiplicity bases -/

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

open Multiplicity

def Numbering.matrixGrades (u : Numbering x) (D : b.node.Book l) (w : b.Hit) (t : b.group) :
    u.Grades D w t := by
  intro q
  let d := bandData s hs q
  exact Multiplicity.install q.input (d.chart (Numbering.tailLaw q)) _ _ _ _
    (Tail.top q.coset u.domain.member_iff)
    (by rw [Subgroup.index_eq_card]; exact (bounds x _).1)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
