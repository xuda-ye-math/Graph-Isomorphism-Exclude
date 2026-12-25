module

public import Isomorphism.LogSquared.FrameRAM.ColumnGrades
public import Isomorphism.LogSquared.FrameRAM.LockTail
public import Isomorphism.LogSquared.FrameRAM.StackTicket

@[expose] public section

/-! # The actual presentation and source position of a ticket -/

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

abbrev schedule : Blocks.Sections.Presentation j.input b.period :=
  Blocks.Sections.install (residue x) u.domain (residualGens x) (residual_eq x) (bounds x)
    j.coset j.input (Numbering.scheduledGrades s hs u D w t j)

abbrev place (r : factorIndex s hs) : (schedule s hs j).I :=
  (bandData s hs j).position (Numbering.tailLaw j) r

theorem schedule_kernel : (schedule s hs j).kernel = u.small j.coset := by
  dsimp only [schedule,Blocks.Sections.install,Coordinates.install, Numbering.small]
  congr 1
  exact Subsingleton.elim _ _

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
