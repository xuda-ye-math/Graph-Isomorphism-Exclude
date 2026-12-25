module

public import Isomorphism.LogSquared.FrameRAM.ScheduleInput
public import Isomorphism.LogSquared.FrameRAM.ShelfLists

@[expose] public section

/-! # The two input lists in the stack host use the same order as the ticket -/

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

theorem record_kernel :
    (record s hs j).reduced.map (u.host j.coset).act =
      (u.small j.coset).map (fun g => u.act g.val) := by
  have e := (Bands.Record.kernel_eq (record s hs j)).symm.trans
    ((congrArg Blocks.Sections.Presentation.kernel (record_eq s hs j)).trans
      (schedule_kernel s hs j))
  exact congrArg (List.map (fun g : Tail.group j.coset => u.act g.val)) e

theorem record_scan :
    (record s hs j).scanned.map (u.host j.coset).act =
      (u.representatives j.coset).map (fun g => u.act g.val) := by
  dsimp only [record, Bands.Record.scanned, Numbering.host, Numbering.representatives]
  rfl

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
