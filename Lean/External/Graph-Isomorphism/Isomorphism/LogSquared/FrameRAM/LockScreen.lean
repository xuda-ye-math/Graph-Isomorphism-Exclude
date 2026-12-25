module

public import Isomorphism.LogSquared.FrameRAM.LockAccess
public import Isomorphism.LogSquared.FrameRAM.LockActual

@[expose] public section

/-! # Transfer the exact lock list to the common grade record -/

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

theorem record_seeds (r : factorIndex s hs) :
    ((record s hs j).seeds r).entries.map (fun g => (u.host j.coset).act g.val) =
      (lockSeeds (schedule s hs j) (place s hs j r)).entries.map (fun g => u.act g.val.val) := by
  dsimp +instances only [Bands.Record.seeds, Bands.Record.atSlot, record, schedule,
    Numbering.scheduledGrades, Blocks.Sections.install, Bands.Record.showGrade,
    Bands.Data.stage, place, Numbering.host, MonoidHom.comp_apply, Subgroup.subtype_apply]
  rfl

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
