module

public import Isomorphism.LogSquared.FrameRAM.LockTicket
public import Isomorphism.LogSquared.FrameRAM.LockFilter

@[expose] public section

/-! # The ordered stabilizer lifts agree with the scheduled list -/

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

theorem schedule_arrows (r : factorIndex s hs) :
    (lockList (schedule s hs j) (place s hs j r)).map (schedule s hs j).τ =
      identityArrows s hs j r := by
  dsimp +instances only [lockList, schedule, place, identityArrows, readingsAt,
    Numbering.scheduledGrades, Blocks.Sections.install, Coordinates.install,
    Bands.Data.coordinates, Multiplicity.install, Bands.Data.position, slot, Bands.Data.stage,
    presentation, FieldAction.install, reading, center, motion, Numbering.representatives]
  have a := @Readings.stabilizing _ _ ((residue x).subgroupOf (Tail.group j.coset))
    _ (memberAt u.domain (residualGens x) _)
    (memberAt_iff (residue x) u.domain (residualGens x) (residual_eq x) _)
    (Tail.gens j.coset u.domain.member_iff) b.costCap _ (Classical.typeDecidableEq _)
    (Blocks.readArrow (center (opBasis x s hs) (Numbering.tailLaw j)) r r)
  dsimp +instances only [center, motion, FieldAction.install] at a
  exact a

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
