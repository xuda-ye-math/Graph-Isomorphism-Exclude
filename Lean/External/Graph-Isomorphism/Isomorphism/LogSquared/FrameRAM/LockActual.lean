module

public import Isomorphism.LogSquared.FrameRAM.LockChild
public import Isomorphism.LogSquared.FrameRAM.LockBand

@[expose] public section

/-! # Interpret the actual quotient data as a record without changing the schedule -/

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

def record : @Bands.Record b.node.p _ (corner x)ᵐᵒᵖ (Tail.group j.coset) (oppositeRing x) _
    (oppositeAlg x) j.input ((residue x).subgroupOf (Tail.group j.coset)) inferInstance b.period where
  d := bandData s hs j
  H := Numbering.tailLaw j
  check := memberAt u.domain (residualGens x) _
  ok := memberAt_iff (residue x) u.domain (residualGens x) (residual_eq x) _
  s := Tail.gens j.coset u.domain.member_iff
  cap := b.costCap
  top := Tail.top j.coset u.domain.member_iff
  small := Numbering.transversalBound j.coset
  period := (bounds x _).2
  Y := Fin u.degree
  eqG := (schedule s hs j).eqG
  domain := u.domain.restrict (Tail.group j.coset)

theorem record_eq : (record s hs j).showGrade = schedule s hs j := by
  dsimp only [Bands.Record.showGrade, record, schedule, Blocks.Sections.install,
    Numbering.scheduledGrades, Bands.Data.stage]
  rfl

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
