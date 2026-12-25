module

public import Isomorphism.LogSquared.FrameRAM.GradeOrdered
public import Isomorphism.LogSquared.FrameRAM.RadicalPass

@[expose] public section

/-! # Use the actual projected corner, action and compressed generators -/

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

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet
open GI.Service Blocks.Operators Blocks.Sections
attribute [local instance] subModule subTower residue_normal
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite

variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) {x : b.Mark} (t : b.group) (u : Numbering x)

attribute [local instance] finiteSpace
variable {p : b.node.Model} (R : Model.Room p)

attribute [local instance] finiteImage


def Numbering.fullSeeds : Seeds (image x) where
  entries := u.domain.reduce (initial D w x)
  top := (u.domain.reduce_eq _).trans (initial_top D w x)
  short := by
    have h := compressWith_order u.domain.member_iff (initial D w x)
    rw [listGroup_compressWith u.domain.member_iff,initial_top] at h
    exact h.trans (Subgroup.card_le_card_group _)

attribute [local instance] coeffAlg coeffTower oppTower slotModule slotTower slotAlg
  oppositeRing oppositeGroup oppositeAlg opScalars opModule opTower coreRing coreGroup finiteCorner

def Numbering.pass : RadicalPass.Job where
  K := b.node.Z
  A := (corner x)ᵐᵒᵖ
  ring := oppositeRing x
  algebra := oppositeAlg x
  finiteA := Module.Finite.of_finite
  V := b.U
  base := b.subModule
  moduleA := opModule x
  tower := opTower x
  finiteV := Module.Finite.of_finite
  G := image x
  U := u.cover D w
  x := b.origin
  y := w.destination t
  n := u.degree
  act := u.act
  faithful := u.faithful
  seeds := u.fullSeeds D w

theorem Numbering.pass_labels :
    (u.pass D w t).labels = w.required x t :=
  Blocks.Operators.row_labels b.lifts (b.node.inside b.B) b.marks x b.outside
    b.outside_ker (u.lifts D w).pick (u.pick D w) b.node.Z b.origin w.success.inside t

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
