module

public import Isomorphism.LogSquared.FrameRAM.GradeReply
public import GIReduce.LogSquared.Positions.BlockMotionOrdered

@[expose] public section

/-! # Check the inner ambiguity on every live grade for the actual paired lifts -/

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
open Blocks.Motion

theorem Numbering.law :
    Law (u.cover D w).twist (residue x) :=
  of_projection b.lifts (b.node.inside b.B) b.marks x b.outside b.outside_ker
    (u.lifts D w).pick (u.pick D w) b.node.Z b.K
    (Passive.commutes b.node.axes b.node.passiveMap b.node.labels b.node.detects b.B b.R)
    b.fixed

abbrev Numbering.Pieces (j : u.Ticket D w t) :=
  Blocks.Motion.Presentation b.node.p j.input.action.twist
    ((residue x).subgroupOf (Tail.group j.coset))

theorem Numbering.pieces (j : u.Ticket D w t) : Nonempty (u.Pieces D w t j) :=
  present b.node.p (Law.ticket (U := u.cover D w) (u.law D w) j)

def Numbering.setup (pieces : ∀ j, u.Pieces D w t j) : u.Grades D w t := by
  intro j
  exact Blocks.Motion.install j.input (pieces j) _ _ _ _ (Tail.top j.coset u.domain.member_iff)
    (by rw [Subgroup.index_eq_card]; exact (bounds x _).1)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
