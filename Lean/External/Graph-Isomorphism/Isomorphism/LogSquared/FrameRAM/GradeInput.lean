module

public import Isomorphism.LogSquared.FrameRAM.ImageResidualRead
public import GIReduce.LogSquared.Positions.BlockRowProgram

@[expose] public section

/-! # Build a graded comparison using the computed lifts and the prime-field dimension -/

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

def Numbering.domain : Domain (image x) (Fin u.degree) where
  ρ := RightAction.ofPerm u.act
  faithful := by rw [RightAction.toPerm_ofPerm]; exact u.faithful
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def initial (x : b.Mark) := (stabilizerGens D w x).map (send x)

theorem initial_top (x : b.Mark) : listGroup (initial D w x) = ⊤ := by
  rw [initial,listGroup_map,stabilizerTop,Subgroup.map_top,MonoidHom.range_eq_top.mpr (onto x)]

theorem finiteSpace (b : Sheet) : Finite b.U := by
  let _ : Finite b.node.V := Module.finite_of_finite b.node.F
  exact Finite.of_injective _ b.U.subtype_injective

attribute [local instance] finiteSpace

abbrev Numbering.cover :=
  rowCover b.lifts (b.node.inside b.B) b.marks x b.outside b.outside_ker
    (u.lifts D w).pick (u.pick D w) b.node.Z

abbrev Numbering.Ticket := (u.cover D w).Ticket b.origin (w.destination t)

abbrev Numbering.Grades := ∀ j : u.Ticket D w t,
  Required (residue x) u.domain (residualGens x) (residual_eq x) j.coset j.input b.costCap

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
