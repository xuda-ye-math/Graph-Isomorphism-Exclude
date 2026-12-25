module

public import Isomorphism.LogSquared.FrameRAM.GradePass
public import Isomorphism.LogSquared.FrameRAM.LockReduce

@[expose] public section

/-! # Read precisely the generators used to start a projected sweep -/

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


theorem Numbering.generatorRows :
    (initial D w x).map u.act =
      (stabilizerGens D w x).map (u.act.comp (send x)) := by
  rw [initial,List.map_map]
  rfl

theorem Numbering.seedOrder :
    compressGenerators ((initial D w x).map u.act) =
    (u.pass D w t).seeds.entries.map u.act := by
  have h := GI.RAM.Window.compress_map u.act u.faithful u.domain.member_iff groupMember_spec
    (initial D w x)
  simp only [Numbering.pass,Numbering.fullSeeds,Domain.reduce,compressGenerators]
  exact h

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
