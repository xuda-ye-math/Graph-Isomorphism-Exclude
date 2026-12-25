module

public import Isomorphism.LogSquared.FrameRAM.ImageMeet
public import GIReduce.LogSquared.Positions.TreePassiveResidualList

@[expose] public section

/-! # Identify the residual kernel and bound all subsequent grading quotients -/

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

open GI.Service
variable {b : Sheet} (x : b.Mark)

abbrev rowMap := b.group.subtype.comp (b.stop x).subtype
abbrev residue := Batch.residual b.K (rowMap x) (send x)

theorem residue_normal : (residue x).Normal :=
  Batch.residual_normal _ _ _ (onto x)

def fixedLabel (a : b.K) : b.stop x :=
  ⟨⟨a.val,b.included a.property⟩,b.fixedMark _ a.property x⟩

abbrev residualGens := Batch.residualList b.K (send x) (fixedLabel x) b.s b.correct

theorem residual_eq : listGroup (residualGens x) = residue x :=
  Batch.residual_group _ _ _ _ _ _ (b.group.subtype_injective.comp (b.stop x).subtype_injective)
    (fun _ => rfl)

abbrev costCap (b : Sheet) := Passive.cap b.B b.node.v.P.u
abbrev period (b : Sheet) := Passive.rowPeriod b.B b.node.v.P.w

attribute [local instance] residue_normal

theorem bounds : Blocks.Sections.Bounds (residue x) b.costCap b.period := by
  let _ := Finite.of_injective _ b.node.faithful
  exact Passive.rowBounds b.node.axes (perm b.node.v.q.incl) b.node.labels b.B b.node.detects
    b.R b.node.v.P.u b.node.v.P.size b.node.left b.node.z.t Test.familyCap x
    b.node.v.P.w b.node.v.P.periods

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
