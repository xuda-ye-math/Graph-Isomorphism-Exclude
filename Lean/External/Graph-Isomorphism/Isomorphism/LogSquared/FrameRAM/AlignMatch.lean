module

public import Isomorphism.LogSquared.FrameRAM.AlignSheet

@[expose] public section

/-! # Recover the actual row base point from a successful alignment reply -/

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
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
variable (b : Sheet)

structure Hit (b : Sheet) where
  coset : GeneratorCoset b.node.H
  eq : b.reply.answer = some coset

namespace Hit
variable {b} (w : b.Hit)

theorem exactSet : RightSet (listGroup w.coset.generators) w.coset.rep =
    b.node.alignSet b.K :=
  (congrArg answers w.eq.symm).trans b.reply.sound

theorem generated : listGroup w.coset.generators = b.group :=
  Batch.source_group _ _ _ w.exactSet

theorem aligned : w.coset.rep ∈ b.node.alignSet b.K :=
  w.exactSet ▸ mem_rightSet_self _ _

abbrev unit := (b.node.alignUnit b.s w.coset.rep).getD 1

theorem chosen : b.node.alignUnit b.s w.coset.rep = some w.unit :=
  (b.carries b.node.right w.coset.rep w.aligned).1

def success : Batch.Success b.R b.K b.node.left b.node.right where
  tail := w.coset.rep
  unit := w.unit
  carries := (b.carries b.node.right w.coset.rep w.aligned).2
  gens := asMembers b.group w.coset.generators w.generated
  top := asMembers_generated _ _ _
  short := by
    rw [asMembers,List.length_map,List.length_attach]
    exact b.reply.short w.coset w.eq

end Hit

theorem reject (e : b.reply.answer = none) : b.node.solutions = ∅ := by
  have h : b.node.solutions ⊆ b.node.alignSet b.K :=
    Batch.necessary b.R b.K b.node.left b.node.right
  rw [← show answers b.reply.answer = b.node.alignSet b.K from b.reply.sound,e] at h
  exact Set.eq_empty_of_subset_empty h

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
