module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightResult

@[expose] public section

/-! # Read the exact answer on the original lifted points -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer

variable {q : α → LightCall} (h : LightRAM.Root.Data Γ (fun i => (q i).root))
include h

theorem convert : EqualizerRAM.Convert Γ (fun i => (q i).root.act)
    (fun i => (q i).root.tail.comp (q i).node.η) := by
  refine ⟨h.degree.add h.width,?_⟩
  intro β Δ e k he g hg
  exact EqualizerRAM.Slots.suffix
    (p := fun i => (q (e i)).root.prefixAct (g i))
    (h.degree.pull e k he) (h.width.pull e k he) hg

theorem compute (hc : LightRAM.Choices) : Word Γ (fun i => (q i).result) := by
  have w := LightRAM.Root.solve hc h (fun i => (q i).depth)
  have a := (convert h).reply (fun i => (q i).solution.answer)
    (w.congr fun i => (q i).output)
  exact a.congr fun i => (q i).stored

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
