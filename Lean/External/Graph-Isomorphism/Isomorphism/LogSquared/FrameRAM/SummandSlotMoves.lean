module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotRule

@[expose] public section

/-! # Uniform multiplication rules on paired positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Slot
namespace Read
variable {u : α → Slot} (h : Read Γ u)
include h

theorem rules : FiniteTable.Rule (G := fun i => ↥(u i).D.position)
    Γ (fun i => (u i).labels) := by
  refine ⟨h.total,?_⟩
  intro β Δ e inc
  exact (h.pull inc).law

theorem identity : Num Γ (fun i => Roster.rank (u i).labels 1) :=
  h.rules.identity

theorem move (x y : ∀ i, (u i).D.position)
    (hx : Num Γ (fun i => Roster.rank (u i).labels (x i)))
    (hy : Num Γ (fun i => Roster.rank (u i).labels (y i))) :
    Num Γ (fun i => Roster.rank (u i).labels (x i * (y i)⁻¹)) :=
  h.rules.translate x y hx hy

end Read
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
