module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRun

@[expose] public section

/-! # Discharge the reached-prefix interface using static and single-cell reads -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    (u : ∀ i, Stored (d i)) (l : ∀ i, Reached (d i))

def CellInputs (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ p : ∀ i, Reached (d (e i)), Visible p Δ →
    ∀ b : ∀ i, (p i).Hit (u (e i)), Aligned b Δ → PrefixInputs b Δ

theorem readPrefixes (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x)
    (v : CellInputs u Γ) : ReadPrefixes u Γ := by
  intro β Δ e inc p hp b hb
  obtain ⟨m,hm,mb⟩ := cap
  exact runPrefix b (h.pull inc) ⟨_,hm.weaken inc,fun i => mb (e i)⟩ (v inc p hp b hb)

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
