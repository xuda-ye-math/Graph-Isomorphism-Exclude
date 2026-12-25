module

public import Isomorphism.LogSquared.CoordinateRAM.PointStoredInputs
public import Isomorphism.LogSquared.CoordinateRAM.PointReachedInputs

@[expose] public section

/-! # Isolate the span, prefix and correction computations of one planned row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace DispatchRow.Plan
open PointBoard PointBoard.BranchPlan

variable {d : α → DispatchRow} {w : α → ℕ} (p : ∀ i, (d i).Plan (w i))
    (u : ∀ i, (p i).Store)

def Components (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  ReadsParts (d := fun i => (p i).program) u Γ ∧
    ReadsCorrection (fun i => (p i).program) Γ

theorem requiredOfComponents (h : JobTape.PreparedRow Γ (fun i => (d i).board) w)
    (r : Components p u Γ) : Required p u Γ := by
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  exact ⟨sections (d := fun i => (p i).program) u h.tests.toLengths h.room r.1,r.2⟩

end DispatchRow.Plan

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
