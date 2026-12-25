module

public import Isomorphism.LogSquared.CoordinateRAM.PointStoredReader
public import Isomorphism.LogSquared.CoordinateRAM.PointPlannedRow

@[expose] public section

/-! # Reduce the two planned inputs to reached sections and successful corrections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


namespace DispatchRow.Plan
open PointBoard PointBoard.BranchPlan

abbrev Store {d : DispatchRow} {w : ℕ} (p : d.Plan w) :=
  let _ := p.types
  Stored p.program

variable {d : α → DispatchRow} {w : α → ℕ} (p : ∀ i, (d i).Plan (w i))
    (u : ∀ i, (p i).Store)

def Required (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  ReadsSections (d := fun i => (p i).program) u Γ ∧
    ReadsCorrection (fun i => (p i).program) Γ

theorem inputsOfSections (h : JobTape.PreparedRow Γ (fun i => (d i).board) w)
    (c : CutRow.Colors Γ (fun i => (d i).board)) (r : Required p u Γ) : Inputs p Γ := by
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  exact ⟨cells (d := fun i => (p i).program) u h.tests c h.room r.1,r.2⟩

end DispatchRow.Plan

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
