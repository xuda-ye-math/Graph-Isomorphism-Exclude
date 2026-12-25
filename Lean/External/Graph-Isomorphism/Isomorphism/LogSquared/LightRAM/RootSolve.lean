module

public import Isomorphism.LogSquared.LightRAM.RootInitial
public import Isomorphism.LogSquared.LightRAM.RowCells
public import Isomorphism.LogSquared.LightRAM.RepairInput
public import Isomorphism.SingleExponential.Projection.Installed

@[expose] public section

/-! # Run the actual extension-field recursion with the installed pure solver -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module GI.Position.BudgetTest

namespace Root
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {t : α → ℕ} {x : ∀ i, Root (t i)} {aux : Solver}

theorem solve (hc : Choices) (h : Data Γ x)
    (room : ∀ i, height (x i).N.degree < t i) :
    Word Γ (fun i => (x i).output GI.SingleExponential.installedSolver) :=
  h.compute _ (cells_of_physical GI.SingleExponential.installedSolver_physical hc)
    Repair.installed room

end Root

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
