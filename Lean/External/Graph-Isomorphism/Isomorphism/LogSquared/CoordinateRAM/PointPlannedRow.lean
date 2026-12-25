module

public import Isomorphism.LogSquared.CoordinateRAM.PointJobPlan
public import Isomorphism.LogSquared.CoordinateRAM.PointDispatchRow

@[expose] public section

/-! # Attach one plan to a dispatch row and check its two remaining inputs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


open PointBoard.BranchPlan

namespace DispatchRow

structure Plan (d : DispatchRow) (w : ℕ) where
  [types : Fintype d.board.I]
  program : d.board.BranchPlan w
  same : d.answer = program.result

namespace Plan
variable {d : α → DispatchRow} {w : α → ℕ} (p : ∀ i, (d i).Plan (w i))

def Inputs (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  ReadsCells (fun i => (p i).program) Γ ∧ ReadsCorrection (fun i => (p i).program) Γ

theorem read (h : JobTape.PreparedRow Γ (fun i => (d i).board) w)
    (z : PermList Γ (fun i => ((d i).board.D.raised (d i).board.s).map (d i).board.fullAction))
    (t : Inputs p Γ) :
    Word Γ (fun i => Solvable.reply (d i).board.faithfulAction (d i).answer) := by
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  apply (h.render (fun i => (p i).program) z t.1 t.2).congr
  exact fun i => congrArg (Solvable.reply (d i).board.faithfulAction) (p i).same.symm

end Plan
end DispatchRow

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
