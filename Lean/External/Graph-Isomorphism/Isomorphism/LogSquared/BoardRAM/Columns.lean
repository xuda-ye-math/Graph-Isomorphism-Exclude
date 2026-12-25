module

public import Isomorphism.LogSquared.BoardRAM.Lists
public import Isomorphism.LogSquared.BoardRAM.Grid

@[expose] public section

/-! # Enumerate the slots and the unshortened marks in row order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.Abelian.Preliminary
open GI.LogSquared.Boards
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h


theorem slot_shape : Grid.Shown Γ (fun i => slotGrid (x i)) := by
  let n := fun i => (x i).X.C.rows.length
  let a := fun z : Σ i, Fin (n i) => (x z.1).X.C.rows.get z.2
  have r := (h.liftFin n).ready a h.data.row_index
  refine ⟨h.data.rowCount,r.projections.count.congr ?_⟩
  intro z
  exact List.length_finRange.symm

theorem point_shape : Grid.Shown Γ (fun i => pointGrid (x i)) := by
  let n := fun i => (x i).X.C.rows.length
  let a := fun z : Σ i, Fin (n i) => (x z.1).X.C.rows.get z.2
  have r := (h.liftFin n).ready a h.data.row_index
  exact ⟨h.data.rowCount,r.length⟩

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
