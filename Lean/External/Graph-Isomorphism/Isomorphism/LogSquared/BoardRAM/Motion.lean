module

public import Isomorphism.LogSquared.BoardRAM.Moves

@[expose] public section

/-! # Read the two numbered group actions generating the orbits -/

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

variable (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i)))
include hg

theorem slot_cell (k : ∀ i, Fin (slotsOf (x i)).length) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (numberedSlots (sys (x i)) (g i) (k i)).val) := by
  let p := fun i => (slotNumber (sys (x i))).symm (k i)
  obtain ⟨ha,hb⟩ := (slot_table h).unpack k hk
  apply (move_slot h g hg p ha hb).congr
  intro i
  rw [← numberedSlots_apply]
  unfold p
  erw [Equiv.apply_symm_apply]

theorem point_cell (k : ∀ i, Fin (pointsOf (x i)).length) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (numberedMarks (sys (x i)) (g i) (k i)).val) := by
  let p := fun i => (pointNumber (sys (x i))).symm (k i)
  obtain ⟨ha,hb⟩ := (point_table h).unpack k hk
  apply (move_point h g hg p ha hb).congr
  intro i
  rw [← numberedMarks_apply]
  unfold p
  erw [Equiv.apply_symm_apply]

theorem slot_action : Scan.Table Γ (fun i => numberedSlots (sys (x i)) (g i)) := by
  let n := fun i => (slotsOf (x i)).length
  exact Scan.table (slot_table h).size
    (slot_cell (h.liftFin n) (fun z => g z.1) (hg.liftFin n) Sigma.snd (Num.finIndex Γ n))

theorem point_action : Scan.Table Γ (fun i => numberedMarks (sys (x i)) (g i)) := by
  let n := fun i => (pointsOf (x i)).length
  exact Scan.table (point_table h).size
    (point_cell (h.liftFin n) (fun z => g z.1) (hg.liftFin n) Sigma.snd (Num.finIndex Γ n))

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
