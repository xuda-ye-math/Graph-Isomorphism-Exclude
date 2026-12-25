module

public import Isomorphism.LogSquared.BoardRAM.Columns

@[expose] public section

/-! # Locate either a slot or a complete mark by two coordinates -/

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

theorem slot_pos (v : Layer) (j : Fin (slotGrid v).size) (k : Fin ((slotGrid v).count j)) :
    k.val = (slotInfo v).pos ((slotGrid v).point j k) := by
  dsimp only [slotInfo,Grid.point,slotGrid,List.get_eq_getElem]
  rw [List.getElem_finRange]
  rfl

theorem point_pos (v : Layer) (j : Fin (pointGrid v).size) (k : Fin ((pointGrid v).count j)) :
    k.val = (pointInfo v).pos ((pointGrid v).point j k) := by
  let i := v.X.C.rows.get j
  exact (congrArg Fin.val ((v.board i).rank.apply_symm_apply k)).symm

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

theorem slot_table : Directory.Display Γ (fun i => slotsOf (x i)) := by
  let g := fun i => slotGrid (x i)
  let n := fun i => (g i).size
  let m := fun z : Σ i, Fin (n i) => (g z.1).count z.2
  exact (slot_shape h).display (fun i => slotInfo (x i)) (h.data.row_index.liftFin m)
    ((Num.finIndex (Γ.bindFin n) m).congr (fun z => slot_pos _ _ _))

theorem point_table : Directory.Display Γ (fun i => pointsOf (x i)) := by
  let g := fun i => pointGrid (x i)
  let n := fun i => (g i).size
  let m := fun z : Σ i, Fin (n i) => (g z.1).count z.2
  exact (point_shape h).display (fun i => pointInfo (x i)) (h.data.row_index.liftFin m)
    ((Num.finIndex (Γ.bindFin n) m).congr (fun z => point_pos _ _ _))

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
