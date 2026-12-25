module

public import Isomorphism.LogSquared.BoardRAM.Grid

@[expose] public section

/-! # From a grid with two computed coordinates to a numbered directory -/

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

namespace Grid
variable (g : Grid)

structure Indexing where
  [dec : DecidableEq (Sigma g.F)]
  nodup : g.all.Nodup
  mem : ∀ x, x ∈ g.all
  row : Sigma g.F → ℕ
  pos : Sigma g.F → ℕ
  unique : ∀ x y, row x = row y → pos x = pos y → x = y

def directory (u : g.Indexing) : Directory :=
  @Directory.mk (Sigma g.F) u.dec g.all u.nodup u.mem u.row u.pos u.unique

theorem Shown.display {r : α → Grid} (showGrid : Shown Γ r) (u : ∀ i, (r i).Indexing)
    (hr : Num ((Γ.bindFin fun i => (r i).size).bindFin fun z => (r z.1).count z.2)
      (fun z => (u z.1.1).row ((r z.1.1).point z.1.2 z.2)))
    (hp : Num ((Γ.bindFin fun i => (r i).size).bindFin fun z => (r z.1).count z.2)
      (fun z => (u z.1.1).pos ((r z.1.1).point z.1.2 z.2))) :
    Directory.Display Γ (fun i => (r i).directory (u i)) := by
  refine ⟨showGrid.length.congr ?_,showGrid.extract (fun i => (u i).row) hr,
    showGrid.extract (fun i => (u i).pos) hp⟩
  intro i
  let _ := (u i).dec
  exact congrArg List.length (List.dedup_eq_self.mpr (u i).nodup).symm

end Grid

end GI.LogSquared.Wide.Wire.ShortBoards
end
