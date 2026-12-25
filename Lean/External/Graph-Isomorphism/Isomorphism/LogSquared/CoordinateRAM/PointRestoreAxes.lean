module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreServe

@[expose] public section

/-! # Read both coordinates of an ordered product even for empty axes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.ShortRead GI.RAM.Quartic

abbrev axes (m n : ℕ) := (List.finRange m) ×ˢ (List.finRange n)

variable {m n : α → ℕ}

theorem numberedAxis (hm : Num Γ m) :
    Archive.Visible Γ (fun _ j => ones j.val) (fun i => List.finRange (m i)) := by
  refine Archive.visible (hm.congr fun _ => List.length_finRange.symm) ?_
  exact Num.congr (Num.finIndex Γ _) fun z => by
    simp only [List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]

theorem axesRead (hm : Num Γ m) (hn : Num Γ n) :
    Archive.Visible Γ (fun _ j => ones j.1.val) (fun i => axes (m i) (n i)) ∧
    Archive.Visible Γ (fun _ j => ones j.2.val) (fun i => axes (m i) (n i)) := by
  have first := numberedAxis hm
  have last := numberedAxis hn
  constructor
  · exact grid (fun i => List.finRange (m i)) (fun i => List.finRange (n i))
      (fun _ j => ones j.1.val) (fun _ j => ones j.val) first last.count
      (fun _ _ _ _ t _ _ => t)
  apply grid (fun i => List.finRange (m i)) (fun i => List.finRange (n i))
      (fun _ j => ones j.2.val) (fun _ j => ones j.val) first last.count
  intro β Δ e inc t _ _ j hj
  exact (last.pull e inc.port inc.value).get j hj

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
