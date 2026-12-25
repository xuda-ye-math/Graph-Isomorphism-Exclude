module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreEach
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreVisible

@[expose] public section

/-! # Collect linear replies without changing transversal order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.RAM.ShortRead

theorem onList {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}
    (u : ∀ i, G i →* Perm (m i)) (K : ∀ i, Subgroup (G i))
    (l : ∀ i, List (G i)) (s : ∀ i, G i → Option (GeneratorCoset (K i)))
    (hm : Num Γ m) (hl : PermList Γ (fun i => (l i).map (u i)))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (a : β → α), Inclusion Γ Δ a →
      ∀ g : ∀ i, G (a i), Scan.Table Δ (fun i => u (a i) (g i)) →
        Word Δ (fun i => Solvable.reply ((u (a i)).comp (K (a i)).subtype) (s (a i) (g i)))) :
    Word (Γ.bindFin fun i => (l i).length) (fun w =>
      Solvable.reply ((u w.1).comp (K w.1).subtype) (s w.1 ((l w.1).get w.2))) :=
  feed (fun i => ⇑(u i)) l (fun i g => Solvable.reply ((u i).comp (K i).subtype) (s i g))
    hm hl (fun a inc g _ => one a inc g)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
