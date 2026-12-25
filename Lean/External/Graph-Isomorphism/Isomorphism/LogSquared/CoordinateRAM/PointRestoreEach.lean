module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameMerge

@[expose] public section

/-! # Only reached representatives need an encoded linear answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

theorem feed {G : α → Type} {m : α → ℕ} (u : ∀ i, G i → Perm (m i))
    (l : ∀ i, List (G i)) (q : ∀ i, G i → Bits)
    (hm : Num Γ m) (hl : PermList Γ (fun i => (l i).map (u i)))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), (∀ i, g i ∈ l (e i)) →
        Scan.Table Δ (fun i => u (e i) (g i)) → Word Δ (fun i => q (e i) (g i))) :
    Word (Γ.bindFin fun i => (l i).length) (fun w => q w.1 ((l w.1).get w.2)) := by
  let n := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hg := Atom.Probe.entries (l := l) (f := u) hl hm
  exact one (Δ := Γ.bindFin n) Sigma.fst inc (fun w => (l w.1).get w.2)
    (fun w => List.get_mem (l w.1) w.2) hg

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
