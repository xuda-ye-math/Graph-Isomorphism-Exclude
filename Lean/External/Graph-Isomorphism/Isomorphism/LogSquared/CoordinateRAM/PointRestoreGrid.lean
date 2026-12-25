module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreMasks
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-! # Read the ordered product without guessing a support or a frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

theorem grid {X Y : α → Type} (l : ∀ i, List (X i)) (s : ∀ i, List (Y i))
    (f : ∀ i, X i × Y i → Bits) (c : ∀ i, X i → Bits)
    (hl : Archive.Visible Γ c l) (hs : Num Γ (fun i => (s i).length))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ t : ∀ i, X (e i), (∀ i, t i ∈ l (e i)) → Word Δ (fun i => c (e i) (t i)) →
      ∀ j : ∀ i, Fin (s (e i)).length, Num Δ (fun i => (j i).val) →
        Word Δ (fun i => f (e i) (t i,(s (e i)).get (j i)))) :
    Archive.Visible Γ f (fun i => (l i) ×ˢ (s i)) := by
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => (s z.1).length
  let Δ := (Γ.bindFin n).bindFin m
  have inc : Inclusion Γ Δ (Sigma.fst ∘ Sigma.fst) := ⟨some ∘ some,fun _ _ => rfl⟩
  have w := one _ inc (fun z => (l z.1.1).get z.1.2) (fun z => List.get_mem _ _)
    (hl.entries.liftFin m) Sigma.snd (Num.finIndex _ m)
  exact Archive.Visible.congr (Archive.product (f := f) l s (fun _ => id) hl.count hs w)
    (fun _ => List.map_id _)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
