module

public import Isomorphism.LogSquared.ModelRAM.Fits
public import GIMachine.First.Restrict.Suffix
public import GIMachine.First.Least.Pairs

@[expose] public section

/-! # Ordered finite ranges with variable payloads -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {n : α → ℕ} {X : α → Type} {f : ∀ i, X i → Bits}

theorem collect (hn : Num Γ n) (l : ∀ i, ℕ → List (X i))
    (h : Archive.Visible (Γ.bindFin n) (fun i => f i.1) (fun i => l i.1 i.2.val)) :
    Archive.Visible Γ f (fun i => (List.range (n i)).flatMap (l i)) := by
  apply Archive.Records.congr (Archive.combine (f := id)
    (n := n) (fun i j => (l i j.val).map (f i)) h hn)
  intro i
  dsimp only
  rw [Archive.full,← Least.points,List.flatMap_map,List.map_flatMap]

theorem produce (hn : Num Γ n) (a : ∀ i, ℕ → X i)
    (w : Word (Γ.bindFin n) (fun i => f i.1 (a i.1 i.2.val))) :
    Archive.Visible Γ f (fun i => (List.range (n i)).map (a i)) := by
  apply Archive.visible (hn.congr fun _ => by rw [List.length_map,List.length_range])
  let l := fun i => (List.range (n i)).map (a i)
  let e := fun z : Σ i, Fin (l i).length =>
    (⟨z.1,⟨z.2.val,by simpa only [l,List.length_map,List.length_range] using z.2.isLt⟩⟩ :
      Σ i, Fin (n i))
  apply (w.pull (Δ := Γ.bindFin fun i => (l i).length) e id (by rintro (_|_) _ <;> rfl)).congr
  intro i
  simp only [e,List.get_eq_getElem,List.getElem_map,List.getElem_range]

end GI.LogSquared.Wide.Wire.ModelPlay
end
