module

public import Isomorphism.LogSquared.FrameRAM.ShelfBook

@[expose] public section

/-! # Table access needs only factor sizes, destinations and equal arrows at a common target -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay
open Blocks
namespace Shelf

variable {c : α → Book}

structure View (Γ : Formula.Context α) (c : α → Book) : Prop where
  count : Num Γ (fun i => (c i).m)
  table : Archive.Visible Γ (fun i => (c i).code) (fun i => (c i).table)
  dims : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ r : ∀ i, Fin (c (e i)).m, Num Δ (fun i => (r i).val) →
    Bands.Sizes Δ (fun i => (c (e i)).P) r
  next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (c (e i)).H) (r : ∀ i, Fin (c (e i)).m),
      Scan.Table Δ (fun i => (c (e i)).perm (g i)) → Num Δ (fun i => (r i).val) →
      Num Δ (fun i => ((c (e i)).destination (g i) (r i)).val)
  same : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g h : ∀ i, (c (e i)).H) (r t : ∀ i, Fin (c (e i)).m),
      Scan.Table Δ (fun i => (c (e i)).perm (g i)) →
      Scan.Table Δ (fun i => (c (e i)).perm (h i)) →
      Num Δ (fun i => (r i).val) →
      (∀ i, (c (e i)).destination (g i) (r i) = t i) →
      (∀ i, (c (e i)).destination (h i) (r i) = t i) →
      Num Δ (fun i => bit (readArrow (c (e i)).D (r i) (t i) (g i) =
        readArrow (c (e i)).D (r i) (t i) (h i)))

theorem View.pull (h : View Γ c) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : View Δ (c ∘ e) := by
  refine ⟨h.count.weaken inc,h.table.pull e inc.port inc.value,?_,?_,?_⟩
  · intro γ Ω f j
    exact h.dims (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
      (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  · intro γ Ω f j
    exact h.next (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
      (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  · intro γ Ω f j
    exact h.same (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
      (j.value (inc.port k) i).trans (inc.value k (f i))⟩

end Shelf

end GI.LogSquared.FrameRAM
end
