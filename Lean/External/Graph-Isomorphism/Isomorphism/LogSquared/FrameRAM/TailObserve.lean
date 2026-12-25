module

public import Isomorphism.LogSquared.FrameRAM.TailRows

@[expose] public section

/-! # Extract the passive action from either component of a paired generator -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding
open GI.RAM.Quartic.Elimination GI.RAM.QuarticProjection
namespace Tail
variable {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    {S : α → Type} [∀ i, Group (S i)] {u : ∀ i, S i →* Perm (n i)}
    {ψ : ∀ i, S i →* Perm (m i)}

structure Observe (Γ : Formula.Context α) (u : ∀ i, S i →* Perm (n i))
    (ψ : ∀ i, S i →* Perm (m i)) : Prop where
  degree : Num Γ n
  width : Num Γ m
  image : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, S (e i), Scan.Table Δ (fun i => u (e i) (x i)) →
      Scan.Table Δ (fun i => ψ (e i) (x i))

variable (h : Observe Γ u ψ)
include h

theorem Observe.pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Observe Δ (fun i => u (e i)) (fun i => ψ (e i)) := by
  refine ⟨h.degree.weaken inc,h.width.weaken inc,?_⟩
  intro γ Ω f j
  exact h.image (e := e ∘ f) ⟨j.port ∘ inc.port,fun x i =>
    (j.value (inc.port x) i).trans (inc.value x (f i))⟩

theorem Observe.table (x : ∀ i, S i × S i)
    (hx : Scan.Table Γ (fun i => Wreath.square (u i) (x i))) :
    Scan.Table Γ (fun i => (grid (ψ i)).toPerm (x i)) := by
  obtain ⟨hl,hr⟩ := Cyclic.blocks (u := u) x h.degree hx
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  exact Focus.productTable _ _ h.width h.width
    (h.image inc (fun i => (x i).1) hl) (h.image inc (fun i => (x i).2) hr)
    (fun i => forward (ψ i) (x i))

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
