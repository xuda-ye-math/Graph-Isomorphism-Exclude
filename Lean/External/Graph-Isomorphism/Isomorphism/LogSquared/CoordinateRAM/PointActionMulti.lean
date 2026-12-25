module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionAssembled

@[expose] public section

/-! # Give local lifts only the two readable digits at the requested slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

def Digits (hl : ∀ i, Listing (l i)) (Γ : Formula.Context α)
    (v : ∀ i x, Fin (w i x)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ x : ∀ i, X (u i), Address (fun i => hl (u i)) Δ x →
      Num Δ (fun i => (v (u i) (x i)).val)

variable [∀ i x, NeZero (w i x)]

include B d in
theorem columnDigits (hm : Num Γ m) (hs : Num Γ (fun i => (l i).length))
    (hw : Radix.Entries (Γ := Γ) w l)
    (r : ∀ i, Fin (indices (w i) (l i)).length) (hr : Num Γ (fun i => (r i).val)) :
    Digits hl Γ (fun i => (columnIndex (w := w) hl i).symm (r i)) := by
  intro β Δ u inc x hx
  apply namedDigit (fun i => B (u i)) (fun i => d (u i)) (fun i => hl (u i))
    (hm.weaken inc) (hs.weaken inc) _ _ (hr.weaken inc) x hx
  intro γ Θ f j
  exact hw (u ∘ f) ⟨j.port ∘ inc.port,fun i z =>
    (j.value (inc.port i) z).trans (inc.value i (f z))⟩

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
