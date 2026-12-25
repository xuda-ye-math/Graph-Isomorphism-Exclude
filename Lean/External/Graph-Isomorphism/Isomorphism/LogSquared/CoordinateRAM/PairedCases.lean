module

public import Isomorphism.LogSquared.CoordinateRAM.FormCases

@[expose] public section

/-! # Dispatch on the original list before pairing -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.LogSquared.Classical.Twist.Data
variable [∀ i, FiniteDimensional (K i) (V i)]
variable {t : ∀ i, List (Fourth (K i) (Dual (K i) (V i)))}

theorem pairedCases {w : α → Bits} (hw : Word Γ w)
    (h : ∀ (d l : Bool) {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      (∀ i, firstBit (w (e i)) = d) → (∀ i, nextBit (w (e i)) = l) →
      PairedList Δ (fun i => c (e i)) (fun i => b (e i)) (fun i => t (e i))) :
    PairedList Γ c b t := by
  unfold PairedList at *
  exact formCases hw h

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
