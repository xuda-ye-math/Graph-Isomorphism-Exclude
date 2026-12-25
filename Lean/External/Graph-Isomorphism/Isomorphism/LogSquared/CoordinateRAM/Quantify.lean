module

public import Isomorphism.LogSquared.CoordinateRAM.Stationary

@[expose] public section

/-! # Finite quantifiers with the selected digit exposed to the inner procedure -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.LabelScheme

variable {k : α → ℕ} (hk : Num Γ k) {q : ∀ i, Fin (k i) → Prop}

def DigitTest (Γ : Formula.Context α) (q : ∀ i, Fin (k i) → Prop) :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ x : ∀ z, Fin (k (e z)), Num Δ (fun z => (x z).val) →
      Num Δ (fun z => bit (q (e z) (x z)))

include hk

theorem everyDigit (h : DigitTest Γ q) : Num Γ (fun i => bit (∀ j, q i j)) :=
  bit_forall (q := q) hk
    (h Sigma.fst (Δ := Γ.bindFin k) ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ k))

theorem someDigit (h : DigitTest Γ q) : Num Γ (fun i => bit (∃ j, q i j)) :=
  bit_exists (q := q) hk
    (h Sigma.fst (Δ := Γ.bindFin k) ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ k))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
