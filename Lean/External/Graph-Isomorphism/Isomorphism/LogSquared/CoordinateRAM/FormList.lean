module

public import Isomorphism.LogSquared.CoordinateRAM.LocalForm
public import GIReduce.LogSquared.Coordinates.PairedRows

@[expose] public section

/-! # Visible rectangular arrays of covector values -/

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

variable {m : α → ℕ}

def Grid (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (t : ∀ i, Fin (m i) → Fin (n i) → K i) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (r : ∀ z, Fin (m (e z))) (s : ∀ z, Fin (n (e z))),
      Num Δ (fun z => (r z).val) → Num Δ (fun z => (s z).val) →
        Scalar Δ (fun z => c (e z)) (fun z => t (e z) (r z) (s z))

theorem doubleGrid {t : ∀ i, Fin (m i) → Fin (n i) → K i} (hc : Nonunit.Visible Γ c)
    (hm : Num Γ m) (hn : Num Γ n) (ht : Grid Γ c t) :
    Grid Γ c (fun i => doubled (t i)) := by
  intro β Δ e u r s hr hs
  obtain ⟨r₁,r₂⟩ := halves (hm.weaken u) r hr
  obtain ⟨s₁,s₂⟩ := halves (hn.weaken u) s hs
  exact (hc.weaken u).mul _ _ (ht e u _ _ r₁ s₁) (ht e u _ _ r₂ s₂)

structure FormList (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i)) (s : ∀ i, List (Dual (K i) (V i))) : Prop where
  count : Num Γ (fun i => (s i).length)
  grid : Grid Γ c (fun i r j => (s i).get r (b i j))

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
