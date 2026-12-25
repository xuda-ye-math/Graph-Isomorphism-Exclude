module

public import Isomorphism.LogSquared.CoordinateRAM.Determinant

@[expose] public section

/-! # Compute all minor tests from the entries of the untransported forms -/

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
def Entries (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i)) (f : ∀ i, Dual (K i) (V i)) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ j : ∀ z, Fin (n (e z)), Num Δ (fun z => (j z).val) →
      Scalar Δ (fun z => c (e z)) (fun z => f (e z) (b (e z) (j z)))

variable {f g : ∀ i, Dual (K i) (V i)}

theorem localValue (hf : Entries Γ c b f) (r : ∀ i, Fin (n i)) (hr : Num Γ (fun i => (r i).val)) :
    Scalar Γ c (fun i => f i (b i (r i))) := hf (Δ := Γ) id ⟨id,fun _ _ => rfl⟩ r hr

variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (ha : Read (Γ.bindFin n) (fun z => c z.1) (fun z => b z.1) (fun z => a z.1))

include hc hn ha
theorem movedValue (hg : Entries Γ c b g) (r : ∀ i, Fin (n i)) (hr : Num Γ (fun i => (r i).val)) :
    Scalar Γ c (fun i => g i (a i (b i (r i)))) :=
  applyColumn (b := b) (a := a) hc hn ha g
    (hg Sigma.fst (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n)) r hr

theorem compare (hf : Entries Γ c b f) (hg : Entries Γ c b g)
    (r s : ∀ i, Fin (n i)) (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Num Γ (fun i => First.Image.bit (f i (b i (r i)) * g i (a i (b i (s i))) =
      f i (b i (s i)) * g i (a i (b i (r i))))) :=
  determinant hc (localValue hf r hr) (localValue hf s hs)
    (movedValue (a := a) hc hn ha hg r hr) (movedValue (a := a) hc hn ha hg s hs)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
