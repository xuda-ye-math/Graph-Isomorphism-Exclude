module

public import Isomorphism.LogSquared.CoordinateRAM.PolarSlides

@[expose] public section

/-! # Keep the slide computations available at arbitrary indices of the sums -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

open GI.FiniteAlgebra GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open TensorPlay (Reversible Operates IndexedOps Entries PolarRow)
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    {Q : ∀ i, QuadraticForm (B i).K (W i)}
    {E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)}
    {v w : ∀ i, W i} {P : ∀ i, Plane (Q i)}

variable {G : α → Type} [∀ i, Group (G i)]
    {ρ : ∀ i, ProjectiveRight (K i) (G i) (Dual (K i) (V i))}
    {H : ∀ i, Polar.Heads (Q i) (G i)}
    (C : ∀ i, GI.LogSquared.Classical.Polar.Chart (P i))

variable {β : Type} {Δ : Formula.Context β} {e : β → α}

theorem restrictMotion {L : ∀ i, Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i)}
    (h : Reversible Γ c b L) (u : Inclusion Γ Δ e) :
    Reversible Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => L (e z)) := by
  constructor
  · intro γ Θ f t y hy δ Ξ l o j hj
    exact h.forward _ (chain u t) y (@hy) l o j hj
  · intro γ Θ f t y hy δ Ξ l o j hj
    exact h.backward _ (chain u t) y (@hy) l o j hj

theorem Slides.pull (d : Slides Γ c b E ρ H) (u : Inclusion Γ Δ e) :
    Slides Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => E (e z))
      (fun z => ρ (e z)) (fun z => H (e z)) := by
  refine ⟨restrictMotion d.fixed u,?_⟩
  intro γ Θ f t z hz
  exact d.moving _ (chain u t) z hz

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
