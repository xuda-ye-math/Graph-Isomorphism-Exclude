module

public import Isomorphism.LogSquared.CoordinateRAM.PolarSpace

@[expose] public section

/-! # Read every residual row as the same elementary action on ambient vectors -/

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


open GI.Height.OuterBudget.Quad
variable {ρ : ∀ i, ProjectiveRight (K i) (omegaGroup (Q i)) (Dual (K i) (V i))}

structure RowAccess (Γ : Formula.Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)) (Q : ∀ i, QuadraticForm (B i).K (W i))
    (ρ : ∀ i, ProjectiveRight (K i) (omegaGroup (Q i)) (Dual (K i) (V i))) : Prop where
  read : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (x v : ∀ j, W (e j)) (g : ∀ j, omegaGroup (Q (e j))),
      (∀ j, Polar.IsRow (Q (e j)) (x j) (v j) (g j)) →
      Line Δ (fun j => B (e j)) (fun j => m (e j)) (fun j => E (e j) (x j)) →
      Line Δ (fun j => B (e j)) (fun j => m (e j)) (fun j => E (e j) (v j)) →
      Reversible Δ (fun j => c (e j)) (fun j => b (e j)) (fun j => (ρ (e j)).act (g j)⁻¹)

theorem RowAccess.pull (h : RowAccess Γ c b E Q ρ) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (u : Inclusion Γ Δ e) :
    RowAccess Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => E (e z))
      (fun z => Q (e z)) (fun z => ρ (e z)) := by
  constructor
  intro γ Θ f t x v g hg hx hv
  exact h.read _ (chain u t) x v g hg hx hv

theorem RowAccess.tail (h : RowAccess Γ c b E Q ρ) (P : ∀ i, Plane (Q i)) :
    RowAccess Γ c b (fun i => (E i).comp (P i).rest.subtype) (fun i => (P i).tail)
      (fun i => (ρ i).comap (GI.LogSquared.Classical.Polar.extend (P i))) := by
  constructor
  intro β Δ e u x v g hg hx hv
  have hw := h.read e u (fun j => (x j).val) (fun j => (v j).val)
    (fun j => GI.LogSquared.Classical.Polar.extend (P (e j)) (g j)) (fun j => Polar.extend_row _ (hg j)) hx hv
  simp only [← map_inv] at hw
  exact hw

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
