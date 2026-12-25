module

public import Isomorphism.LogSquared.CoordinateRAM.PolarDirections

@[expose] public section

/-! # Compose the four slide actions needed at a given residual vector -/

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

structure Slides (Γ : Formula.Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K))
    (ρ : ∀ i, ProjectiveRight (K i) (G i) (Dual (K i) (V i)))
    (H : ∀ i, Polar.Heads (Q i) (G i)) : Prop where
  fixed : Reversible Γ c b (fun i => (ρ i).act (H i).g⁻¹)
  moving : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ z : ∀ j, W (e j), Line Δ (fun j => B (e j)) (fun j => m (e j)) (fun j => E (e j) (z j)) →
      Reversible Δ (fun j => c (e j)) (fun j => b (e j))
        (fun j => (ρ (e j)).act ((H (e j)).X (z j))⁻¹) ∧
      Reversible Δ (fun j => c (e j)) (fun j => b (e j))
        (fun j => (ρ (e j)).act ((H (e j)).Y (z j))⁻¹)

theorem Slides.motion (d : Slides Γ c b E ρ H)
    (h : PlaneRows Γ B m E P) (s : Ground Γ B m A Q E)
    (hv : Line Γ B m (fun i => E i (v i))) :
    Reversible Γ c b (fun i => Polar.operators (ρ i) (H i) (P i) (C i)
      (Multiplicative.ofAdd (v i))) := by
  have u : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  exact TensorPlay.polarMotion ρ H P C v d.fixed
    (d.moving id u v hv).1 (d.moving id u (fun i => (P i).u) h.left).1
    (d.moving id u (fun i => (-Q i (v i)) • (P i).v) (correction h s hv)).2

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
