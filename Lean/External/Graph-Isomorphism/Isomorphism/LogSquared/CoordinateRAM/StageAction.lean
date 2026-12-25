module

public import Isomorphism.LogSquared.CoordinateRAM.PlaneIteration

@[expose] public section

/-! # Lift any residual row to the displayed action without reconstructing its history -/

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

open GI.LogSquared.Coordinates.Native.PlaneScan
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {S : ∀ i, Stage (A i)}

variable {ρ : ∀ i, ProjectiveRight (K i) (GI.Orthogonal.omegaGroup (quadratic (A i)))
      (Dual (K i) (V i))}
    (h : RowAccess Γ c b (fun i => LinearMap.id (R := (B i).K)) (fun i => quadratic (A i)) ρ)

include h in
theorem stageAction (S : ∀ i, Stage (A i)) :
    RowAccess Γ c b (fun i => (S i).embed) (fun i => (S i).Q)
      (fun i => (ρ i).comap (S i).back) := by
  constructor
  intro β Δ e u x v g hg hx hv
  have w := h.read e u (fun j => (S (e j)).embed (x j)) (fun j => (S (e j)).embed (v j))
    (fun j => (S (e j)).back (g j)) (fun j => (S (e j)).row _ _ _ (hg j)) hx hv
  simp only [← map_inv] at w
  exact w

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
