module

public import Isomorphism.LogSquared.CoordinateRAM.PolarMoves

@[expose] public section

/-! # Run the whole test row from the plane, slides and residual vector list -/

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

variable [∀ i, Algebra (ZMod (B i).p) (B i).K] [∀ i, Module (ZMod (B i).p) (W i)]
    [∀ i, IsScalarTower (ZMod (B i).p) (B i).K (W i)]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)

variable {r : ∀ i, (B i).K × (B i).K}
    (d : Slides Γ c b E ρ H) (h : PlaneRows Γ B m E P) (s : Ground Γ B m A Q E)
    (t : ∀ i, CoverTable (W i))
    (ht : Archive.Visible Γ (fun i z => packRow (B i).pack (E i z)) (fun i => (t i).rows))
    (hx : Scalar Γ B (fun i => (r i).1)) (hy : Scalar Γ B (fun i => (r i).2))

variable [∀ i, Fintype (W i)] (hc : Nonunit.Visible Γ c)
include d h s base ht hc

include hx hy in
theorem testOp :
    Operates Γ c b (fun i => Polar.test (ρ i) (H i) (P i) (C i) (l i) (r i)) := by
  intro β Δ e u y hv γ Θ a o k hk
  exact TensorPlay.polarProject (c := c) (b := b)
    (fun i => Polar.operators (ρ i) (H i) (P i) (C i))
    (fun i => Polar.probe (P i) (l i) (r i)) (fun i => Polar.axis (P i) (r i)) t
    hc s.space.field.prime ht.count
    (centerMoves C l base (r := r) d h s t ht hx hy)
    (axisMoves C (r := r) d h s hx hy) e u y (@hv) a o k hk

theorem testRow :
    PolarRow Γ c b (fun i => Polar.tests (ρ i) (H i) (P i) (C i) (l i)
      (parameters (B i))) := by
  refine TensorPlay.parameterRow s.space.field
    (fun i => Polar.test (ρ i) (H i) (P i) (C i) (l i)) ?_
  intro β Δ e u z x y γ Θ f v g hg δ Ξ a o k hk
  exact testOp (fun j => C (e j)) (fun j => l (e j)) (fun j => base (e j)) (r := z)
    (d.pull u) (h.pull u) (s.pull u) (fun j => t (e j)) (ht.pull e u.port u.value)
    x y (hc.weaken u) f v g (@hg) a o k hk

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
