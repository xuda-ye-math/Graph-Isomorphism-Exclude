module

public import Isomorphism.LogSquared.CoordinateRAM.PolarTests

@[expose] public section

/-! # Execute the exact batch of the orthogonal schedule -/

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

def nonsingular {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    (q : QuadraticForm F W) := q.polarBilin.Nondegenerate

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    {Q : ∀ i, QuadraticForm (B i).K (W i)}
    {E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)}
    {v w : ∀ i, W i} {P : ∀ i, Plane (Q i)}


variable [∀ i, Algebra (ZMod (B i).p) (B i).K] [∀ i, Finite (W i)]
    {U : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (B i).K (U i)]
    [∀ i, Finite (U i)] {R : ∀ i, QuadraticForm (B i).K (U i)}
    (F : ∀ i, Polar.Frame (R i) (Q i)) (cnt : ∀ i, Polar.Counted (F i))
    (hr : ∀ i, nonsingular (R i)) (hq : ∀ i, nonsingular (Q i))
    (hm : ∀ i, 20 ≤ finrank (B i).K (U i))
    (ρ : ∀ i, ProjectiveRight (K i) (omegaGroup (R i)) (Dual (K i) (V i)))
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)

include base in
theorem batchRow (d : Slides Γ c b E ρ
      (fun i => (F i).heads (hr i) (le_trans (by decide : 7 ≤ 20) (hm i))))
    (h : PlaneRows Γ B m E P) (s : Ground Γ B m A Q E)
    (t : ∀ i, CoverTable (W i))
    (ht : Archive.Visible Γ (fun i z => packRow (B i).pack (E i z)) (fun i => (t i).rows))
    (hc : Nonunit.Visible Γ c) :
    PolarRow Γ c b (fun i => Polar.batch (l i) (parameters (B i)) (F i) (cnt i)
      (hr i) (hq i) (hm i) (P i) (ρ i)) := by
  let _ : ∀ i, Fintype (W i) := fun i => Fintype.ofFinite _
  let _ : ∀ i, Module (ZMod (B i).p) (W i) :=
    fun i => Module.compHom _ (algebraMap (ZMod (B i).p) (B i).K)
  let _ : ∀ i, IsScalarTower (ZMod (B i).p) (B i).K (W i) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact testRow (fun i => Polar.chart (P i) (hq i) (by
    have := (cnt i).dim
    have := hm i
    omega)) l base d h s t ht hc

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
