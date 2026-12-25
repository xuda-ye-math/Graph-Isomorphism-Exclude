module

public import Isomorphism.LogSquared.CoordinateRAM.PolarMatrix

@[expose] public section

/-! # Access all coordinate rows using only the displayed omega presentation -/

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
    {x y : ∀ i, Fin (m i) → (B i).K} {u : ∀ i, (B i).K}
variable {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {g : ∀ i, GI.Orthogonal.omegaGroup (quadratic (A i))}

open GI.RAM.First.Affine.Chart

theorem omegaAccess (s : Space Γ B m) (a : Grid Γ B m A) (pos : ∀ i, 0 < m i)
    (ρ : ∀ i, ProjectiveRight (K i) (GI.Orthogonal.omegaGroup (quadratic (A i)))
      (Dual (K i) (V i)))
    (h : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ g : ∀ j, GI.Orthogonal.omegaGroup (quadratic (A (e j))),
        Scan.Table Δ (fun j => (ModelPlay.omegaGroup (B (e j)) (A (e j))).act
          ((omegaCoords (A (e j)) (g j))⁻¹)) →
        Reversible Δ (fun j => c (e j)) (fun j => b (e j)) (fun j => (ρ (e j)).act (g j)⁻¹)) :
    RowAccess Γ c b (fun i => LinearMap.id (R := (B i).K)) (fun i => quadratic (A i)) ρ := by
  constructor
  intro β Δ e u x y g hg hx hy
  have t : Grid Δ (fun j => B (e j)) (fun j => m (e j)) (fun j => A (e j)) :=
    Word.weaken (w := fun i => (B i).matrix (A i)) a u
  exact h e u g (rowPermutation (g := g) (x := x) (y := y) (ColumnPlay.spacePull s u)
    t (fun j => pos (e j)) hx hy hg)

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
