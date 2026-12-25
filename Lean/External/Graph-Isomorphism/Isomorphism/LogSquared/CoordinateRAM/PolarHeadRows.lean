module

public import Isomorphism.LogSquared.CoordinateRAM.PolarAccess

@[expose] public section

/-! # The fixed and moving head operators use just three elementary rows -/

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

variable [∀ i, Finite (W i)] {U : α → Type} [∀ i, AddCommGroup (U i)]
    [∀ i, Module (B i).K (U i)] {R : ∀ i, QuadraticForm (B i).K (U i)}

theorem RowAccess.slides (h : RowAccess Γ c b E Q ρ) (s : Space Γ B m)
    (F : ∀ i, Polar.Frame (Q i) (R i))
    (hq : ∀ i, nonsingular (Q i)) (hd : ∀ i, 7 ≤ finrank (B i).K (W i))
    (hx : PlaneRows Γ B m E (fun i => (F i).x))
    (hy : Line Γ B m (fun i => E i (F i).y.u)) :
    Slides Γ c b (fun i => (E i).comp (F i).i) ρ (fun i => (F i).heads (hq i) (hd i)) := by
  constructor
  · have hn : Line Γ B m (fun i => E i (-(F i).x.v)) := by
      simp only [map_neg]
      simpa only [zero_sub] using subtract s s.zero hx.right
    exact h.read id (Δ := Γ) ⟨id,fun _ _ => rfl⟩ (fun i => (F i).y.u) (fun i => -(F i).x.v)
      (fun i => (F i).g (hq i) (hd i)) (fun i => (F i).rowG (hq i) (hd i)) hy hn
  intro β Δ e u z hz
  exact ⟨h.read e u (fun j => (F (e j)).x.u) (fun j => (F (e j)).i (z j))
      (fun j => (F (e j)).X (hq (e j)) (hd (e j)) (z j))
      (fun j => (F (e j)).rowX (hq (e j)) (hd (e j)) (z j)) (ColumnPlay.linePull hx.left u) hz,
    h.read e u (fun j => (F (e j)).y.u) (fun j => (F (e j)).i (z j))
      (fun j => (F (e j)).Y (hq (e j)) (hd (e j)) (z j))
      (fun j => (F (e j)).rowY (hq (e j)) (hd (e j)) (z j)) (ColumnPlay.linePull hy u) hz⟩

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
