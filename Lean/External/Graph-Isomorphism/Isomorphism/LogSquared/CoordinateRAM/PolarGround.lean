module

public import Isomorphism.LogSquared.CoordinateRAM.PolarArithmetic

@[expose] public section

/-! # Read residual quadratic and polar values in the original coordinates -/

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

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    {Q : ∀ i, QuadraticForm (B i).K (W i)}
    {E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)}
    {v w : ∀ i, W i} {P : ∀ i, Plane (Q i)}

structure Ground (Γ : Formula.Context α) (B : α → Format) (m : α → ℕ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K)
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    (Q : ∀ i, QuadraticForm (B i).K (W i))
    (E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)) : Prop where
  space : Space Γ B m
  grid : Grid Γ B m A
  value : ∀ i v, quadratic (A i) (E i v) = Q i v

theorem Ground.pull (s : Ground Γ B m A Q E) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (u : Inclusion Γ Δ e) :
    Ground Δ (fun z => B (e z)) (fun z => m (e z)) (fun z => A (e z))
      (fun z => Q (e z)) (fun z => E (e z)) :=
  ⟨ColumnPlay.spacePull s.space u,
   Word.weaken (w := fun i => (B i).matrix (A i)) s.grid u, fun z => s.value (e z)⟩

theorem Ground.form (s : Ground Γ B m A Q E) (h : Line Γ B m (fun i => E i (v i))) :
    Scalar Γ B (fun i => Q i (v i)) :=
  (s.grid.quadratic h s.space).congr fun i => s.value i _

theorem Ground.pair (s : Ground Γ B m A Q E) (h : Line Γ B m (fun i => E i (v i)))
    (t : Line Γ B m (fun i => E i (w i))) :
    Scalar Γ B (fun i => polar (Q i) (v i) (w i)) := by
  have ha : Line Γ B m (fun i => E i (v i + w i)) := by
    simp only [map_add]
    exact h.add t s.space
  exact ((s.form ha).sub (s.form h) s.space.field).sub (s.form t) s.space.field

structure PlaneRows (Γ : Formula.Context α) (B : α → Format) (m : α → ℕ)
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    {Q : ∀ i, QuadraticForm (B i).K (W i)}
    (E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)) (P : ∀ i, Plane (Q i)) : Prop where
  left : Line Γ B m (fun i => E i (P i).u)
  right : Line Γ B m (fun i => E i (P i).v)

theorem PlaneRows.pull (h : PlaneRows Γ B m E P) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (u : Inclusion Γ Δ e) :
    PlaneRows Δ (fun z => B (e z)) (fun z => m (e z)) (fun z => E (e z)) (fun z => P (e z)) :=
  ⟨ColumnPlay.linePull h.left u,ColumnPlay.linePull h.right u⟩

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
