module

public import Isomorphism.LogSquared.CoordinateRAM.PolarFirst
public import GIReduce.LogSquared.Coordinates.PlaneStart

@[expose] public section

/-! # A residual table in ambient coordinates, initially and after a plane split -/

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

structure PlaneList (Γ : Formula.Context α) (B : α → Format) (m : α → ℕ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K)
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    (Q : ∀ i, QuadraticForm (B i).K (W i))
    (E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K))
    (t : ∀ i, CoverTable (W i)) : Prop where
  ground : Ground Γ B m A Q E
  rows : Archive.Visible Γ (fun i z => packRow (B i).pack (E i z)) (fun i => (t i).rows)

theorem initial [∀ i, Fintype (B i).K] (s : Space Γ B m) (h : Grid Γ B m A) :
    PlaneList Γ B m A (fun i => quadratic (A i))
      (fun i => LinearMap.id (R := (B i).K)) (fun i => PlaneScan.start (B i).table (m i)) :=
  ⟨⟨s,h,fun _ _ => rfl⟩,MatrixPlay.naturalRows (fun i => Equiv.refl (Fin (m i))) s⟩

variable {t : ∀ i, CoverTable (W i)}

theorem PlaneList.pull (d : PlaneList Γ B m A Q E t) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (u : Inclusion Γ Δ e) :
    PlaneList Δ (fun z => B (e z)) (fun z => m (e z)) (fun z => A (e z))
      (fun z => Q (e z)) (fun z => E (e z)) (fun z => t (e z)) :=
  ⟨d.ground.pull u,d.rows.pull e u.port u.value⟩

theorem PlaneList.pick [∀ i, Finite (W i)] (d : PlaneList Γ B m A Q E t)
    (hq : ∀ i, nonsingular (Q i)) (hd : ∀ i, 3 ≤ finrank (B i).K (W i)) :
    PlaneRows Γ B m E (fun i => PlaneScan.first (Q i) (t i).rows (t i).all (hq i) (hd i)) :=
  firstPlane d.ground t d.rows hq hd

theorem PlaneList.tail (d : PlaneList Γ B m A Q E t) (h : PlaneRows Γ B m E P) :
    PlaneList Γ B m A (fun i => (P i).tail) (fun i => (E i).comp (P i).rest.subtype)
      (fun i => PlaneScan.residual (P i) (t i)) :=
  ⟨tailGround d.ground P,tailTable d.ground t d.rows h⟩

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
