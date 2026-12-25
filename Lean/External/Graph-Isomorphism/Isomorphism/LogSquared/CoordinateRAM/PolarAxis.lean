module

public import Isomorphism.LogSquared.CoordinateRAM.PolarGround

@[expose] public section

/-! # Compute the probe axis and its first coordinate over the prime field -/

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

open GI.LogSquared.Classical
variable {r : ∀ i, (B i).K × (B i).K}

theorem PlaneRows.axis (h : PlaneRows Γ B m E P) (s : Space Γ B m)
    (hx : Scalar Γ B (fun i => (r i).1)) (hy : Scalar Γ B (fun i => (r i).2)) :
    Line Γ B m (fun i => E i (Polar.axis (P i) (r i))) := by
  let T := fun i => (r i).1 = 0
  have l := scaled s (hy.inv s.field) h.left
  have d := scaled s (hx.inv s.field) h.right
  apply cases_word (P := T) (hx.eq s.field.null s.field)
  · apply (Word.reindex l (@Subtype.val α T)).congr
    intro z
    dsimp only [Function.comp_apply]
    rw [Polar.axis,ite_eq_left (show (r z.val).1 = 0 from z.property),map_smul]
  · apply (Word.reindex d (@Subtype.val α (fun i => ¬ T i))).congr
    intro z
    dsimp only [Function.comp_apply]
    rw [Polar.axis,ite_eq_right (show ¬(r z.val).1 = 0 from z.property),map_smul]

variable [∀ i, Algebra (ZMod (B i).p) (B i).K] [∀ i, Module (ZMod (B i).p) (W i)]
    [∀ i, IsScalarTower (ZMod (B i).p) (B i).K (W i)]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)

include base in
theorem PlaneRows.probe (h : PlaneRows Γ B m E P) (s : Ground Γ B m A Q E)
    (hx : Scalar Γ B (fun i => (r i).1)) (hy : Scalar Γ B (fun i => (r i).2))
    (hv : Line Γ B m (fun i => E i (v i))) :
    Num Γ (fun i => (Polar.probe (P i) (l i) (r i) (v i)).val) := by
  simp only [Polar.probe_apply]
  have d := s.space.field
  exact readDigit l base ((hx.mul (s.pair h.left hv) d).add (hy.mul (s.pair h.right hv) d) d)

theorem embeddedScale (s : Space Γ B m) (hv : Line Γ B m (fun i => E i (v i)))
    (j : ∀ i, ZMod (B i).p) (hj : Num Γ (fun i => (j i).val)) :
    Line Γ B m (fun i => E i (j i • v i)) := by
  have eq (i) : E i (j i • v i) =
      algebraMap (ZMod (B i).p) (B i).K (j i) • E i (v i) := by
    rw [← map_smul,algebraMap_smul]
  simp only [eq]
  exact primeScaled s j hj hv

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
