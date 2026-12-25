module

public import Isomorphism.LogSquared.CoordinateRAM.PolarAxis
public import GIReduce.LogSquared.Coordinates.PolarCount
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-! # Read the two sorts of direction used by a polar projector -/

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

theorem correction (h : PlaneRows Γ B m E P) (s : Ground Γ B m A Q E)
    (hv : Line Γ B m (fun i => E i (v i))) :
    Line Γ B m (fun i => E i ((-Q i (v i)) • (P i).v)) := by
  simp only [map_smul]
  exact scaled s.space ((s.form hv).neg s.space.field) h.right


variable [∀ i, Algebra (ZMod (B i).p) (B i).K] [∀ i, Module (ZMod (B i).p) (W i)]
    [∀ i, IsScalarTower (ZMod (B i).p) (B i).K (W i)]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0)

include base in
theorem centered (h : PlaneRows Γ B m E P) (s : Ground Γ B m A Q E)
    (hx : Scalar Γ B (fun i => (r i).1)) (hy : Scalar Γ B (fun i => (r i).2))
    (hv : Line Γ B m (fun i => E i (v i))) :
    Line Γ B m (fun i =>
      E i (v i - Polar.probe (P i) (l i) (r i) (v i) • Polar.axis (P i) (r i))) := by
  have ha := h.axis (r := r) s.space hx hy
  have hp := h.probe (r := r) l base s hx hy hv
  simp only [map_sub]
  exact subtract s.space hv (embeddedScale s.space ha _ hp)

open GI.LogSquared.Coordinates.Native.Descent

theorem parallel (h : PlaneRows Γ B m E P) (s : Space Γ B m)
    (hx : Scalar Γ B (fun i => (r i).1)) (hy : Scalar Γ B (fun i => (r i).2))
    (j : ∀ i, Fin (B i).p) (hj : Num Γ (fun i => (j i).val)) :
    Line Γ B m (fun i => E i (primeIndex (B i).p (j i) • Polar.axis (P i) (r i))) := by
  exact embeddedScale s (h.axis (r := r) s hx hy) _ (hj.congr fun i =>
    (ZMod.val_natCast_of_lt (j i).isLt).symm)

theorem depth {k : α → ℕ} (hk : Num Γ k) : Num Γ (fun i => (k i - 12) / 8) :=
  Atom.Prime.divide (hk.sub (Num.const Γ 12)) (Num.const Γ 8)

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
