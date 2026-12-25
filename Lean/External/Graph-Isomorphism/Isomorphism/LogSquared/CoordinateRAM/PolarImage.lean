module

public import Isomorphism.LogSquared.CoordinateRAM.PolarHeadRows

@[expose] public section

/-! # Evaluate an elementary orthogonal row on a given ambient vector -/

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
    {x y : ∀ i, Fin (m i) → (B i).K} {u : ∀ i, (B i).K}
variable {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {g : ∀ i, GI.Orthogonal.omegaGroup (quadratic (A i))}

open GI.LogSquared.Classical

theorem rowImage (s : Space Γ B m) (a : Grid Γ B m A) (hx : Line Γ B m x)
    (hy : Line Γ B m y) (hg : ∀ i, Polar.IsRow (quadratic (A i)) (x i) (y i) (g i))
    {z : ∀ i, Fin (m i) → (B i).K} (hz : Line Γ B m z) :
    Line Γ B m (fun i => (g i).val (z i)) := by
  have d : Ground Γ B m A (fun i => quadratic (A i)) (fun i => LinearMap.id (R := (B i).K)) :=
    ⟨s,a,fun _ _ => rfl⟩
  have h := d.pair (v := x) (w := z) hx hz
  have k := d.pair (v := y) (w := z) hy hz
  have f := s.field
  have t := (k.add (h.mul (a.quadratic hy s) f) f).neg f
  have e : (fun i => (g i).val (z i)) =
      (fun i => z i + polar (quadratic (A i)) (x i) (z i) • y i +
        (-(polar (quadratic (A i)) (y i) (z i) +
          polar (quadratic (A i)) (x i) (z i) * quadratic (A i) (y i))) • x i) :=
    funext fun i => hg i (z i)
  rw [e]
  exact (hz.add (scaled s h hy) s).add (scaled s t hx) s

open GI.Simple.ClassicalBridge
theorem coordinateColumn {F : Type} [Field F] {d : ℕ} (M : Matrix (Fin d) (Fin d) F)
    (a : GI.Orthogonal.omegaGroup (quadratic M)) (j : Fin d) :
    a.val ((1 : Matrix (Fin d) (Fin d) F) j) = (omegaCoords M a).val.val.transpose j := by
  have one : (1 : Matrix (Fin d) (Fin d) F) j = Pi.single j 1 :=
    funext fun _ => Matrix.one_eq_pi_single
  rw [one,← omegaCoords_apply M a,columns_apply,Matrix.mulVec_single_one]
  rfl

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
