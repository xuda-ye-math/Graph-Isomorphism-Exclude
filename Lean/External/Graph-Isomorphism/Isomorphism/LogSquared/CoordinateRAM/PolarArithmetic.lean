module

public import Isomorphism.LogSquared.CoordinateRAM.PolarParameterRow
public import Isomorphism.LogSquared.CoordinateRAM.CenterLine

@[expose] public section

/-! # Scale ambient vectors by extension and prime field values -/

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

theorem scaled (s : Space Γ B m) (h : Scalar Γ B u) (v : Line Γ B m x) :
    Line Γ B m (fun i => u i • x i) :=
  line s.dim ((h.lift m).mul v.entries (s.field.lift m))

theorem subtract (s : Space Γ B m) (v : Line Γ B m x) (w : Line Γ B m y) :
    Line Γ B m (fun i => x i - y i) :=
  line s.dim (v.entries.sub w.entries (s.field.lift m))

theorem primeScaled [∀ i, Algebra (ZMod (B i).p) (B i).K] (s : Space Γ B m)
    (j : ∀ i, ZMod (B i).p) (hj : Num Γ (fun i => (j i).val)) (v : Line Γ B m x) :
    Line Γ B m (fun i => (algebraMap (ZMod (B i).p) (B i).K (j i)) • x i) := by
  apply scaled s _ v
  apply (ColumnPlay.natUnit s.field hj).congr
  intro i
  rw [nsmul_eq_mul,mul_one]
  exact (map_natCast (algebraMap (ZMod (B i).p) (B i).K) (j i).val).symm.trans
    (congrArg _ (ZMod.natCast_zmod_val (j i)))

theorem readDigit [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (z : (B i).K), l i z = (show (B i).V from z) 0) (h : Scalar Γ B u) :
    Num Γ (fun i => (l i (u i)).val) := by
  have v := GI.RAM.Quartic.Affine.Radical.vector_at
    (v := fun i => (show (B i).V from u i)) h.value (fun _ => 0) (Num.const Γ 0)
  exact v.num.congr fun i => congrArg ZMod.val (base i (u i)).symm

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
