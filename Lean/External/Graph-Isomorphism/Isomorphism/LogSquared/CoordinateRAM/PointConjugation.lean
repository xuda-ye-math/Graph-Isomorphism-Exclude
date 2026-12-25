module

public import Isomorphism.LogSquared.CoordinateRAM.PointRatio

@[expose] public section

/-! # Test multiplication inside an iterated subgroup of automorphisms -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical


theorem innerEquation {T : Type} [Group T] {J : Subgroup (MulAut T)}
    (hj : GI.Simple.inner T ≤ J) {U : Subgroup J} (x y z : U) (a b : T)
    (ha : (J.subtype.comp U.subtype) x = MulAut.conj a)
    (hb : (J.subtype.comp U.subtype) z = MulAut.conj b) :
    x * y = z ↔ innerAction hj (a⁻¹ * b) = y.val := by
  change x.val.val = MulAut.conj a at ha
  change z.val.val = MulAut.conj b at hb
  rw [← Subtype.val_inj,← Subtype.val_inj]
  change x.val.val * y.val.val = z.val.val ↔ _
  rw [ha,hb]
  conv_rhs =>
    rw [← Subtype.val_inj]
  change _ ↔ MulAut.conj (a⁻¹ * b) = y.val.val
  rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul,eq_comm]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
