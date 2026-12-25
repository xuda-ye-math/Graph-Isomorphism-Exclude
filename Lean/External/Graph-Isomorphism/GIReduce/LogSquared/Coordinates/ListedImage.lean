module

public import GIReduce.LogSquared.Coordinates.SlotProjective

@[expose] public section

/-! # A reproducible section for the listed automorphism image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [Nontrivial N.V] [DecidableEq P]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable (main : GI.CFSG)

def image : ProjectiveRight N.powerBase.K (C.movingAut i).range (C.movingSpace i) :=
  SlotFrame.projective C i main

theorem image_factor (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, (image C i main).act ((C.movingAut i).rangeRestrict g) v =
      (c : N.powerBase.K) • (C.fixedAction i).act g v :=
  SlotFrame.compare C i main g

theorem represented : Realized (C.fixedAction i) (image C i main) := by
  intro g
  obtain ⟨c,hc⟩ := image_factor C i main g
  refine ⟨(C.movingAut i).rangeRestrict g,c⁻¹,fun v => ?_⟩
  rw [hc,Units.val_inv_eq_inv_val,inv_smul_smul₀ c.ne_zero]

theorem inner_represented :
    Realized (C.movingAction i) ((image C i main).comap (innerAction (C.movingAut_full i))) := by
  intro t
  obtain ⟨g,rfl⟩ := C.upperRead_onto i t
  obtain ⟨c,hc⟩ := image_factor C i main (C.upperFix i g)
  obtain ⟨a,ha⟩ := C.fixedInner i g
  have he : innerAction (C.movingAut_full i) (C.upperRead i g) =
      (C.movingAut i).rangeRestrict (C.upperFix i g) := Subtype.ext (C.movingAut_upper i g).symm
  refine ⟨C.upperRead i g,(c*a)⁻¹,fun v => ?_⟩
  change _ = _ • (image C i main).act (innerAction _ _) v
  rw [he,hc,ha,← mul_smul (c : N.powerBase.K) (a : N.powerBase.K),← Units.val_mul,
    Units.val_inv_eq_inv_val,inv_smul_smul₀ (c*a).ne_zero]

theorem absolute (K : Type) [Field K] [Algebra N.powerBase.K K] :
    Absolute K (image C i main) (innerAction (C.movingAut_full i)) :=
  absolute_of_realized (R := C.movingAction i) (Q := image C i main) (innerAction (C.movingAut_full i))
    (inner_represented C i main) (C.movingFull i)


end GI.LogSquared.Coordinates.Native
end

