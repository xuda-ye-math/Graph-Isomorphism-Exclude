module

public import GIReduce.LogSquared.Coordinates.NativePermutation
public import GIReduce.LogSquared.Coordinates.SlotFourth

@[expose] public section

/-!
# The projective action on the retained natural image
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)


variable [DecidableEq P] [Nontrivial N.V] (hi : compress C i)

omit [Nontrivial N.V] in
theorem letterKernel : (letterPerm C i hi).ker ≤ (C.movingAut i).ker :=
  fun g hg => (letterPerm_eq_one C i hi g).mp hg

def letterExtension : (alternatingSlot C i hi).Extension (letterPerm C i hi).range where
  full := letterPerm_full C i hi
  τ := SlotFrame.measuredImage C i (letterPerm C i hi) (letterKernel C i hi)
  agrees x := by
    let e := model C i hi
    obtain ⟨u,rfl⟩ := (e.surjective.comp (C.upperRead_onto i)) x
    let g := C.upperFix i u
    have he : Subgroup.inclusion (letterPerm_full C i hi)
        (e (C.upperRead i u)) = (letterPerm C i hi).rangeRestrict g :=
      Subtype.ext (letterPerm_inner C i hi u).symm
    obtain ⟨b,hb⟩ := SlotFrame.measured_factor C i _ (letterKernel C i hi) g
    obtain ⟨c,hc⟩ := C.fixedInner i u
    refine ⟨b*c,fun v => ?_⟩
    change (SlotFrame.measuredImage C i _ (letterKernel C i hi)).act
      (Subgroup.inclusion (letterPerm_full C i hi) (e (C.upperRead i u))) v =
      _ • (C.movingAction i).act (e.symm (e (C.upperRead i u))) v
    rw [he,hb,e.symm_apply_apply,Units.val_mul,mul_smul]
    exact congrArg ((b : N.powerBase.K) • ·) (hc v)


end Native
end

end GI.LogSquared.Coordinates
