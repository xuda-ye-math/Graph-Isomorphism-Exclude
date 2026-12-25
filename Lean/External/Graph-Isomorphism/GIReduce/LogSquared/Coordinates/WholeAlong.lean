module

public import GIReduce.LogSquared.Coordinates.WholeReturn

@[expose] public section

/-! # Read the conjugated one-factor action before taking fourth powers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open FourthPower Decompose Decompose.Effective
open scoped _root_.Classical

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG) (r : Physical.Row C c main)


variable (i : C.activeSlots)


variable (g : C.slotFix (first C i))

abbrev across := returned (toFirst C i) (SlotFrame.action C (first C i) g)

theorem across_read :
    SlotFrame.rep C i (across C i g).toLinearMap =
      N.action.onEnd.act ((orbits C).transport i) (C.activeImplementation (first C i) g) := by
  rw [← SlotFrame.lift_read]
  have he := Along.transported (π := C.activePerm) C.refinement.system
    ((orbits C).transport i) i (first C i) ((orbits C).kind_target i)
    (SlotFrame.lift C (first C i) g)
  exact LinearMap.ext fun v => LinearMap.congr_fun he v

theorem reframe_pull {K U V H : Type} [Field K] [Group H] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (R : Normalized K H V) (e : U ≃ₗ[K] V) (x : H) :
    ((R.reframe e).act x).toLinearMap = pullBlock e (R.act x).toLinearMap := rfl

theorem copy_apply (t : groupAt C (first C i)) :
    ((copyModel C i (orbits C)).act t).toLinearMap =
      bringBack C i ((SlotFrame.measuredFourth C (first C i)).act t).toLinearMap := by
  have e : SlotOrbit.frame C.movingSystem.fourth (orbits C) id (fun _ _ => rfl)
      ((orbits C).kind i) i rfl = fourth N.powerBase.K (toFirst C i) :=
    identify_four C.movingSystem ((orbits C).transport i) i _ ((orbits C).kind_target i)
  unfold copyModel CopyAction.atCopy bringBack
  exact (reframe_pull _ _ t).trans (congrArg (fun f => pullBlock f
    ((SlotFrame.measuredFourth C (first C i)).act t).toLinearMap) e)

end Physical

end GI.LogSquared.Coordinates.Native
end
