module

public import GIReduce.LogSquared.Coordinates.RowGather
public import GIReduce.LogSquared.Coordinates.NativeFamily
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Split

@[expose] public section

/-! # Measure a refined label by the original fourth-power columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


open GI.Vector.Coordinates.Decompose.Effective GI.FiniteAlgebra

variable (c : CoverFacts) (main : GI.CFSG) (a : (joined C c main).I)

def joinedColumns :
    SplitColumns N.powerBase.K N.Fourth ((joined C c main).W a) (Four N.ambientIndex) where
  basis := N.ambientFourthBasis
  order := N.fourthRows
  full := N.fourthRows_spec.full
  q := ((joined C c main).q a).comp N.fourthExtension.toLinearMap
  inc := N.fourthExtension.symm.toLinearMap.comp ((joined C c main).lift a)
  same w := by
    change (joined C c main).q a (N.fourthExtension
      (N.fourthExtension.symm ((joined C c main).lift a w))) = w
    rw [LinearEquiv.apply_symm_apply]
    exact (joined C c main).lift_eq a w

theorem joined_action (g : (joined C c main).labels.stabilizer a) (v : N.V) :
    ((joined C c main).fixed a).act g (GenuineRow.sample (joined C c main) a v) =
      GenuineRow.sample (joined C c main) a (N.action.act g.val v) := by
  unfold GenuineRow.sample
  rw [GI.Vector.Coordinates.Family.fixed_eq]
  exact congrArg ((joined C c main).q a) (N.actionOver_power N.powerBase.K g.val v)

end GI.LogSquared.Coordinates.Native
end
