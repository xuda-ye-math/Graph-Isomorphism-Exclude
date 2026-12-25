module

public import GIReduce.LogSquared.Coordinates.AxisConjugate
public import GIReduce.LogSquared.Coordinates.WholeAction

@[expose] public section

/-! # The uncompressed copy uses the fourth power of the original change of basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Coordinates GI.Vector.Affine GI.FiniteAlgebra Module
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Physical
variable {K V W X G : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {U : X → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

theorem identify_four (M : TensorMotion K U G) (g : G) (x y : X) (e : M.π g x = y) :
    M.fourth.identify g x y e = fourth K (M.identify g x y e) := by
  subst y
  rfl

def returned (e : W ≃ₗ[K] V) (a : V ≃ₗ[K] V) := (e.trans a).trans e.symm

theorem fourth_returned (e : W ≃ₗ[K] V) (a : V ≃ₗ[K] V) :
    (fourth K (returned e a)).toLinearMap =
      pullBlock (fourth K e) (fourth K a).toLinearMap := by
  unfold fourth returned
  simp only [TensorProduct.congr_trans]
  rfl

end Physical

end GI.LogSquared.Coordinates.Native
end
