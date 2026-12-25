module

public import GIReduce.LogSquared.Coordinates.SliceDrop

@[expose] public section

/-! # Recover the true inverse instead of a projectively equivalent lift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) E V]
    (b : Coordinates (ZMod p) (End E V))

theorem exactInverse (g : V ≃ₗ[E] V) :
    Cut.inner b g.toLinearMap = g.symm.toLinearMap := by
  let _ : IsSemisimpleRing (End E V) := IsSemisimpleRing.moduleEnd E V
  have h := Cut.inner_correct b g.toLinearMap
  apply LinearMap.ext
  intro x
  apply g.injective
  have hx := DFunLike.congr_fun h (g.symm x)
  change g (Cut.inner b g.toLinearMap (g (g.symm x))) = g (g.symm x) at hx
  rw [LinearEquiv.apply_symm_apply] at hx
  exact hx.trans (g.apply_symm_apply x).symm

end Corners
end GI.LogSquared.Coordinates.Native
end
