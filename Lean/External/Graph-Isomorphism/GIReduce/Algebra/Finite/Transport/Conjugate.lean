module

public import GIReduce.Algebra.Finite.Transport.Cut
public import GITheory.Algebra.Finite.Affine.Window

@[expose] public section

/-!
# Solvability of the residual conjugation action
-/

namespace GI.FiniteAlgebra.LinearRight

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V)

theorem factors_onEnd : ρ.Factors ρ.onEnd := by
  intro g hg T
  have hi : ∀ v, ρ.act g⁻¹ v = v := by
    apply (ρ.left_eq_one g⁻¹).mp
    rw [map_inv,(ρ.left_eq_one g).mpr hg,inv_one]
  exact LinearMap.ext fun v => by rw [onEnd_apply,hg,hi]

theorem factors_end_quotient (U : Submodule F (Module.End F V)) (hu : ρ.onEnd.Stable U) :
    ρ.Factors (ρ.onEnd.quotient U hu) :=
  fun g hg => ρ.onEnd.factors_quotient U hu g (ρ.factors_onEnd g hg)

end GI.FiniteAlgebra.LinearRight
