module

public import GITheory.LogSquared.Positions.SchurField

@[expose] public section

/-!
# Linear action over the commuting ring and change of coefficients
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open GI.Linear

def whole (g : J) : Module.End (scalars J) V where
  toFun v := g.val v
  map_add' := map_add _
  map_smul' c x := DFunLike.congr_fun ((scalar_iff _).mp c.property g) x

theorem scalar_weight {F : Subgroup J} (g : F) (c : scalars J) :
    c.val * op J g.val ∈ Linear.Core.weight g := by
  intro a ha
  have he : a.val.conj c.val = c.val := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply]
    have hm := DFunLike.congr_fun ((scalar_iff _).mp c.property a) (a.val.symm x)
    change a.val (c.val (a.val.symm x)) = c.val (a.val (a.val.symm x)) at hm
    rwa [LinearEquiv.apply_symm_apply] at hm
  have e : a.val.conj (c.val * op J g.val) = a.val.conj c.val * a.val.conj (op J g.val) :=
    map_mul (LinearEquiv.conjAlgEquiv E a.val) _ _
  rw [e,he,Linear.Core.op_mem_weight g a ha,← mul_assoc,← mul_assoc,
    (scalar_iff _).mp c.property]

theorem scalar_sum {ι : Type} (f : ι → J) (s : Finset ι) (c : ι → scalars J)
    (he : ∀ x, ∑ i ∈ s, c i • whole (f i) x = 0) :
    ∑ i ∈ s, (c i).val * op J (f i) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  exact he x

end Test

end GI.LogSquared.Positions
end

