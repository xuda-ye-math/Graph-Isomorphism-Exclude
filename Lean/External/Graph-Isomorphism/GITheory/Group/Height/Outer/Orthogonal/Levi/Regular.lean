module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Irreducible
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Reflection

@[expose] public section

/-!
# Irreducibility for every regular complementary action

The remaining dimensions are anisotropic. A reflection with a
nonzero displacement on a vector of an invariant subspace forces
its direction into that subspace. Such directions span the space.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

theorem Levi.anisotropic_irreducible (hr : R.polarBilin.Nondegenerate)
    (ha : ∀ z, R z = 0 → z = 0) (W : Submodule F Z)
    (hw : ∀ g : Z ≃ₗ[F] Z, g ∈ group R → ∀ x ∈ W, g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases he : ∃ x ∈ W, x ≠ 0
  · right
    obtain ⟨x,hx,hne⟩ := he
    have hm (y : Z) (hy : polar R y x ≠ 0) : y ∈ W := by
      have ht : R y ≠ 0 := fun h => hy (by rw [ha y h, polar_zero_left])
      have h := W.sub_mem hx (hw _ (reflect_mem R y ht) _ hx)
      rwa [reflect_apply, sub_sub_cancel, W.smul_mem_iff (div_ne_zero hy ht)] at h
    have hy : ∃ y, polar R y x ≠ 0 := by
      by_contra! h
      exact hne (hr.2 x fun y => (polarBilin_apply_apply _ _ _).trans (h y))
    obtain ⟨y,hy⟩ := hy
    apply top_unique
    intro z _
    by_cases hz : polar R z x = 0
    · have h := hm (z+y) (by rwa [polar_add_left, hz, zero_add])
      simpa using W.sub_mem h (hm y hy)
    exact hm z hz
  left
  push Not at he
  exact (Submodule.eq_bot_iff _).mpr he

theorem Regular.irreducible [Finite F] [Finite Z] (hr : Regular R) (W : Submodule F Z)
    (hw : ∀ g : Z ≃ₗ[F] Z, g ∈ group R → ∀ x ∈ W, g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hd : 3 ≤ Module.finrank F Z
  · exact Quad.irreducible R hr.nondeg hd W hw
  apply Levi.anisotropic_irreducible hr.nondeg _ W hw
  intro z hz
  by_contra he
  obtain ⟨P⟩ := plane_of_isotropic hr.radical he hz
  have hp := P.dimension
  exact he (hr.two (by omega) z hz)

end GI.Height.OuterBudget.Quad
