module

public import GITheory.Group.Height.Outer.PSp.Basis.Coordinates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# A basis for the normalized image coordinates

The images of the old basis vectors realize the individual axes, up to
nonzero factors. Surjectivity of the coordinate map, followed by equality
of dimensions, supplies a basis even without assuming that the point map
is bijective.
-/

namespace GI.Height.OuterBudget.Symp.Planes

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] {f : V → V}
  [Fintype ι] [DecidableEq ι]

theorem coordinate_surjective (B : Module.Basis ι F V) (L : V →ₗ[F] ι → F)
    (h : ∀ x i, L (f x) i = 0 ↔ B.equivFun x i = 0) : Function.Surjective L := by
  intro y
  refine ⟨∑ i, (y i / L (f (B i)) i) • f (B i),?_⟩
  rw [map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    apply div_mul_cancel₀
    rw [Ne,h,B.equivFun_self,ite_eq_left rfl]
    exact one_ne_zero
  · intro i _ hij
    rw [map_smul,Pi.smul_apply,(h (B i) j).mpr (by rw [B.equivFun_self,ite_eq_right hij]),smul_zero]
  · simp

theorem chart [FiniteDimensional F V] (h : Planes F f) (B : Module.Basis ι F V) :
    ∃ C : Module.Basis ι F V, Chart (fun x => C.equivFun (f (B.equivFun.symm x))) := by
  obtain ⟨L,hL,h1⟩ := h.coordinates B
  have hs := coordinate_surjective B L hL
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank B.equivFun.finrank_eq).mpr hs
  let C := LinearEquiv.ofBijective L ⟨hi,hs⟩
  refine ⟨Module.Basis.ofEquivFun C,?_⟩
  rw [Module.Basis.equivFun_ofEquivFun]
  refine ⟨h.transport B.equivFun C,?_,h1⟩
  intro x i
  change L (f (B.equivFun.symm x)) i = 0 ↔ x i = 0
  rw [hL,B.equivFun.apply_symm_apply]

end GI.Height.OuterBudget.Symp.Planes
