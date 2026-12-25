module

public import GITheory.LogSquared.Dense.Directions

@[expose] public section

/-!
# Transfer of directions between conjugate functionals
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
variable {G : Type} [Group G] (ρ : G →* V ≃ₗ[F] V)

theorem pull_mul (g h : G) (f : V →ₗ[F] F) :
    pull ρ g (pull ρ h f) = pull ρ (g*h) f := by
  ext
  rw [pull_apply,pull_apply,pull_apply,mul_inv_rev,map_mul,mul_apply_eq_comp]

theorem pull_one (f : V →ₗ[F] F) : pull ρ 1 f = f := by
  ext
  rw [pull_apply,inv_one,map_one]
  rfl

theorem orbit_rank (g : G) (f : V →ₗ[F] F) :
    finrank F (directions ρ (pull ρ g f)) = finrank F (directions ρ f) := by
  have he : directions ρ (pull ρ g f) = (directions ρ f).map (ρ g).toLinearMap := by
    apply le_antisymm
    · intro y hy
      have h := conjugate ρ hy g⁻¹
      rw [pull_mul,inv_mul_cancel,pull_one] at h
      exact ⟨_,h,by change ρ g (ρ g⁻¹ y) = y; rw [← mul_apply_eq_comp,← map_mul,
        mul_inv_cancel,map_one]; rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact conjugate ρ hx g
  rw [he,LinearEquiv.finrank_map_eq]

theorem back {f k : V →ₗ[F] F} {x y : V} (hx : x ∈ directions ρ f)
    (hk : k x ≠ 0) (hy : y ∈ directions ρ k) (hf : f y = 0) :
    y ∈ directions ρ f := by
  obtain ⟨g,hg⟩ := hy.2 1
  have he : pull ρ g f = f := by
    ext v
    rw [pull_apply]
    have ha := congrArg f (hg (ρ g⁻¹ v))
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,map_add,map_smul,
      hf,smul_zero,add_zero] at ha
    exact ha.symm
  have h := conjugate ρ hx g
  rw [he,hg,one_mul,Submodule.add_mem_iff_right _ hx,Submodule.smul_mem_iff _ hk] at h
  exact h

theorem forward [FiniteDimensional F V] {f k : V →ₗ[F] F}
    (he : finrank F (directions ρ f) = finrank F (directions ρ k))
    {x : V} (hx : x ∈ directions ρ f) (hk : k x ≠ 0) :
    ∀ y ∈ directions ρ f, k y = 0 → y ∈ directions ρ k := by
  have ht : ∃ z ∈ directions ρ k, f z ≠ 0 := by
    by_contra! h
    have hle : directions ρ k ≤ directions ρ f :=
      fun z hz => back ρ hx hk hz (h z hz)
    rw [← Submodule.eq_of_le_of_finrank_le hle he.le] at hx
    exact hk hx.1
  obtain ⟨z,hz,hf⟩ := ht
  exact fun _ hy hy' => back ρ hz hf hy hy'

end GI.LogSquared.Dense
