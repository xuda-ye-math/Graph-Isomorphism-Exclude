module

public import GITheory.LogSquared.Dense.Spread

@[expose] public section

/-!
# Full one-parameter transvections in a linear representation
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
variable {G : Type} [Group G] (ρ : G →* V ≃ₗ[F] V)

def directions (f : V →ₗ[F] F) : Submodule F V where
  carrier := {v | f v = 0 ∧ ∀ c : F, ∃ g : G, ∀ w : V, ρ g w = w + (c * f w) • v}
  zero_mem' := ⟨map_zero _,fun c => ⟨1,fun w => by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx,ux⟩ ⟨hy,uy⟩
    refine ⟨by rw [map_add,hx,hy,add_zero],fun c => ?_⟩
    obtain ⟨g,hg⟩ := ux c
    obtain ⟨h,hh⟩ := uy c
    refine ⟨h*g,fun w => ?_⟩
    rw [map_mul,mul_apply_eq_comp,hg,hh,map_add,map_smul,hx,
      smul_zero,add_zero,smul_add,add_assoc]
  smul_mem' := by
    rintro c x ⟨hx,ux⟩
    refine ⟨by rw [map_smul,hx,smul_zero],fun t => ?_⟩
    obtain ⟨g,hg⟩ := ux (t*c)
    refine ⟨g,fun w => ?_⟩
    rw [hg,smul_smul,mul_right_comm]

def pull (g : G) (f : V →ₗ[F] F) := f.comp (ρ g⁻¹).toLinearMap

theorem pull_apply (g : G) (f : V →ₗ[F] F) (x : V) : pull ρ g f x = f (ρ g⁻¹ x) := rfl

theorem cancel (g : G) (x : V) : ρ g⁻¹ (ρ g x) = x := by
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
  rfl

theorem conjugate {f : V →ₗ[F] F} {x : V} (hx : x ∈ directions ρ f) (g : G) :
    ρ g x ∈ directions ρ (pull ρ g f) := by
  refine ⟨by rw [pull_apply,cancel]; exact hx.1,fun c => ?_⟩
  obtain ⟨h,hh⟩ := hx.2 c
  refine ⟨g*(h*g⁻¹),fun w => ?_⟩
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hh,
    map_add,map_smul,pull_apply,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

end GI.LogSquared.Dense
