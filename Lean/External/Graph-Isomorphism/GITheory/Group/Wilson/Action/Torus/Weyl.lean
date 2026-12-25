module

public import GITheory.Group.Wilson.Action.Torus.Basic

@[expose] public section

/-!
# Weyl action and generation of the split torus

The first reflection changes only the second torus parameter.
Its commutators give every second-coordinate element because the
twist is surjective. The second reflection exchanges the parameters
and gives the inverse-parameter diagonal by commutators.
-/

namespace GI.Wilson

open Point

variable {F : Type*} [Field F] {τ : F ≃+* F}

theorem rho_torus (hτ : Twist τ) (a b : Fˣ) :
    rho F * torus τ a b * (rho F)⁻¹ = torus τ a (image τ a / b) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply LinearEquiv.ext
  intro x
  funext i
  change (weight τ a b (first i) : F) * x (first i) =
    (weight τ a (image τ a / b) i : F) * x (first i)
  cases i <;> simp [first,weight,image_div,image_image hτ,image_apply] <;> field_simp <;> simp

variable [CharP F 2]

theorem sigma_torus (τ : F ≃+* F) (a b : Fˣ) :
    sigma F * torus τ a b * (sigma F)⁻¹ = torus τ b a := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply LinearEquiv.ext
  intro x
  funext i
  change swap (torus τ a b x) i = (weight τ b a i : F) * swap x i
  cases i <;> simp [swap,second,torus_apply,weight] <;> field_simp <;> simp

theorem rho_H (hτ : Twist τ) (g : group τ) (hg : g ∈ H τ) :
    (⟨rho F,rho_mem τ⟩ : group τ) * g * (⟨rho F,rho_mem τ⟩ : group τ)⁻¹ ∈ H τ := by
  obtain ⟨a,b,h⟩ := (mem_H τ g).mp hg
  apply (mem_H τ _).mpr
  refine ⟨a,image τ a / b,?_⟩
  change _ = rho F * g.val * (rho F)⁻¹
  rw [← h,rho_torus hτ]

theorem sigma_H (τ : F ≃+* F) (g : group τ) (hg : g ∈ H τ) :
    (⟨sigma F,sigma_mem τ⟩ : group τ) * g * (⟨sigma F,sigma_mem τ⟩ : group τ)⁻¹ ∈ H τ := by
  obtain ⟨a,b,h⟩ := (mem_H τ g).mp hg
  apply (mem_H τ _).mpr
  refine ⟨b,a,?_⟩
  change _ = sigma F * g.val * (sigma F)⁻¹
  rw [← h,sigma_torus]

open scoped commutatorElement

theorem torus_mem_derived (hτ : Twist τ) (a b : Fˣ) :
    torus τ a b ∈ ⁅group τ,group τ⁆ := by
  let c := image τ.symm (a*b)
  have hc : image τ c = a*b := by
    apply Units.ext
    rw [image_apply,show c = image τ.symm (a*b) from rfl,image_apply,RingEquiv.apply_symm_apply]
  have he : ⁅sigma F,torus τ 1 a⁆ * ⁅rho F,torus τ c 1⁆ = torus τ a b := by
    rw [commutatorElement_def,commutatorElement_def,sigma_torus,rho_torus hτ,
      torus_inv,torus_inv,torus_mul,torus_mul,torus_mul,hc]
    simp
  rw [← he]
  exact Subgroup.mul_mem _
    (Subgroup.commutator_mem_commutator (sigma_mem τ) (torus_mem τ 1 a))
    (Subgroup.commutator_mem_commutator (rho_mem τ) (torus_mem τ c 1))

end GI.Wilson
