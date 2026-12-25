module

public import GITheory.Group.Wilson.Action.Torus.Weyl
public import GITheory.Group.Wilson.Action.Triangular.Roots
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

/-!
# The center of the large Ree group

A central element normalizes the positive subgroup. In a product of
a translation and a torus element, centrality makes the translation
fixed by the whole torus. The two reflections then force the diagonal
parameters to be equal and fixed by the twist.
-/

namespace GI.Wilson

open Subgroup

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem center_le_H (hτ : Twist τ)
    (hn : normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ)
    (hf : ∀ u ∈ positive hτ, (∀ t ∈ H τ, t*u = u*t) → u = 1) :
    center (group τ) ≤ H τ := by
  have ht : H τ ≤ normalizer (positive hτ : Set (group τ)) := by rw [hn]; exact le_sup_right
  intro g hg
  have hm : g ∈ (normalizer (positive hτ : Set (group τ)) : Set (group τ)) :=
    center_le_normalizer _ hg
  rw [hn,coe_mul_of_right_le_normalizer_left _ _ ht] at hm
  obtain ⟨u,hu,t,ht,rfl⟩ := hm
  have h₁ : u = 1 := by
    apply hf u hu
    intro k hk
    let _ := H_abelian τ
    have htk : t*k = k*t := setLike_mul_comm ht hk
    have he := Subgroup.mem_center_iff.mp hg k
    rw [← mul_assoc,mul_assoc u t k,htk,← mul_assoc u,mul_left_inj] at he
    exact he
  change u*t ∈ H τ
  rwa [h₁,one_mul]

theorem central_torus (hτ : Twist τ) {g : group τ} (hg : g ∈ center (group τ))
    (hm : g ∈ H τ) : g = 1 := by
  obtain ⟨a,b,he⟩ := (mem_H τ g).mp hm
  have hc (w : Ambient F) (hw : w ∈ group τ) : w*g.val*w⁻¹ = g.val := by
    apply mul_inv_eq_iff_eq_mul.mpr
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hg ⟨w,hw⟩)
  have hs := hc (sigma F) (sigma_mem τ)
  rw [← he,sigma_torus] at hs
  have hab := (torus_injective τ hs).2
  subst b
  have hr := hc (rho F) (rho_mem τ)
  rw [← he,rho_torus hτ] at hr
  have ha : image τ a = a^2 := by
    rw [pow_two]
    exact div_eq_iff_eq_mul.mp (torus_injective τ hr).2
  have hf : image τ a = a := by
    apply Units.ext
    apply τ.injective
    change (image τ (image τ a)).val = (image τ a).val
    rw [image_image hτ,ha]
  rw [hf,pow_two] at ha
  have h₁ : a = 1 := mul_left_cancel (ha.symm.trans (mul_one a).symm)
  apply Subtype.ext
  rw [← he,h₁,torus_one]
  rfl

theorem center_eq_bot (hτ : Twist τ)
    (hn : normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ)
    (hf : ∀ u ∈ positive hτ, (∀ t ∈ H τ, t*u = u*t) → u = 1) :
    center (group τ) = ⊥ :=
  eq_bot_iff.mpr fun _ hg => mem_bot.mpr (central_torus hτ hg (center_le_H hτ hn hf hg))

end GI.Wilson
