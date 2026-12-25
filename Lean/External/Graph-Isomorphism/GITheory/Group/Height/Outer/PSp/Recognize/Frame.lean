module

public import GITheory.Group.Height.Outer.PSp.Recognize.Form
public import GITheory.Group.Height.Outer.PSp.Geometry.Scaled

@[expose] public section

/-!
# Extending an isotropic frame by one vector

Two transvections suffice to map one possible extension to another
while fixing the current subspace pointwise. The choice of a common
intermediate vector works in characteristic two as well.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {W : Submodule F (E × E)} {x y : E × E}

def perp (ℓ : E →ₗ[F] F) (W : Submodule F (E × E)) := (form ℓ).orthogonal W

theorem mem_perp : x ∈ perp ℓ W ↔ ∀ v ∈ W, pair ℓ v x = 0 := Iff.rfl

theorem mem_perp_left (hx : x ∈ perp ℓ W) (hy : y ∈ W) : pair ℓ x y = 0 :=
  form_refl ℓ y x (mem_perp.mp hx y hy)

theorem send_once (hx : x ∈ perp ℓ W) (hy : y ∈ perp ℓ W) (h : pair ℓ y x ≠ 0) :
    ∃ g : Sp ℓ, (∀ v ∈ W, g.val v = v) ∧ g.val x = y := by
  let z := y - x
  have hz : z ∈ perp ℓ W := (perp ℓ W).sub_mem hy hx
  have hz' : pair ℓ z x = pair ℓ y x := by
    rw [show z = y + (-1:F) • x by rw [neg_one_smul,← sub_eq_add_neg],add_pair,smul_pair,
      pair_self,mul_zero,add_zero]
  refine ⟨scaled ℓ z (pair ℓ y x)⁻¹,fun v hv => ?_,?_⟩
  · rw [scaled_apply,mem_perp_left hz hv,mul_zero,zero_smul,add_zero]
  rw [scaled_apply,hz',inv_mul_cancel₀ h,one_smul]
  exact add_sub_cancel _ _

variable [Module.Finite F E]

theorem perp_perp (hℓ : ℓ 1 = 1) (W : Submodule F (E × E)) : perp ℓ (perp ℓ W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal (form_nondeg hℓ) (form_refl ℓ) _

theorem perp_rank (hℓ : ℓ 1 = 1) (W : Submodule F (E × E)) :
    finrank F (perp ℓ W) = 2 * finrank F E - finrank F W := by
  rw [perp,LinearMap.BilinForm.finrank_orthogonal (form_nondeg hℓ),
    Module.finrank_prod, two_mul]

theorem dual_witness (hℓ : ℓ 1 = 1) (hx : x ∉ W) :
    ∃ z ∈ perp ℓ W, pair ℓ z x ≠ 0 := by
  by_contra! hn
  exact hx (perp_perp hℓ W ▸ (mem_perp.mpr hn : x ∈ perp ℓ (perp ℓ W)))

theorem send (hℓ : ℓ 1 = 1)
    (hx : x ∈ perp ℓ W) (hx' : x ∉ W) (hy : y ∈ perp ℓ W) (hy' : y ∉ W) :
    ∃ g : Sp ℓ, (∀ v ∈ W, g.val v = v) ∧ g.val x = y := by
  obtain ⟨a,ha,ha'⟩ := dual_witness hℓ hx'
  obtain ⟨b,hb,hb'⟩ := dual_witness hℓ hy'
  have hz : ∃ z ∈ perp ℓ W, pair ℓ z x ≠ 0 ∧ pair ℓ z y ≠ 0 := by
    by_cases hay : pair ℓ a y = 0
    · by_cases hbx : pair ℓ b x = 0
      · exact ⟨a+b,(perp ℓ W).add_mem ha hb,by rwa [add_pair,hbx,add_zero],
          by rwa [add_pair,hay,zero_add]⟩
      exact ⟨b,hb,hbx,hb'⟩
    exact ⟨a,ha,ha',hay⟩
  obtain ⟨z,hz,hzx,hzy⟩ := hz
  obtain ⟨g,hg,hgx⟩ := send_once hx hz hzx
  obtain ⟨f,hf,hfy⟩ := send_once hz hy (by rw [pair_skew]; exact neg_ne_zero.mpr hzy)
  exact ⟨f*g,fun v hv => by rw [Symplectic.mul_apply,hg v hv,hf v hv],by rw [Symplectic.mul_apply,hgx,hfy]⟩

end GI.Height.OuterBudget.Symp.Recognize
