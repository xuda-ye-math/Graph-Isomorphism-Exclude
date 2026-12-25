module

public import GITheory.Vector.Affine.Principal.LayerUnits

@[expose] public section

/-!
# Comparing actions on a layer and its projective image

Conjugation on the layer algebra is determined by its values on subgroup
operators. The induced action on the projective image records those
values modulo the commutant scalars.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open scoped commutatorElement

theorem central_iff (g : G) :
    ρ.adjoint.left g = 1 ↔ ∀ x, ρ.left g * ρ.left x = ρ.left x * ρ.left g := by
  rw [← inv_inj,← map_inv,inv_one,ρ.adjoint_ker,ρ.intertwines_iff]
  constructor
  · intro h x
    exact LinearEquiv.ext fun v => LinearMap.congr_fun
      (h x⁻¹ (Subgroup.mem_top _)).symm v
  · intro h x _
    have e : (ρ.left g * ρ.left x⁻¹) = (ρ.left x⁻¹ * ρ.left g) := h _
    apply LinearMap.ext
    intro v
    have ht := DFunLike.congr_fun e.symm v
    simpa only [mul_apply_eq_comp,ρ.left_apply,inv_inv,mul_apply_eq_comp] using ht

variable (J : Subgroup G) [J.Normal]

theorem normalizes_projected (g : G) :
    ρ.adjoint.left g ∈ Subgroup.normalizer ((ρ.projected J).range : Set _) := by
  have h (x : G) (a) (ha : a ∈ (ρ.projected J).range) :
      ρ.adjoint.left x * a * (ρ.adjoint.left x)⁻¹ ∈ (ρ.projected J).range := by
    obtain ⟨u,rfl⟩ := ha
    refine ⟨⟨x*u.val*x⁻¹,Subgroup.Normal.conj_mem _ u.property x⟩,?_⟩
    change ρ.adjoint.left (x*u.val*x⁻¹) = _
    rw [map_mul,map_mul,map_inv]
    rfl
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  refine ⟨h g a,fun ha => ?_⟩
  simpa [mul_assoc] using h g⁻¹ _ ha

def onProjected : G →* MulAut (ρ.projected J).range :=
  (ρ.projected J).range.normalizerMonoidHom.comp
    (ρ.adjoint.left.codRestrict _ (ρ.normalizes_projected J))

theorem onProjected_apply (g : G) (u : J) :
    (ρ.onProjected J g ((ρ.projected J).rangeRestrict u)).val =
      ρ.adjoint.left g * ρ.adjoint.left u.val * (ρ.adjoint.left g)⁻¹ := rfl

theorem onProjected_ker (g : G) :
    g ∈ (ρ.onProjected J).ker ↔
      ∀ u ∈ J, ρ.adjoint.left g * ρ.adjoint.left u = ρ.adjoint.left u * ρ.adjoint.left g := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h u hu
    have he := ρ.onProjected_apply J g ⟨u,hu⟩
    rw [h,MulAut.one_apply] at he
    exact mul_inv_eq_iff_eq_mul.mp he.symm
  · intro h
    apply MulEquiv.ext
    intro x
    obtain ⟨u,rfl⟩ := (ρ.projected J).rangeRestrict_surjective x
    apply Subtype.ext
    rw [ρ.onProjected_apply,h _ u.property,mul_inv_cancel_right,MulAut.one_apply]
    rfl

def layerAction := ρ.fieldAction (ρ.layer_normal J)

theorem layerAction_ker (g : G) :
    g ∈ (ρ.layerAction J).ker ↔ ∀ u ∈ J, ρ.act g * ρ.act u = ρ.act u * ρ.act g := by
  rw [layerAction,ρ.fieldAction_ker]
  simp only [ρ.conjugate_fixed]
  constructor
  · exact fun h u hu => h _ (ρ.layer_mem hu)
  · exact fun h W hw => (ρ.centralizes_layer J (ρ.act g)
      (fun x hx => ((ρ.intertwines_iff _ _).mp hx g (Subgroup.mem_top _)).symm)
      (fun u hu => (h u hu).symm) W hw).symm

theorem layerAction_left (g : G) :
    g ∈ (ρ.layerAction J).ker ↔ ∀ u ∈ J, ρ.left g * ρ.left u = ρ.left u * ρ.left g := by
  rw [← Subgroup.inv_mem_iff,ρ.layerAction_ker]
  constructor
  · intro h u hu
    exact LinearEquiv.ext fun v => LinearMap.congr_fun (h u⁻¹ (J.inv_mem hu)) v
  · intro h u hu
    apply LinearMap.ext
    intro v
    have ht := DFunLike.congr_fun (h u⁻¹ (J.inv_mem hu)) v
    simpa only [mul_apply_eq_comp,ρ.left_apply,inv_inv,mul_apply_eq_comp] using ht

end GI.FiniteAlgebra.LinearRight
