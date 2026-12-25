module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Transport
public import GITheory.Group.Height.Outer.Order.Cone

@[expose] public section

/-!
# The inversion formula on the affine chart

An isometry exchanging the two axes acts by a fixed linear map
divided by the quadratic value. The same formula applies to the
image of that isometry under any ordered-pair automorphism.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

include hk

theorem affine_injective : Function.Injective (affine hr q) := by
  intro x y h
  obtain ⟨a,ha,hx⟩ := affine_point hr x
  obtain ⟨b,_,hy⟩ := affine_point hr y
  obtain ⟨c,_,he⟩ := (conj_translations_eq_iff hr q hk _ _).mp h
  rw [hx,hy,smul_smul] at he
  have hc := congrArg (fun v : Model F Z => v.1.2) he
  simp [point] at hc
  rw [← hc] at he
  exact congrArg Prod.snd (smul_right_injective _ ha he)

theorem inverted_affine (g : Omega R)
    (hl : ∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • right F Z)
    (hb : ∃ d : F, d ≠ 0 ∧ g.val (right F Z) = d • left F Z) :
    ∃ L : Z ≃ₗ[F] Z, ∀ x : Z, R x ≠ 0 →
      (affine hr q x).map (MulAut.conj (q g)).toMonoidHom =
        affine hr q ((R x)⁻¹ • L x) := by
  obtain ⟨L,hL⟩ := axis_inversion hr g hl hb
  refine ⟨L,fun x hx => ?_⟩
  obtain ⟨a,ha,he⟩ := hL x hx
  obtain ⟨b,hb,hx'⟩ := affine_point hr x
  obtain ⟨c,hc,hy⟩ := affine_point hr ((R x)⁻¹ • L x)
  rw [affine,← axisRoot_mul]
  apply (conj_translations_eq_iff hr q hk _ _).mpr
  refine ⟨b * a / c,div_ne_zero (mul_ne_zero hb ha) hc,?_⟩
  rw [mul_apply,hx',map_smul,he,hy,smul_smul,smul_smul,div_mul_cancel₀ _ hc]

theorem image_flip (a : pair hr q) (g : Omega R) (hg : q g = a.val (q (flip hr))) :
    (∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • right F Z) ∧
    (∃ d : F, d ≠ 0 ∧ g.val (right F Z) = d • left F Z) := by
  obtain ⟨u,hu,hl⟩ := flip_left hr
  obtain ⟨v,hv,hr'⟩ := flip_right hr
  obtain ⟨ht,ho⟩ := (mem_pair hr q _).mp a.property
  have h₁ : AxisRoot hr q g = other hr q := by
    conv_rhs => rw [← ho,other,AxisRoot,map_conj,ht,← hg]
    rfl
  have hw : AxisRoot hr q (flip hr * flip hr) = translations hr q := by
    rw [← axisRoot_one hr q]
    apply (conj_translations_eq_iff hr q hk _ _).mpr
    refine ⟨u*v,mul_ne_zero hu hv,?_⟩
    rw [mul_apply,hl,map_smul,hr',smul_smul]
    rfl
  have h₂ : AxisRoot hr q (g * flip hr) = AxisRoot hr q 1 := by
    rw [axisRoot_one]
    have he := congrArg (fun X : Subgroup T => X.map a.val.toMonoidHom) hw
    rw [axisRoot_mul] at he
    change ((other hr q).map _).map _ = _ at he
    rw [map_conj,ho,← hg,ht] at he
    exact (axisRoot_mul hr q _ _).trans he
  obtain ⟨c,hc,he⟩ := (conj_translations_eq_iff hr q hk _ _).mp h₁
  obtain ⟨d,hd,hf⟩ := (conj_translations_eq_iff hr q hk _ _).mp h₂
  refine ⟨⟨c*u,mul_ne_zero hc hu,by rw [he,hl,smul_smul]⟩,
    ⟨u⁻¹*d,mul_ne_zero (inv_ne_zero hu) hd,?_⟩⟩
  rw [mul_apply,hl,map_smul] at hf
  change _ = d • left F Z at hf
  rw [mul_smul,← hf,inv_smul_smul₀ hu]

include hq in
theorem inversion_formula (a : pair hr q) :
    ∃ L M : Z ≃ₗ[F] Z, ∀ x, R x ≠ 0 →
      coord hr q hk a ((R x)⁻¹ • L x) =
        (R (coord hr q hk a x))⁻¹ • M (coord hr q hk a x) := by
  obtain ⟨g,hg⟩ := hq (a.val (q (flip hr)))
  obtain ⟨hl,hb⟩ := image_flip hr q hk a g hg
  obtain ⟨L,hL⟩ := inverted_affine hr q hk _ (flip_left hr) (flip_right hr)
  obtain ⟨M,hM⟩ := inverted_affine hr q hk _ hl hb
  refine ⟨L,M,fun x hx => ?_⟩
  apply affine_injective hr q hk
  rw [← on_affine,← hL x hx,map_conj,on_affine hr q hk,← hg,
    hM _ (mt (cone hr q hk a x).mp hx)]

end GI.Height.OuterBudget.Quad
