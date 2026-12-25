module

public import GITheory.Auxiliary.SingleExponential.Components.Normal
public import GITheory.Algebra.Finite.Units

@[expose] public section

/-!
# Exact projection with a prescribed physical multiplier

A unit in either projected algebra lifts to a unit of the coupled
algebra. Its coordinate in the prescribed corner is enough to replace
that multiplier by the originally requested matrix on all of W.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Endpoints

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {z w : Address P R}
    {g : G} {p r q t : Wˣ}

open GI.Auxiliary.Projection

private theorem unit_preimage {A B : Type*} [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] [Finite A] [Finite B] (C : Subalgebra F A) (f : A →ₐ[F] B)
    (u : Bˣ) (h : u.val ∈ C.map f) :
    ∃ v : Cˣ, f v.val.val = u.val := by
  let π := f.comp C.val
  have hu : u.val ∈ π.range := by
    obtain ⟨a,ha,he⟩ := h
    exact ⟨⟨a,ha⟩,he⟩
  obtain ⟨v,hv⟩ := GI.FiniteAlgebra.units_surjective F π.rangeRestrict.toRingHom
    π.rangeRestrict_surjective (restrictUnit _ u hu)
  exact ⟨v,congrArg Subtype.val hv⟩

private theorem homogeneous_left (hr : r.val ∈ R.coeff)
    (h : (R.localize z.1 (restrictUnit R.coeff r hr)).val ∈ left P R x z) :
    onLeft P R (cut P R z x) (cut P R z x) 1 r := by
  obtain ⟨u,hu⟩ := unit_preimage _ (fst P R z) _ h
  let π := P.coeff.val.comp ((AlgHom.snd F R.coeff P.coeff).comp (coupled P R x z).val)
  refine ⟨Units.map π.toMonoidHom u,(P.one_iff _).mpr u.val.val.2.property,
    (R.one_iff _).mpr hr,?_⟩
  change cut P R z x * u.val.val.2.val = _
  have he : u.val.val.1.val * cut P R z x = cut P R z x * u.val.val.2.val := u.val.property
  change project F z.1 u.val.val.1 = project F z.1 ⟨r.val,hr⟩ at hu
  rw [← he,← left_project P R x z u.val.val.1,hu,left_project]

private theorem homogeneous_right (hp : p.val ∈ P.coeff)
    (h : (P.localize z.2 (restrictUnit P.coeff p hp)).val ∈ right P R x z) :
    onRight P R (cut P R z x) (cut P R z x) 1 p := by
  obtain ⟨u,hu⟩ := unit_preimage _ (snd P R z) _ h
  let π := R.coeff.val.comp ((AlgHom.fst F R.coeff P.coeff).comp (coupled P R x z).val)
  refine ⟨Units.map π.toMonoidHom u,(P.one_iff _).mpr hp,
    (R.one_iff _).mpr u.val.val.1.property,?_⟩
  change _ = u.val.val.1.val * cut P R z x
  have he : u.val.val.1.val * cut P R z x = cut P R z x * u.val.val.2.val := u.val.property
  change project F z.2 u.val.val.2 = project F z.2 ⟨p.val,hp⟩ at hu
  rw [he,← right_project P R x z u.val.val.2,hu,right_project]

theorem left_iff (h : Pass P R (cut P R z x) y g q t) (hr : R.allows g r) :
    onLeft P R (cut P R z x) y g r ↔
    (R.correction z.1 hr * (R.correction z.1 h.left)⁻¹).val ∈ left P R x z := by
  constructor
  · rintro ⟨p,k⟩
    exact (ratio k h).1
  · rw [R.correction_ratio]
    intro e
    obtain ⟨p,k⟩ := homogeneous_left _ e
    exact ⟨_,by simpa only [one_mul,inv_mul_cancel_right] using k.mul h⟩

theorem right_iff (h : Pass P R (cut P R z x) y g q t) (hp : P.allows g p) :
    onRight P R (cut P R z x) y g p ↔
    (P.correction z.2 hp * (P.correction z.2 h.right)⁻¹).val ∈ right P R x z := by
  constructor
  · rintro ⟨r,k⟩
    exact (ratio k h).2
  · rw [P.correction_ratio]
    intro e
    obtain ⟨r,k⟩ := homogeneous_right _ e
    exact ⟨_,by simpa only [one_mul,inv_mul_cancel_right] using k.mul h⟩

end GI.Auxiliary.SingleExponential.Components.Endpoints
