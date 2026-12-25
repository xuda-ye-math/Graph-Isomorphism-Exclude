module

public import GITheory.Group.Height.Outer.PSU.Cover.Lines
public import GITheory.Group.Height.Outer.PSU.Normalize.Opposition

@[expose] public section

/-!
# Weyl inversion on the unitary chart

The Weyl element sends a finite chart point to another finite point
exactly when its last coordinate is nonzero. The normalizer test
detects this condition in the quotient. Equality of the corresponding
root groups then determines both coordinates of the inverted point.
-/

namespace GI.Height.OuterBudget.Unitary

open Levi

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    {δ z₀ z : F} {x : ι → F}

theorem weyl_scale (hd : δ ≠ 0) (hs : star δ = -δ) (x : ι → F) (hn : z ≠ 0) :
    (weyl ι δ hd hs).val (1,x,z) =
      (δ⁻¹*z) • ((1,(δ/z) • x,-(δ^2)/z) : V ι F) := by
  have h₁ : δ⁻¹*z * (δ/z) = 1 := by field_simp
  have h₂ : δ⁻¹*z * (-(δ^2)/z) = -δ := by field_simp
  rw [weyl_apply]
  simp only [Prod.smul_mk,smul_smul,smul_eq_mul,h₁,h₂,one_smul,mul_one]

theorem admissible_invert (hd : δ ≠ 0) (hs : star δ = -δ) (h : Admissible x z)
    (hn : z ≠ 0) : Admissible ((δ/z) • x) (-(δ^2)/z) := by
  have hv := preserve (weyl ι δ hd hs) (1,x,z) (1,x,z)
  have h₀ : form ((1,x,z) : V ι F) (1,x,z) = 0 := by
    simp only [form,star_one,one_mul,mul_one,h.diagonal,add_neg_cancel]
  rw [weyl_scale hd hs x hn,form_scale,h₀] at hv
  have hm := mul_ne_zero (inv_ne_zero hd) hn
  have he := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (star_ne_zero.mpr hm) hm)
  simp only [form,star_one,one_mul,mul_one] at he
  exact eq_neg_of_add_eq_zero_left he

theorem shift_weyl_axis (hd : δ ≠ 0) (hs : star δ = -δ) (h : Admissible x z) :
    (shift x z h * weyl ι δ hd hs).val (0,0,1) = δ⁻¹ • ((1,x,z) : V ι F) := by
  have hw : (weyl ι δ hd hs).val (0,0,1) = δ⁻¹ • ((1,0,0) : V ι F) := by
    rw [weyl_apply]
    simp
  rw [mul_apply,hw,map_smul,shift_at_one]

theorem weyl_shift_weyl_first (hd : δ ≠ 0) (hs : star δ = -δ) (h : Admissible x z) :
    ((weyl ι δ hd hs * (shift x z h * weyl ι δ hd hs)).val (e ι F)).1 =
      δ⁻¹ * (δ⁻¹ * z) := by
  rw [mul_apply,e,shift_weyl_axis,map_smul,weyl_apply]
  rfl

variable (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F)) (hz : star z₀ ≠ z₀)

include hk hz in
theorem inverse_roots_iff (hd : δ ≠ 0) (hs : star δ = -δ) (h : Admissible x z)
    (hn : z ≠ 0) {y : ι → F} {u : F} (k : Admissible y u) :
    turn (root q) (q (weyl ι δ hd hs * (shift x z h * weyl ι δ hd hs))) =
      turn (root q) (q (shift y u k * weyl ι δ hd hs)) ↔
    y = (δ/z) • x ∧ u = -(δ^2)/z := by
  rw [turn,turn,conj_root_eq_iff q hk hz,mul_apply,shift_weyl_axis,shift_weyl_axis,
    map_smul,weyl_scale hd hs x hn]
  have hm := mul_ne_zero (inv_ne_zero hd) hn
  constructor
  · rintro ⟨c,_,hc⟩
    rw [smul_comm c] at hc
    have hv := smul_right_injective _ (inv_ne_zero hd) hc
    have he : c = δ⁻¹*z := by simpa using congrArg Prod.fst hv.symm
    rw [he] at hv
    have ht := smul_right_injective _ hm hv
    simpa only [Prod.mk.injEq,true_and] using ht.symm
  rintro ⟨rfl,rfl⟩
  exact ⟨_,hm,smul_comm _ _ _⟩

include hk hz in
theorem weyl_chart_coordinates (hd : δ ≠ 0) (hs : star δ = -δ) (a : MulAut T)
    (ha : (root q).map a.toMonoidHom = root q)
    (hw : a (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs))
    {x' : ι → F} {z' : F} {h : Admissible x z} {h' : Admissible x' z'}
    (he : a (q (shift x z h)) = q (shift x' z' h')) (hn : z ≠ 0) :
    z' ≠ 0 ∧ ∀ {y : ι → F} {u u' : F} {k : Admissible ((δ/z) • x) u}
      {k' : Admissible y u'}, u = -(δ^2)/z →
        a (q (shift ((δ/z) • x) u k)) = q (shift y u' k') →
        y = (δ/z') • x' ∧ u' = -(δ^2)/z' := by
  let w := weyl ι δ hd hs
  let g := w * (shift x z h * w)
  let g' := w * (shift x' z' h' * w)
  have hg : a (q g) = q g' := by simp only [g,g',w,map_mul,hw,he]
  have hm : (turn (root q) (q g)).map a.toMonoidHom = turn (root q) (q g') :=
    map_conj_root q a ha hg
  have hn' : z' ≠ 0 := by
    intro h₀
    have ht : (g.val (e ι F)).1 ≠ 0 := by
      rw [weyl_shift_weyl_first hd hs h]
      exact mul_ne_zero (inv_ne_zero hd) (mul_ne_zero (inv_ne_zero hd) hn)
    apply transverse q hk hz ht
    apply turn_preserved _ a ha
    rw [hm]
    exact perpendicular q (by rw [weyl_shift_weyl_first hd hs h',h₀,mul_zero,mul_zero])
  refine ⟨hn',?_⟩
  intro y u u' k k' hu he'
  have hh : turn (root q) (q g) = turn (root q) (q (shift ((δ/z) • x) u k * w)) :=
    (inverse_roots_iff q hk hz hd hs h hn k).mpr ⟨rfl,hu⟩
  have hj : a (q (shift ((δ/z) • x) u k * w)) = q (shift y u' k' * w) := by
    simp only [w,map_mul,hw,he']
  apply (inverse_roots_iff q hk hz hd hs h' hn' k').mp
  exact hm.symm.trans ((congrArg (fun R : Subgroup T => R.map a.toMonoidHom) hh).trans
    (map_conj_root q a ha hj))

include hk hz in
theorem weyl_chart (hd : δ ≠ 0) (hs : star δ = -δ) (a : MulAut T)
    (ha : (root q).map a.toMonoidHom = root q)
    (hw : a (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs))
    {x' : ι → F} {z' : F} {h : Admissible x z} {h' : Admissible x' z'}
    (he : a (q (shift x z h)) = q (shift x' z' h')) (hn : z ≠ 0) :
    z' ≠ 0 ∧ ∀ {y : ι → F} {u u' : F} {k : Admissible ((δ/z) • x) u}
      {k' : Admissible y u'}, u = -(δ^2)/z →
        a (q (shift ((δ/z) • x) u k)) = q (shift y u' k') → y = (δ/z') • x' := by
  obtain ⟨hn',hi⟩ := weyl_chart_coordinates q hk hz hd hs a ha hw he hn
  exact ⟨hn',fun hu he' => (hi hu he').1⟩

end GI.Height.OuterBudget.Unitary
