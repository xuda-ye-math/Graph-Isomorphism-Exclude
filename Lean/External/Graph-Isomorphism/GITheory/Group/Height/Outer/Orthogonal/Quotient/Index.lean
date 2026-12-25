module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Coordinates
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Conjugates
public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Final
public import GITheory.Group.Simple.Outer

@[expose] public section

/-!
# At most three cosets of the ordered-pair image

First adjust an automorphism by an inner automorphism so that it fixes
the translation group. Opposition then puts the second image in the
affine chart. A translation brings it back to the chosen origin.
-/

noncomputable section

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

def project : pair hr q →* Outer T :=
  (QuotientGroup.mk' (inner T)).comp (pair hr q).subtype

theorem adjust_map (X : Subgroup T) {a b : MulAut T}
    (h : X.map a.toMonoidHom = X.map b.toMonoidHom) :
    X.map (b⁻¹ * a).toMonoidHom = X := by
  change X.map (b⁻¹.toMonoidHom.comp a.toMonoidHom) = X
  rw [← Subgroup.map_map,h,Subgroup.map_map]
  change X.map (b⁻¹*b).toMonoidHom = X
  rw [inv_mul_cancel]
  exact Subgroup.map_id _

include hk in
theorem affine_of_opp {g : Omega R} (h : Opp (translations hr q) (AxisRoot hr q g)) :
    ∃ x, AxisRoot hr q g = affine hr q x := by
  have hn := (translations_opp_iff hr q hk _).mp h
  have hx := as_point _ (R := R) (by rw [preserve]; simp [form,left]) hn
  let x := (g.val (left F Z)).1.2⁻¹ • (g.val (left F Z)).2
  obtain ⟨c,hc,he⟩ := affine_point hr x
  refine ⟨x,(conj_translations_eq_iff hr q hk g _).mpr
    ⟨_,div_ne_zero hn hc,?_⟩⟩
  rw [he,smul_smul,div_mul_cancel₀ _ hc]
  exact hx

include hq hk

theorem affine_adjustment (a : MulAut T)
    (ha : (translations hr q).map a.toMonoidHom = translations hr q) :
    ∃ x, (MulAut.conj (q (shift hr x)))⁻¹ * a ∈ pair hr q := by
  obtain ⟨g,hg⟩ := hq (a (q (flip hr)))
  have hm : (other hr q).map a.toMonoidHom = AxisRoot hr q g := by
    rw [other,AxisRoot,map_conj,ha,← hg]
    rfl
  have ho : Opp (translations hr q) (other hr q) := by
    apply (translations_opp_iff hr q hk (flip hr)).mpr
    obtain ⟨c,hc,he⟩ := flip_left hr
    simpa [he,right] using hc
  have hh := (opp_map_iff a _ _).mpr ho
  rw [ha,hm] at hh
  obtain ⟨x,hx⟩ := affine_of_opp hr q hk hh
  refine ⟨x,(mem_pair hr q _).mpr ⟨adjust_map _ ?_,adjust_map _ ?_⟩⟩
  · rw [ha]
    exact (Subgroup.mem_normalizer_iff_map_conj_eq.mp
      ((translations hr q).le_normalizer ⟨x,rfl⟩)).symm
  rw [hm,hx,affine_eq]

theorem adjusted_class (a : MulAut T) (t : T)
    (ha : (translations hr q).map a.toMonoidHom =
      (translations hr q).map (MulAut.conj t).toMonoidHom) :
    QuotientGroup.mk' (inner T) a ∈ (project hr q).range := by
  obtain ⟨x,hx⟩ := affine_adjustment hr q hq hk _ (adjust_map _ ha)
  refine ⟨⟨_,hx⟩,?_⟩
  let p := QuotientGroup.mk' (inner T)
  have hi (v : T) : p (MulAut.conj v) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨v,rfl⟩
  change p ((MulAut.conj (q (shift hr x)))⁻¹ * ((MulAut.conj t)⁻¹ * a)) = p a
  rw [map_mul,map_mul,map_inv,map_inv,hi,hi,inv_one,one_mul,one_mul]

theorem project_index [Finite T] : (project hr q).range.index ≤ 3 := by
  obtain ⟨U,hu,h⟩ := recognize hr q hq hk
  have hv : U ≤ (project hr q).range.comap (QuotientGroup.mk' (inner T)) := by
    intro a ha
    obtain ⟨t,ht⟩ := h a ha
    exact adjusted_class hr q hq hk a t ht
  rw [← (project hr q).range.index_comap_of_surjective (QuotientGroup.mk'_surjective (inner T))]
  exact (Subgroup.index_antitone hv).trans hu

end GI.Height.OuterBudget.Quad
