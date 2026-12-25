module

public import GITheory.Group.Height.Outer.PSU.Cover.Inversion
public import GITheory.Group.Height.Outer.PSU.Matrix.Coordinates
public import GITheory.Group.Height.Outer.PSU.RankAction.Derived
public import GITheory.Group.Height.Outer.PSU.Quotient.Coefficient

@[expose] public section

/-!
# The orientation and isometry stages in the derived series

A second-derived automorphism already fixes the hyperbolic plane
pointwise. Applying the chart calculation gives its orientation.
If it fixes the last coefficient, its action on all translations is
induced by a linear isometry of the middle space.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    {u δ : F} (hu : star u ≠ u) (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F))
    (hd : δ ≠ 0) (hs : star δ = -δ)

def ActsBy (q : SU ι F →* T) (a : MulAut T) (g : (ι → F) ≃ₗ[F] (ι → F)) : Prop :=
  (∀ x y, B (g x) (g y) = B x y) ∧
    ∀ x z h, ∃ k, a (q (shift x z h)) = q (shift (g x) z k)

include hu hk

theorem chart_law (a : pair q δ hd hs) (hw : a.val (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs))
    {A : (ι → F) →+ (ι → F)} {D : (ι → F) → F}
    (hi : Function.Injective A) (hf : FixedLinear (F := F) A)
    (hm : ∀ x y, D (x+y) = D x + D y + B x y - B (A x) (A y))
    (hem : ∀ x z h, ∃ k, a.val (q (shift x z h)) = q (shift (A x) (z+D x) k)) :
    ChartLaw δ A D := by
  refine ⟨hi,hf,hm,?_,?_⟩
  · intro x hx
    have h₀ : Admissible x 0 := by rw [Admissible,hx,star_zero,neg_zero,add_zero]
    obtain ⟨k,he⟩ := hem x 0 h₀
    have hr := ((mem_pair q δ hd hs _).mp a⁻¹.property).1
    have hw' : a⁻¹.val (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs) :=
      a.val.symm_apply_eq.mpr hw.symm
    have he' : a⁻¹.val (q (shift (A x) (0+D x) k)) = q (shift x 0 h₀) :=
      a.val.symm_apply_eq.mpr he.symm
    by_contra hn
    exact (weyl_chart q hk hu hd hs _ hr hw' he' (by rwa [zero_add])).1 rfl
  intro x z hx hn
  obtain ⟨k,he⟩ := hem x z hx
  have hr := ((mem_pair q δ hd hs _).mp a.property).1
  obtain ⟨hn',he'⟩ := weyl_chart q hk hu hd hs _ hr hw he hn
  obtain ⟨_,h₁⟩ := hem _ _ (admissible_invert hd hs hx hn)
  exact ⟨hn',he' rfl h₁⟩

variable [Finite F]

theorem second_oriented (a : pair q δ hd hs) (ha : a ∈ Subgroup.derivedSeries (pair q δ hd hs) 2)
    (ht : (translations q).map a.val.toMonoidHom = translations q) :
    Oriented q a.val := by
  obtain ⟨hr,hw,htor⟩ := pair_derived q hk δ hd hs a ha
  obtain ⟨A,D,hi,hf,hm,he⟩ := coordinates hu q hk a.val ht hr htor
  exact oriented_of_law hu hd hs q hk a.val ht (chart_law hu q hk hd hs a hw hi hf hm he) he

theorem second_isometric (a : pair q δ hd hs) (ha : a ∈ Subgroup.derivedSeries (pair q δ hd hs) 2)
    (ht : (translations q).map a.val.toMonoidHom = translations q)
    (hc : a.val ∈ fixesCoefficient q) : ∃ g, ActsBy q a.val g := by
  obtain ⟨hr,_,htor⟩ := pair_derived q hk δ hd hs a ha
  obtain ⟨A,D,hi,_,hm,he⟩ := coordinates hu q hk a.val ht hr htor
  have hz (x) : D x = 0 := by
    obtain ⟨z,hx⟩ := exists_admissible hu x
    obtain ⟨k,hk'⟩ := he x z hx
    have hh := hc (q (shift x z hx))
    rw [hk',coefficient_shift hu q hk,coefficient_shift hu q hk,add_eq_left] at hh
    exact hh
  obtain ⟨g,hg,hb⟩ := isometry_of_defect A D hi hm hz
  refine ⟨g,hb,?_⟩
  intro x z h
  obtain ⟨k,hk'⟩ := he x z h
  have h' : Admissible (g x) z := by rw [Admissible,hb]; exact h
  exact ⟨h',hk'.trans (congrArg q (shift_eq_iff.mpr ⟨(hg _).symm,by rw [hz,add_zero]⟩))⟩

end GI.Height.OuterBudget.Unitary
