module

public import GITheory.Group.Height.Outer.PSU.Field.Pencil
public import GITheory.Group.Height.Outer.PSU.Matrix.Shift

@[expose] public section

/-!
# Restriction of an affine chart action to individual pencils

The coefficient map on a transvection fiber is a translation by D(x).
For a nonisotropic x, Weyl inversion at two points of that fiber fixes
its type. The action is linear on the line through x with zero shift,
or conjugate-linear with shift equal to the Hermitian norm.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

structure ChartLaw (δ : F) (A : (ι → F) →+ (ι → F)) (D : (ι → F) → F) : Prop where
  injective : Function.Injective A
  fixed : FixedLinear (F := F) A
  defect : ∀ x y, D (x+y) = D x + D y + B x y - B (A x) (A y)
  isotropic : ∀ x, B x x = 0 → D x = 0
  inversion : ∀ x z, Admissible x z → z ≠ 0 →
    z + D x ≠ 0 ∧ A ((δ/z) • x) = (δ/(z + D x)) • A x

variable {δ u : F} {A : (ι → F) →+ (ι → F)} {D : (ι → F) → F}

theorem parameter_eq {x : ι → F} {z : F} (h : Admissible x z) (hs : star δ = -δ) :
    star (z/δ) - z/δ = B x x / δ := by
  rw [star_div₀,hs,div_neg_eq_neg_div,h.diagonal,neg_div,add_div]
  abel

theorem ChartLaw.restrict (h : ChartLaw δ A D) (hd : δ ≠ 0) (hs : star δ = -δ)
    {x : ι → F} {z : F} (hz : Admissible x z) (hx : B x x ≠ 0)
    (t : F) (ht : star t = t) :
    z/δ+t+D x/δ ≠ 0 ∧ A ((z/δ+t)⁻¹ • x) = (z/δ+t+D x/δ)⁻¹ • A x := by
  have ht' : Admissible x (z+t*δ) := by
    rw [Admissible,star_add,star_mul,ht,hs,neg_mul,mul_comm δ]
    change z + star z = -B x x at hz
    linear_combination hz
  have hn : z+t*δ ≠ 0 := by
    intro he
    exact hx (by rw [ht'.diagonal,he,star_zero,zero_add,neg_zero])
  have he : z/δ+t = (z+t*δ)/δ := by rw [add_div,mul_div_cancel_right₀ _ hd]
  rw [he,← add_div,inv_div,inv_div]
  obtain ⟨ha,hb⟩ := h.inversion x _ ht' hn
  exact ⟨div_ne_zero ha hd,hb⟩

theorem ChartLaw.dichotomy (h : ChartLaw δ A D) (hd : δ ≠ 0) (hs : star δ = -δ)
    (hu : star u ≠ u) {x : ι → F} (hx : B x x ≠ 0) :
    (D x = 0 ∧ ∀ c : F, A (c • x) = c • A x) ∨
    (D x = B x x ∧ ∀ c : F, A (c • x) = star c • A x) := by
  obtain ⟨z,hz⟩ := exists_admissible hu x
  have hn : star (z/δ) ≠ z/δ := by
    rw [← sub_ne_zero,parameter_eq hz hs]
    exact div_ne_zero hx hd
  have ha : A x ≠ 0 := (map_ne_zero_iff _ h.injective).mpr (by
    rintro rfl
    exact hx (zero_B _))
  rcases pencil h.fixed ha hn (h.restrict hd hs hz hx) with ⟨he,hc⟩|⟨he,hc⟩
  · exact Or.inl ⟨(div_eq_zero_iff.mp he).resolve_right hd,hc⟩
  rw [parameter_eq hz hs] at he
  exact Or.inr ⟨(div_left_inj₀ hd).mp he,hc⟩

end GI.Height.OuterBudget.Unitary
