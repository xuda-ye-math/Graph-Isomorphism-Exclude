module

public import GITheory.Group.Height.Outer.PSU.Basic

@[expose] public section

/-!
# A two-point calculation on one unitary pencil

Suppose an additive map is linear over the fixed field and satisfies the
inversion law on the orbit of a nonfixed parameter. The parameters u and
u + 1 already determine the allowed shift. This works in characteristic
two, including a fixed field of order two.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F W : Type*} [Field F] [StarRing F] [AddCommGroup W] [Module F W]

theorem fixed_coordinates {u : F} (hu : star u ≠ u) (c : F) :
    ∃ r s : F, star r = r ∧ star s = s ∧ c = r + s * u := by
  let s := (c - star c) / (u - star u)
  have hs : star s = s := by
    unfold s
    rw [star_div₀,star_sub,star_sub,star_star,star_star,← neg_sub c,← neg_sub u,neg_div_neg_eq]
  refine ⟨c - s*u,s,?_,hs,(sub_add_cancel _ _).symm⟩
  rw [star_sub,star_mul,hs]
  have h : s * (u - star u) = c - star c := div_mul_cancel₀ _ (sub_ne_zero.mpr hu.symm)
  linear_combination h

def FixedLinear (A : W →+ W) : Prop :=
  ∀ (c : F), star c = c → ∀ x, A (c • x) = c • A x

variable {A : W →+ W}

theorem fixed_span (ha : FixedLinear (F := F) A) {x : W} {u : F} (hu : star u ≠ u)
    (h : A (u • x) = u • A x) (c : F) : A (c • x) = c • A x := by
  obtain ⟨r,s,hr,hs,rfl⟩ := fixed_coordinates hu c
  rw [add_smul,mul_smul,map_add,ha r hr,ha s hs,h,add_smul,mul_smul]

theorem twisted_span (ha : FixedLinear (F := F) A) {x : W} {u : F} (hu : star u ≠ u)
    (h : A (u • x) = star u • A x) (c : F) : A (c • x) = star c • A x := by
  obtain ⟨r,s,hr,hs,rfl⟩ := fixed_coordinates hu c
  rw [add_smul,mul_smul,map_add,ha r hr,ha s hs,h,star_add,star_mul,hr,hs,add_smul,mul_smul,smul_comm s (star u)]

theorem invert_norm (ha : FixedLinear (F := F) A) {x : W} {u v : F} (hu : u ≠ 0)
    (h : A (u⁻¹ • x) = v⁻¹ • A x) :
    A (star u • x) = (star u * u / v) • A x := by
  have ht : star (star u * u) = star u * u := by rw [star_mul,star_star,mul_comm]
  calc
    _ = A ((star u * u) • (u⁻¹ • x)) := by rw [smul_smul,mul_inv_cancel_right₀ hu]
    _ = _ := by rw [ha _ ht,h,smul_smul,div_eq_mul_inv]

theorem pencil_shift {u d : F} (h₀ : u + d ≠ 0) (h₁ : u + 1 + d ≠ 0)
    (h : (star u * u / (u+d)) + 1 = (star u + 1) * (u+1) / (u+1+d)) :
    d = 0 ∨ d = star u - u := by
  field_simp at h
  have he : d * (d - (star u - u)) = 0 := by linear_combination h
  exact (mul_eq_zero.mp he).imp_right sub_eq_zero.mp

theorem pencil (ha : FixedLinear (F := F) A) {x : W} (hx : A x ≠ 0) {u d : F}
    (hu : star u ≠ u)
    (h : ∀ t : F, star t = t → u+t+d ≠ 0 ∧
      A ((u+t)⁻¹ • x) = (u+t+d)⁻¹ • A x) :
    (d = 0 ∧ ∀ c : F, A (c • x) = c • A x) ∨
      (d = star u - u ∧ ∀ c : F, A (c • x) = star c • A x) := by
  have hn : u ≠ 0 := by rintro rfl; exact hu (star_zero _)
  have hm : u+1 ≠ 0 := fun h0 =>
    hu (add_right_cancel ((show star u + 1 = 0 by
      simpa only [star_add,star_one,star_zero] using congrArg star h0).trans h0.symm))
  have h₀ := h 0 (star_zero _)
  rw [add_zero] at h₀
  have h₁ := h 1 (star_one _)
  have he := invert_norm ha hn h₀.2
  have he' := invert_norm ha hm h₁.2
  rw [star_add,star_one,add_smul,one_smul,map_add,he] at he'
  have hu' : star (star u) ≠ star u := by rwa [star_star,ne_comm]
  have hs : star u * u / (u+d) + 1 = (star u + 1) * (u+1) / (u+1+d) := by
    apply smul_left_injective F hx
    simpa only [add_smul,one_smul] using he'
  rcases pencil_shift h₀.1 h₁.1 hs with hd|hd
  · rw [hd,add_zero,mul_div_cancel_right₀ _ hn] at he
    exact Or.inl ⟨hd,fixed_span ha hu' he⟩
  rw [hd,add_sub_cancel,mul_comm,mul_div_cancel_right₀ _ (star_ne_zero.mpr hn)] at he
  exact Or.inr ⟨hd,twisted_span ha hu' (by rwa [star_star])⟩

end GI.Height.OuterBudget.Unitary
