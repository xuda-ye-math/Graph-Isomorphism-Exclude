module

public import GITheory.Group.Height.Outer.PSL.Star.Coordinate

@[expose] public section

/-!
# Products inside either star

A product in one column with distinct target coordinates is conjugate
to a single transvection. The same holds for a row. This supplies the
rank-one product condition at every pair of nonzero coefficients.
-/

namespace GI.Height.OuterBudget.Star

open Matrix GI.LinearRoot Projective
open scoped MatrixGroups

variable {F : Type*} [Field F] {n : ℕ} {i j k : Fin (n+3)}

theorem chain (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : F) :
    root hij a * root hjk b = root hik (a*b) * (root hjk b * root hij a) := by
  unfold root
  rw [← map_mul,elementary_relation hij hjk hik,map_mul,map_mul]

theorem root_comm (hij : i ≠ j) (hkl : k ≠ j) (a b : F) :
    Commute (root hij a) (root hkl b) :=
  (root_commute hij hkl hij hkl a b).map _

theorem root_row (hij : i ≠ j) (hik : i ≠ k) (a b : F) :
    Commute (root hij a) (root hik b) :=
  (root_commute hij hik hik hij a b).map _

theorem column_product (hik : i ≠ k) (hjk : j ≠ k) (a b : Fˣ) :
    ∃ g : PSL(n+3,F), ∃ c : F, root hik (a : F) * root hjk (b : F) =
      g * root hjk c * g⁻¹ := by
  by_cases hij : i = j
  · subst j
    exact ⟨1,(a:F)+b,by rw [root_add,one_mul,inv_one,mul_one]⟩
  refine ⟨root hij ((a:F)/b),b,?_⟩
  rw [chain hij hjk hik,div_mul_cancel₀ _ b.ne_zero,← mul_assoc,mul_inv_cancel_right]

theorem row_product (hij : i ≠ j) (hik : i ≠ k) (a b : Fˣ) :
    ∃ g : PSL(n+3,F), ∃ c : F, root hij (a : F) * root hik (b : F) =
      g * root hij c * g⁻¹ := by
  by_cases hjk : j = k
  · subst k
    exact ⟨1,(a:F)+b,by rw [root_add,one_mul,inv_one,mul_one]⟩
  let t := (b : F) / a
  have h : (a : F)*(-t) = -(b : F) := by rw [mul_neg,show t = _ from rfl,mul_div_cancel₀ _ a.ne_zero]
  have hc := chain hij hjk hik (a : F) (-t)
  rw [h] at hc
  refine ⟨root hjk (-t),a,?_⟩
  rw [(root_row hij hik _ _).eq]
  symm
  apply (mul_inv_eq_iff_eq_mul).mpr
  rw [mul_assoc,hc,← mul_assoc,← root_add,add_neg_cancel,root_zero,one_mul]

variable [Finite F]

theorem small_product (e : MulAut PSL(n+3,F)) (x : PSL(n+3,F)) (hij : i ≠ j)
    (hp : ∃ g : PSL(n+3,F), ∃ c : F, x = g * root hij c * g⁻¹) :
    e x = 1 ∨ ∃ q : Ray F (Fin (n+3) → F), q.Rep (e x) := by
  obtain ⟨g,c,rfl⟩ := hp
  by_cases h : c = 0
  · exact Or.inl (by simp [h])
  right
  rw [map_mul,map_mul,map_inv]
  obtain ⟨_,hr⟩ := image e hij (Units.mk0 c h)
  exact hr.conjugate _

end GI.Height.OuterBudget.Star
