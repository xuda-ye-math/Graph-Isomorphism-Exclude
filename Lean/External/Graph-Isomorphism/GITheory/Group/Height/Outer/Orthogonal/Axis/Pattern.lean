module

public import GITheory.Group.Height.Outer.Orthogonal.Form

@[expose] public section

/-!
# Recovering lines at infinity from the affine chart

For a boundary vector `((a,0),x)`, nonopposition to an affine
parameter `z` means `a + polar R x z = 0`. A nonempty affine
hyperplane determines this functional up to a nonzero scalar.
The empty hyperplane singles out the first axis.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z} (hr : Regular R)

include hr in
private theorem unit_pair {x : Z} (hx : x ≠ 0) : ∃ y : Z, polar R x y = 1 := by
  obtain ⟨y,hy⟩ : ∃ y, polar R x y ≠ 0 := by
    by_contra! h
    exact hx (hr.nondeg.1 x h)
  exact ⟨(polar R x y)⁻¹ • y,by rw [polar_smul_right,smul_eq_mul,inv_mul_cancel₀ hy]⟩

include hr in
private theorem coefficients_proportional {x y : Z} {a b : F} (hy : y ≠ 0)
    (he : ∀ z : Z, b + polar R y z = 0 → a + polar R x z = 0) :
    ∃ c : F, a = c*b ∧ x = c • y := by
  obtain ⟨u,hu⟩ := unit_pair hr hy
  let c := polar R x u
  have eq (z : Z) : a + polar R x z = c*(b + polar R y z) := by
    have h := he (z - (b + polar R y z) • u) (by
      rw [polar_sub_right,polar_smul_right,hu,smul_eq_mul,mul_one]
      ring)
    rw [polar_sub_right,polar_smul_right,smul_eq_mul,← add_sub_assoc,sub_eq_zero] at h
    exact h.trans (mul_comm _ _)
  have ha : a = c*b := by simpa using eq 0
  refine ⟨c,ha,sub_eq_zero.mp (hr.nondeg.1 (x - c • y) ?_)⟩
  intro z
  rw [polarBilin_apply_apply,polar_sub_left,polar_smul_left,smul_eq_mul]
  linear_combination eq z - ha

include hr in
theorem boundary_proportional (v w : Model F Z) (hv : v ≠ 0) (hw : w ≠ 0)
    (hv' : v.1.2 = 0) (hw' : w.1.2 = 0)
    (he : ∀ z, polar (modelQ R) v (point R z) = 0 ↔ polar (modelQ R) w (point R z) = 0) :
    ∃ c : F, c ≠ 0 ∧ v = c • w := by
  have hp (z : Z) : v.1.1 + polar R v.2 z = 0 ↔ w.1.1 + polar R w.2 z = 0 := by
    simpa only [modelQ_polar,point,hv',hw',mul_one,zero_mul,add_zero] using he z
  obtain ⟨c,ha,hx⟩ : ∃ c : F, v.1.1 = c*w.1.1 ∧ v.2 = c • w.2 := by
    by_cases hy : w.2 = 0
    · have hb : w.1.1 ≠ 0 := fun h => hw (Prod.ext (Prod.ext h hw') hy)
      have hz : v.2 = 0 := by
        by_contra hn
        obtain ⟨u,hu⟩ := unit_pair hr hn
        have h := (hp ((-v.1.1) • u)).mp (by simp [polar_smul_right,hu])
        exact hb (by simpa [hy] using h)
      exact ⟨v.1.1/w.1.1,(div_mul_cancel₀ _ hb).symm,by rw [hz,hy,smul_zero]⟩
    exact coefficients_proportional hr hy fun z => (hp z).mpr
  have h : v = c • w :=
    Prod.ext (Prod.ext ha (by simp [hv',hw'])) hx
  exact ⟨c,fun hz => hv (h.trans (by rw [hz,zero_smul])),h⟩

end GI.Height.OuterBudget.Quad
