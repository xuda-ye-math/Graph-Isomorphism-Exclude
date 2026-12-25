module

public import GITheory.Group.Height.Outer.PSU.Levi.Motion
public import GITheory.Group.Height.Outer.PSU.Matrix.Shift

@[expose] public section

/-!
# The kernel on the perpendicular quotient

An isotropic vector outside the perpendicular hyperplane determines
a unique normalized affine point. If the normalized middle action is
trivial, the image of the first coordinate vector determines the
entire transformation up to its front scalar.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

noncomputable section

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

theorem form_scale (c : F) (v w : V ι F) :
    form (c • v) (c • w) = star c * c * form v w := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul, smul_B, B_smul]
  ring

theorem chart {v : V ι F} (hv : form v v = 0) (ht : v.1 ≠ 0) :
    ∃ x : ι → F, ∃ z : F, Admissible x z ∧ v = v.1 • ((1,x,z) : V ι F) := by
  let x := v.1⁻¹ • v.2.1
  let z := v.1⁻¹ * v.2.2
  have he : v = v.1 • ((1,x,z) : V ι F) := by
    simp [x, z, ht]
  refine ⟨x,z,?_,he⟩
  rw [he, form_scale] at hv
  have h := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (star_ne_zero.mpr ht) ht)
  simp only [form, star_one, one_mul, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem shift_e (x : ι → F) (z : F) (h : Admissible x z) :
    (shift x z h).val (e ι F) = e ι F := by simp [shift_apply, e]

theorem shift_f (x : ι → F) (z : F) (h : Admissible x z) :
    (shift x z h).val (f ι F) = (1,x,z) := by simp [shift_apply, f]

theorem shift_mem (x : ι → F) (z : F) (h : Admissible x z) :
    shift x z h ∈ parabolic ι F :=
  ⟨1, one_ne_zero, (shift_e x z h).trans (one_smul F _).symm⟩

theorem shift_kernel (x : ι → F) (z : F) (h : Admissible x z) :
    representation ⟨shift x z h, shift_mem x z h⟩ = 1 := by
  apply LinearEquiv.ext
  intro y
  simp [representation_apply, front, shift_apply, f, mid]

theorem mid_formula {g : parabolic ι F} (hg : representation g = 1) {x : ι → F} {z : F}
    (hf : g.val.val (f ι F) = front g.val • ((1,x,z) : V ι F)) (y : ι → F) :
    g.val.val (mid y) = (0, front g.val • y, -(front g.val * B x y)) := by
  have h₁ : (g.val.val (mid y)).1 = 0 := by rw [first g.property]; simp
  have h₂ : (g.val.val (mid y)).2.1 = front g.val • y := scaled_middle hg y
  refine Prod.ext h₁ (Prod.ext h₂ ?_)
  have h := preserve g.val (f ι F) (mid y)
  rw [hf] at h
  simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    h₁, h₂, mul_zero, add_zero, smul_B, B_smul] at h
  simp only [mid, zero_B, add_zero] at h
  rw [mul_left_comm (front g.val) (star (front g.val)), ← mul_add] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left
    (star_ne_zero.mpr (front_ne g.property)))

theorem kernel [Nonempty ι] {g : parabolic ι F} (hg : representation g = 1) :
    ∃ x : ι → F, ∃ z : F, ∃ h : Admissible x z,
      ∀ v, g.val.val v = front g.val • (shift x z h).val v := by
  have hv : form (g.val.val (f ι F)) (g.val.val (f ι F)) = 0 := by
    rw [preserve]
    simp [form]
  obtain ⟨x,z,h,hf⟩ := chart hv (front_ne g.property)
  change g.val.val (f ι F) = front g.val • ((1,x,z) : V ι F) at hf
  refine ⟨x,z,h,?_⟩
  intro v
  have he : g.val.val (e ι F) = front g.val • (shift x z h).val (e ι F) := by
    rw [ray g.property, back_eq_front hg, shift_e]
  have hm (y : ι → F) :
      g.val.val (mid y) = front g.val • (shift x z h).val (mid y) := by
    rw [mid_formula hg hf, shift_apply]
    simp
  have ht : g.val.val (f ι F) = front g.val • (shift x z h).val (f ι F) := by
    rw [shift_f, hf]
  rw [decompose v]
  simp only [map_add, map_smul, he, hm, ht, smul_add, smul_comm (front g.val)]

end
end GI.Height.OuterBudget.Unitary.Levi
