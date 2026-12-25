module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Tail

@[expose] public section

/-!
# Actions of ordered and reversed hyperbolic pairs

An ordered stabilizer induces a similarity on translation parameters.
Interchanging the axes gives an inverse quadratic factor in the
affine chart at every nonsingular parameter.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal Subgroup Levi

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)

theorem axis_action [Finite F] (g : Omega R)
    (hl : ∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • left F Z)
    (hb : ∃ d : F, d ≠ 0 ∧ g.val (right F Z) = d • right F Z) :
    ∃ A : Z ≃ₗ[F] Z, (∃ t : F, t ≠ 0 ∧ ∀ x, R (A x) = t^2 * R x) ∧
      ∀ x, g * shift hr x * g⁻¹ = shift hr (A x) := by
  have hn := Recognize.axis_normalizes hr ((mem_axis g).mpr hl)
  obtain ⟨c,hc,h₁⟩ := hl
  obtain ⟨d,hd,h₂⟩ := hb
  have he : (g.val (left F Z)).2 = 0 := by rw [h₁]; simp [left]
  have hf : (g.val (right F Z)).2 = 0 := by rw [h₂]; simp [right]
  obtain ⟨A,hA⟩ := scaled_layer g he hf (inv_ne_zero hd)
  refine ⟨A,⟨d⁻¹,inv_ne_zero hd,fun x => ?_⟩,fun x => ?_⟩
  · rw [hA,QuadraticMap.map_smul,layer_preserve hc h₁,smul_eq_mul,pow_two]
  have hu : shift hr x ∈ H hr := (mem_H hr _).mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (mem_H hr _).mp ((mem_normalizer_iff.mp hn _).mp hu)
  have hv := congrArg (fun k : Omega R => k.val (right F Z)) (eq_mul_inv_iff_mul_eq.mp hy)
  simp only [mul_apply,h₂,map_smul,shift_right] at hv
  have ht := congrArg Prod.snd hv
  rw [end_layer g he hf] at ht
  have hy' : A x = y := by
    rw [hA]
    exact (inv_smul_eq_iff₀ hd).mpr ht.symm
  rw [hy']
  exact hy.symm

theorem axis_inversion (_hr : Regular R) (g : Omega R)
    (hl : ∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • right F Z)
    (hb : ∃ d : F, d ≠ 0 ∧ g.val (right F Z) = d • left F Z) :
    ∃ A : Z ≃ₗ[F] Z, ∀ x : Z, R x ≠ 0 → ∃ a : F, a ≠ 0 ∧
      g.val (point R x) = a • point R ((R x)⁻¹ • A x) := by
  obtain ⟨c,hc,h₁⟩ := hl
  obtain ⟨d,_,h₂⟩ := hb
  have he : (g.val (left F Z)).2 = 0 := by simp [h₁, right]
  have hf : (g.val (right F Z)).2 = 0 := by simp [h₂, left]
  obtain ⟨A,hA⟩ := scaled_layer g he hf (inv_ne_zero (neg_ne_zero.mpr hc))
  refine ⟨A,fun x hx => ⟨-c * R x, mul_ne_zero (neg_ne_zero.mpr hc) hx,?_⟩⟩
  apply normalized_point (mul_ne_zero (neg_ne_zero.mpr hc) hx)
  · rw [preserve,form_point]
  · have h := Recognize.polar_preserve g (right F Z) (point R x)
    rw [h₂,QuadraticMap.polar_smul_left,Recognize.left_pair] at h
    have hu := Recognize.polar_preserve g (left F Z) (right F Z)
    rw [h₁,h₂,QuadraticMap.polar_smul_left,QuadraticMap.polar_smul_right] at hu
    simp [modelQ_polar,point,right,left] at hu h
    apply mul_left_cancel₀ (right_ne_zero_of_mul_eq_one hu)
    rw [point,h]
    linear_combination R x * hu
  rw [end_layer g he hf, hA, smul_smul, smul_smul, mul_assoc (-c) (R x),
    mul_inv_cancel₀ hx, mul_one, mul_inv_cancel₀ (neg_ne_zero.mpr hc), one_smul]
  rfl

end GI.Height.OuterBudget.Quad
