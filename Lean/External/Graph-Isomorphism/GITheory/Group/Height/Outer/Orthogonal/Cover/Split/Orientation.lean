module

public import GITheory.Group.Height.Outer.Orthogonal.Cover.Split.Units

@[expose] public section

/-!
# Multiplication in a normalized determinant isometry

The two off-diagonal matrix units generate the matrix algebra. After a
possible transpose their product is carried to the product of their
images. The matrix unit relations then imply multiplicativity.
-/

namespace GI.Height.OuterBudget.Quad.Split

open Matrix

variable {F : Type*} [Field F]

theorem reduce (x y : M F) (hx : x*x = 0) (h : x*y + y*x = 1) : x*y*x = x := by
  have he := congrArg (fun z => z*x) h
  rwa [add_mul,mul_assoc y,hx,mul_zero,add_zero,one_mul] at he

theorem upper_sq : upper F * upper F = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem lower_sq : lower F * lower F = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]

theorem multiplicative (g : M F ≃ₗ[F] M F) (hg : ∀ x, (g x).det = x.det) (h₁ : g 1 = 1)
    (h : g (upper F * lower F) = g (upper F) * g (lower F)) (x y : M F) :
    g (x*y) = g x * g y := by
  have hs := map_complementary g hg h₁
  have hb := map_upper_sq g hg h₁
  have hc := map_lower_sq g hg h₁
  have ht : g (lower F * upper F) = g (lower F) * g (upper F) := by
    have h' := congrArg g (complementary (F := F))
    rw [map_add,h₁,h] at h'
    exact add_left_cancel (h'.trans hs.symm)
  have hleft (u : M F) : g (upper F * u) = g (upper F) * g u := by
    rw [decompose u]
    simp only [mul_add,Matrix.mul_smul,map_add,map_smul,h,ht,← Matrix.mul_assoc,
      upper_sq,hb,zero_mul,map_zero,reduce _ _ upper_sq complementary,reduce _ _ hb hs]
  have hright (u : M F) : g (lower F * u) = g (lower F) * g u := by
    rw [decompose u]
    simp only [mul_add,Matrix.mul_smul,map_add,map_smul,h,ht,← Matrix.mul_assoc,
      lower_sq,hc,zero_mul,map_zero,reduce (lower F) (upper F) lower_sq (by rw [add_comm,complementary]),
      reduce _ _ hc ((add_comm _ _).trans hs)]
  rw [decompose x]
  simp only [add_mul,Matrix.smul_mul,map_add,map_smul,h,ht,Matrix.mul_assoc,hleft,hright]

theorem orientation (g : M F ≃ₗ[F] M F) (hg : ∀ x, (g x).det = x.det) (h₁ : g 1 = 1) :
    (∀ x y, g (x*y) = g x * g y) ∨ (∀ x y, g (x*y) = g y * g x) := by
  rcases product_choice g hg h₁ with h|h
  · exact Or.inl (multiplicative g hg h₁ h)
  let a := g.trans (transposeLinearEquiv _ _ F F)
  have ha (x : M F) : (a x).det = x.det := (det_transpose _).trans (hg x)
  have ha₁ : a 1 = 1 := by change (g 1)ᵀ = 1; rw [h₁,transpose_one]
  have hh : a (upper F * lower F) = a (upper F) * a (lower F) := by
    change (g (upper F * lower F))ᵀ = (g (upper F))ᵀ * (g (lower F))ᵀ
    rw [h,transpose_mul]
  right
  intro x y
  apply transpose_injective
  rw [transpose_mul]
  exact multiplicative a ha ha₁ hh x y

end GI.Height.OuterBudget.Quad.Split
