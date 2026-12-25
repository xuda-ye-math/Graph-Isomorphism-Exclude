module

public import GITheory.Group.Symplectic.Transvection

@[expose] public section

/-!
# Symplectic transvections with all coefficients

The direction and the coefficient are kept separate so that the same
formulas cover fields of characteristic two and both square classes in
odd characteristic.
-/

namespace GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (ℓ : E →ₗ[F] F)

def scaled (v : E × E) (c : F) : Sp ℓ :=
  ⟨shear (c • ℓ) v,by
    intro x y
    change pair ℓ (x + (c * pair ℓ v x) • v) (y + (c * pair ℓ v y) • v) = _
    rw [add_pair,pair_add,pair_smul,smul_pair,pair_add,pair_smul,pair_self,pair_skew ℓ x v]
    ring⟩

theorem scaled_apply (v : E × E) (c : F) (x : E × E) :
    (scaled ℓ v c).val x = x + (c * pair ℓ v x) • v := rfl

@[simp] theorem scaled_zero (v : E × E) : scaled ℓ v 0 = 1 := by
  apply ext
  intro x
  rw [scaled_apply,zero_mul,zero_smul,add_zero]
  rfl

@[simp] theorem scaled_one (v : E × E) : scaled ℓ v 1 = transvection ℓ v := by
  apply ext
  intro x
  rw [scaled_apply,one_mul,transvection_apply]

theorem scaled_add (v : E × E) (c d : F) :
    scaled ℓ v (c+d) = scaled ℓ v c * scaled ℓ v d := by
  apply ext
  intro x
  rw [Symplectic.mul_apply,scaled_apply,scaled_apply,scaled_apply,pair_add,pair_smul,pair_self,mul_zero,
    add_zero,add_mul,add_comm (c * _),add_smul,add_assoc]

theorem scaled_smul (v : E × E) (c d : F) : scaled ℓ (d • v) c = scaled ℓ v (c*d^2) := by
  apply ext
  intro x
  rw [scaled_apply,scaled_apply,smul_pair,smul_smul]
  congr 2
  ring

theorem scaled_inv (v : E × E) (c : F) : (scaled ℓ v c)⁻¹ = scaled ℓ v (-c) := by
  exact inv_eq_of_mul_eq_one_right (by rw [← scaled_add,add_neg_cancel,scaled_zero])

variable {ℓ}

theorem scaled_conjugate (g : Sp ℓ) (v : E × E) (c : F) :
    g * scaled ℓ v c * g⁻¹ = scaled ℓ (g.val v) c := by
  rw [mul_inv_eq_iff_eq_mul]
  apply ext
  intro x
  rw [Symplectic.mul_apply,Symplectic.mul_apply,scaled_apply,scaled_apply,map_add,map_smul,preserve]

end GI.Symplectic
