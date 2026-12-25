module

public import GITheory.Group.Chevalley.String

@[expose] public section

/-!
# The diagonal element as a word in opposite root elements

The word is evaluated on every coordinate. In particular, the
Cartan contribution from the fixed coordinates cancels when two
reflections are composed.
-/

namespace GI.Chevalley

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
  (ℓ : Z →ₗ[F] F) (W : Type*) [AddCommGroup W] [Module F W]

def weyl (c : Fˣ) : Space F Z W ≃ₗ[F] Space F Z W :=
  upper ℓ W c * lower ℓ W (-(c:F)⁻¹) * upper ℓ W c

theorem weyl_apply (c : Fˣ) (x : Space F Z W) :
    weyl ℓ W c x =
      ((((c:F)^2*x.1.1.2,((c:F)⁻¹)^2*x.1.1.1),-x.1.2 - ℓ x.2.1),
        x.2.1,(c:F) • x.2.2.2,(-(c:F)⁻¹) • x.2.2.1) := by
  simp only [weyl,mul_apply_eq_comp,lower_apply,upper_apply,step]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (Prod.ext rfl (Prod.ext ?_ ?_))
  · dsimp; field_simp; ring
  · dsimp; field_simp; ring
  · dsimp; field_simp; ring
  · dsimp
    rw [smul_add,neg_smul,smul_neg,smul_smul,mul_inv_cancel₀ c.ne_zero,one_smul]
    abel
  · dsimp
    rw [neg_smul,smul_add,smul_smul,inv_mul_cancel₀ c.ne_zero,one_smul,neg_smul]
    abel

def torus (c : Fˣ) : Space F Z W ≃ₗ[F] Space F Z W :=
  weyl ℓ W c * weyl ℓ W (-1)

theorem torus_apply (c : Fˣ) (x : Space F Z W) :
    torus ℓ W c x =
      ((((c:F)^2*x.1.1.1,((c:F)⁻¹)^2*x.1.1.2),x.1.2),
        x.2.1,(c:F) • x.2.2.1,(c:F)⁻¹ • x.2.2.2) := by
  simp [torus,mul_apply_eq_comp,weyl_apply]

theorem torus_upper (c : Fˣ) (a : F) :
    torus ℓ W c * upper ℓ W a = upper ℓ W ((c:F)^2 * a) * torus ℓ W c := by
  apply LinearEquiv.ext
  intro x
  simp only [mul_apply_eq_comp,torus_apply,upper_apply,step]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext rfl (Prod.ext ?_ rfl))
  · dsimp; field_simp
  · dsimp; field_simp
  · dsimp
    rw [smul_add,smul_smul,smul_smul]
    congr 2
    field_simp

def root : Root F (Space F Z W ≃ₗ[F] Space F Z W) where
  x := upper ℓ W
  h := torus ℓ W
  add := upper_add ℓ W
  scale := torus_upper ℓ W
  ne := upper_ne ℓ W

end GI.Chevalley
