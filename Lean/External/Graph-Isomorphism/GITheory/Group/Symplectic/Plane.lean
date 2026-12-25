module

public import GITheory.Group.Semisimple.LinearCover

@[expose] public section

/-!
# The extension plane

For an extension of fields `E / F`, any nonzero linear functional
on `E` turns the determinant on the plane into an alternating form
over `F`. We use the sign convention of `Matrix.J`.
-/

namespace GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (ℓ : E →ₗ[F] F)

def pair (x y : E × E) : F := ℓ (x.2 * y.1 - x.1 * y.2)

theorem pair_skew (x y : E × E) : pair ℓ x y = -pair ℓ y x := by
  unfold pair
  rw [← map_neg]
  congr 1
  ring

@[simp] theorem pair_self (x : E × E) : pair ℓ x x = 0 := by
  simp [pair,mul_comm]

theorem pair_add (x y z : E × E) : pair ℓ x (y+z) = pair ℓ x y + pair ℓ x z := by
  unfold pair
  rw [← map_add]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add]
  ring

theorem add_pair (x y z : E × E) : pair ℓ (x+y) z = pair ℓ x z + pair ℓ y z := by
  rw [pair_skew,pair_add,pair_skew ℓ x,pair_skew ℓ y,neg_add]

theorem pair_smul (x y : E × E) (c : F) : pair ℓ x (c • y) = c * pair ℓ x y := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,mul_smul_comm,← smul_sub,map_smul,smul_eq_mul]

theorem smul_pair (x y : E × E) (c : F) : pair ℓ (c • x) y = c * pair ℓ x y := by
  rw [pair_skew,pair_smul,pair_skew ℓ x,mul_neg]

/-- The group of all linear isometries of the extension-plane form. -/
def Sp : Subgroup ((E × E) ≃ₗ[F] (E × E)) where
  carrier := {g | ∀ x y, pair ℓ (g x) (g y) = pair ℓ x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    exact (hg _ _).trans (hh _ _)
  inv_mem' := by
    intro g hg x y
    change pair ℓ (g.symm x) (g.symm y) = pair ℓ x y
    simpa using (hg (g.symm x) (g.symm y)).symm

variable {ℓ}

theorem preserve (g : Sp ℓ) (x y : E × E) :
    pair ℓ (g.val x) (g.val y) = pair ℓ x y := g.property x y

@[ext] theorem ext {g h : Sp ℓ} (he : ∀ x, g.val x = h.val x) : g = h :=
  Subtype.ext (LinearEquiv.ext he)

theorem mul_apply (g h : Sp ℓ) (x : E × E) : (g*h).val x = g.val (h.val x) := rfl

end GI.Symplectic
