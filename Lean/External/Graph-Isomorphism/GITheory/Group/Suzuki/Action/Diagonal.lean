module

public import GITheory.Group.Suzuki.Action.Translation

@[expose] public section

/-!
# The diagonal and reversal in the Suzuki presentation

The torus acts with weights c and c π(c) on the two translation
coordinates, after reparametrizing its diagonal argument by π.
The reversal inverts the torus.
-/

namespace GI.Suzuki

variable {F : Type*} [Field F] (π : F ≃+* F)

def weyl : group π := ⟨reverse F,Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩

theorem weyl_mul : weyl π * weyl π = 1 :=
  Subtype.ext (Units.ext (T_mul F))

theorem weyl_inv : (weyl π)⁻¹ = weyl π := inv_eq_of_mul_eq_one_right (weyl_mul π)

theorem diagonal_one : diagonal π 1 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change D π 1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

theorem diagonal_mul (c d : Fˣ) : diagonal π c * diagonal π d = diagonal π (c*d) := by
  apply Subtype.ext
  apply Units.ext
  change D π c * D π d = D π (c*d)
  unfold D
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

theorem diagonal_inv (c : Fˣ) : (diagonal π c)⁻¹ = diagonal π c⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [diagonal_mul,mul_inv_cancel,diagonal_one]

theorem diagonal_injective : Function.Injective (diagonal π) := by
  intro c d h
  exact Units.ext (congrArg (fun g : group π => g.val.val 1 1) h)

theorem weyl_diagonal (c : Fˣ) : weyl π * diagonal π c = diagonal π c⁻¹ * weyl π := by
  apply Subtype.ext
  apply Units.ext
  change T F * D π c = D π c⁻¹ * T F
  ext i j
  rw [D,D,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [T,mul_comm]

noncomputable def diagonalHom : Fˣ →* group π :=
  MonoidHom.mk' (diagonal π) (fun a b => (diagonal_mul π a b).symm)

variable {π} (hπ : ∀ x, π (π x) = x^2)

include hπ

theorem shift_diagonal (c : Fˣ) (a b : F) :
    shift π a b * diagonal π c =
      diagonal π c * shift π (π c.val * a) (π c.val * π (π c.val) * b) := by
  apply Subtype.ext
  apply Units.ext
  change S π a b * D π c = D π c * S π (π c.val * a) (π c.val * π (π c.val) * b)
  ext i j
  rw [D,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [S,hπ] <;> field_simp

theorem diagonal_shift (c : Fˣ) (a b : F) :
    diagonal π c * shift π a b =
      shift π (π c⁻¹.val * a) (π c⁻¹.val * π (π c⁻¹.val) * b) * diagonal π c := by
  rw [← mul_inv_eq_iff_eq_mul,diagonal_inv,mul_assoc]
  rw [shift_diagonal hπ,← mul_assoc,diagonal_mul,mul_inv_cancel,diagonal_one,one_mul]

end GI.Suzuki
