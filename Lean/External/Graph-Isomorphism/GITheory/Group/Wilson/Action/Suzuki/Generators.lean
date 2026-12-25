module

public import GITheory.Group.Wilson.Action.Suzuki.Blocks

@[expose] public section

/-!
# Translation and diagonal on the Suzuki blocks

The alternating form transforms by the same matrix as the four rows.
This checks the formulas at both zero coordinates of the quotient.
-/

namespace GI.Wilson.ShortCell

open Point Matrix

variable {F : Type*} [Field F] {τ : F ≃+* F}

theorem diagonal {n c : Fˣ} (hc : c.val = τ n.val / n.val)
    (hn : c.val * τ c.val = n.val) :
    Acts (torus τ 1 n) (Suzuki.D τ c) where
  fix x := by
    funext i
    fin_cases i <;> simp [fixed,torus_apply,weight,image_apply]
  row x := by
    rw [Suzuki.D,hn,hc]
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [rows,torus_apply,weight,image_apply] <;> field_simp
  alt x := by
    rw [Suzuki.D,hn,hc,Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [form,torus_apply,weight,image_apply] <;> field_simp

variable [CharP F 2]

set_option maxHeartbeats 800000 in
theorem translation (hτ : Twist τ) (a b : F) :
    Acts (swift hτ a b) (Suzuki.S τ a b) where
  fix _ := rfl
  row x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rows,swift_apply,shortMap,Suzuki.S,Matrix.mul_apply,Fin.sum_univ_four] <;> ring
  alt x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [form,swift_apply,shortMap,Suzuki.S,Matrix.mul_apply,Fin.sum_univ_four] <;>
      ring_nf <;> reduce_mod_char!

end GI.Wilson.ShortCell
