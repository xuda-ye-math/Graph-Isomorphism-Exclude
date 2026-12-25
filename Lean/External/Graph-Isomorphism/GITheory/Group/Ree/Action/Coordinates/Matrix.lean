module

public import GITheory.Group.Ree.Action.Basic

@[expose] public section

/-!
# Coordinates for the upper unipotent elements of the small Ree group

The first three off-diagonal entries of the first row recover the
three parameters, even without the twist relation.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] (π : F ≃+* F)

private theorem alpha_beta (x y : F) :
    alpha π x * beta π y =
      !![1,π x,-π y,π x*π y,-(π x)^3*x-y,-(π x)^3*x^2-π x*(π y)^2,
          (π x)^4*x^2-(π x)^3*x*π y-π y*y;
         0,1,x,π x*x+π y,-(π x)^2*x,π x*x*π y-(π y)^2,
          -(π x)^3*x^2-(π x)^2*x*π y+x*y;
         0,0,1,π x,-(π x)^2,π x*π y,(π x)^3*x-(π x)^2*π y+y;
         0,0,0,1,π x,π y,π x*π y;
         0,0,0,0,1,-x,π x*x+π y;
         0,0,0,0,0,1,-π x;
         0,0,0,0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alpha,beta,Matrix.mul_apply,Fin.sum_univ_seven] <;> ring

variable [CharP F 3]

/-- The ordered product of the three root factors. -/
noncomputable def shift (x y z : F) : group π :=
  ⟨(alpha_unit π x).unit * (beta_unit π y).unit * center π z,
    (group π).mul_mem ((group π).mul_mem
      (Subgroup.subset_closure (Or.inl ⟨x,rfl⟩))
      (Subgroup.subset_closure (Or.inr (Or.inl ⟨y,rfl⟩)))) (root π z).property⟩

theorem shift_val (x y z : F) :
    (shift π x y z).val.val = alpha π x * beta π y * gamma π z := rfl

theorem shift_matrix (x y z : F) :
    (shift π x y z).val.val =
      !![1,π x,-π y,π x*π y-π z,-(π x)^3*x-y-π x*π z,
          -(π x)^3*x^2-π x*(π y)^2-z-π y*π z,
          (π x)^4*x^2-(π x)^3*x*π y-π y*y+π x*z-π x*π y*π z-(π z)^2;
         0,1,x,π x*x+π y,-(π x)^2*x-π z,π x*x*π y-(π y)^2+x*π z,
          -(π x)^3*x^2-(π x)^2*x*π y+x*y+z-(π x*x+π y)*π z;
         0,0,1,π x,-(π x)^2,π x*π y+π z,(π x)^3*x-(π x)^2*π y+y-π x*π z;
         0,0,0,1,π x,π y,π x*π y-π z;
         0,0,0,0,1,-x,π x*x+π y;
         0,0,0,0,0,1,-π x;
         0,0,0,0,0,0,1] := by
  rw [shift_val, alpha_beta]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma,perturb,single_apply,Matrix.mul_apply,Fin.sum_univ_seven] <;> ring

theorem shift_injective {x y z a b c : F} (he : shift π x y z = shift π a b c) :
    x = a ∧ y = b ∧ z = c := by
  have e := congrArg (fun g : group π => g.val.val) he
  change (shift π x y z).val.val = (shift π a b c).val.val at e
  rw [shift_matrix,shift_matrix] at e
  have h₁ := congrArg (fun M : Mat F => M 0 1) e
  have h₂ := congrArg (fun M : Mat F => M 0 2) e
  have h₃ := congrArg (fun M : Mat F => M 0 3) e
  change π x = π a at h₁
  change -π y = -π b at h₂
  change π x*π y-π z = π a*π b-π c at h₃
  have hx := π.injective h₁
  have hy := π.injective (neg_injective h₂)
  rw [hx,hy] at h₃
  exact ⟨hx,hy,π.injective (by simpa using h₃)⟩

theorem shift_zero : shift π 0 0 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (shift π 0 0 0).val.val = 1
  rw [shift_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end GI.Ree
