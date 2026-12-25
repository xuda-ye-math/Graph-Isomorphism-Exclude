module

public import GITheory.Group.Ree.Center

@[expose] public section

/-!
# All scalar conjugations on the small Ree center

The torus is parametrized by nonzero field elements as in
[Bäärnhielm, §3, equation (3.4)](https://arxiv.org/pdf/1206.0411#page=4).
The conjugation calculation only uses multiplicativity of the twist.
-/

namespace GI.Ree

open Matrix
variable {F : Type*} [Field F] (π : F ≃+* F)

def weights (c : Fˣ) : Fin 7 → F :=
  ![π c.val,c.val / π c.val,(π c.val)^2 / c.val,1,
    c.val / (π c.val)^2,π c.val / c.val,(π c.val)⁻¹]

def D (c : Fˣ) : Mat F := Matrix.diagonal (weights π c)

theorem D_unit (c : Fˣ) : IsUnit (D π c) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [D,det_diagonal,Fin.prod_univ_seven]
  simp [weights]

noncomputable def torus (c : Fˣ) : (Mat F)ˣ := (D_unit π c).unit

private theorem left (c : Fˣ) (i j : Fin 7) (a : F) :
    D π c * single i j a = single i j (weights π c i * a) := by
  ext k l
  rw [D,diagonal_mul,single_apply,single_apply]
  split
  · rename_i h
    rw [h.1]
  · rw [mul_zero]

private theorem right (c : Fˣ) (i j : Fin 7) (a : F) :
    single i j a * D π c = single i j (a * weights π c j) := by
  ext k l
  rw [D,mul_diagonal,single_apply,single_apply]
  split
  · rename_i h
    rw [h.2]
  · rw [zero_mul]

theorem scale (c : Fˣ) (x : F) : D π c * gamma π x = gamma π (c.val*x) * D π c := by
  rw [gamma,gamma,mul_add,add_mul,mul_one,one_mul]
  simp only [perturb,mul_add,add_mul,left,right,map_mul]
  simp [weights]
  repeat' first | rfl | apply congrArg₂ (· + ·) | apply congrArg (Matrix.single _ _)
  all_goals field_simp

end GI.Ree
