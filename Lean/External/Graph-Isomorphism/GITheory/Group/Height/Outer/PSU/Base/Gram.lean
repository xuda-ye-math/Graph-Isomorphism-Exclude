module

public import GITheory.Group.Height.Outer.PSU.Base.Norm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A skew alternating matrix in two unitary coordinates

The columns of the basis matrix are (1,a) and (z,a star z), where a
has norm minus one. Their Gram matrix is a nonzero scalar times the
standard alternating matrix. The construction works in characteristic
two without any division by two.
-/

namespace GI.Height.OuterBudget.Unitary.RankOne

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F] [StarRing F] {a z : F}

def plane (a z : F) : Matrix (Fin 2) (Fin 2) F := !![1,z;a,a * star z]

def gram (z : F) : Matrix (Fin 2) (Fin 2) F := !![0,z - star z;star z - z,0]

theorem plane_det (a z : F) : (plane a z).det = a * (star z - z) := by
  simp [plane,det_fin_two]
  ring

def basis (hz : star z ≠ z) (ha : star a * a = -1) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (plane a z) (by
    rw [plane_det]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hz)
    intro he
    rw [he,mul_zero] at ha
    exact neg_ne_zero.mpr one_ne_zero ha.symm)

theorem basis_gram (hz : star z ≠ z) (ha : star a * a = -1) :
    star (basis hz ha).val * (basis hz ha).val = gram z := by
  change star (plane a z) * plane a z = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,plane,Matrix.mul_apply,Fin.sum_univ_two,star_mul] <;>
    first | linear_combination ha
          | linear_combination star z * ha
          | linear_combination z * ha
          | linear_combination z * star z * ha

theorem alternating (z : F) (g : SL(2,F)) : g.valᵀ * gram z * g.val = gram z := by
  have he (M : Matrix (Fin 2) (Fin 2) F) : Mᵀ * gram z * M = M.det • gram z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram,Matrix.mul_apply,Fin.sum_univ_two,det_fin_two] <;> ring
  rw [he,g.property,one_smul]

end GI.Height.OuterBudget.Unitary.RankOne
