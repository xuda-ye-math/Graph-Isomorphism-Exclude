module

public import GITheory.Group.Height.Outer.PSL2.Normalize.Centralizer

@[expose] public section

/-!
# Reducing the second column

A conjugate of the lower root group either lies in the upper root group
or can be sent to the lower one by an upper transvection. The two cases
are distinguished by the bottom entry of the second column of a lift.
-/

namespace GI.Height.OuterBudget.RankTwo.Normalize

open Matrix Matrix.SpecialLinearGroup GI.LinearRoot
open scoped MatrixGroups

variable {F : Type*} [Field F]

theorem columnIndices : (0 : Fin 2) ≠ 1 := by decide

local notation "π" => proj (Fin 2) F
local notation "U" => SpecialLinearGroup.transvection columnIndices
local notation "L" => SpecialLinearGroup.transvection columnIndices.symm

theorem reduce_upper (g : SL(2,F)) (hd : g.val 1 1 = 0) (x : F) :
    ∃ y : F, g * L x = U y * g := by
  have hc : g.val 1 0 ≠ 0 := by
    intro h
    have he := g.property
    rw [det_fin_two] at he
    simp [hd,h] at he
  refine ⟨g.val 0 1 * x / g.val 1 0,?_⟩
  apply Subtype.ext
  rw [coe_mul,coe_mul,transvection_coe,transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hd,div_mul_cancel₀ _ hc]

theorem reduce_lower (g : SL(2,F)) (hb : g.val 0 1 = 0) (x : F) :
    ∃ y : F, g * L x = L y * g := by
  have ha : g.val 0 0 ≠ 0 := by
    intro h
    have he := g.property
    rw [det_fin_two] at he
    simp [hb,h] at he
  refine ⟨g.val 1 1 * x / g.val 0 0,?_⟩
  apply Subtype.ext
  rw [coe_mul,coe_mul,transvection_coe,transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hb,div_mul_cancel₀ _ ha,add_comm]

theorem column (g : PSL(2,F)) :
    (∀ x : F, ∃ y : F, MulAut.conj g (lower x) = upper y) ∨
    (∃ a : F, ∀ x : F, ∃ y : F, MulAut.conj (upper a * g) (lower x) = lower y) := by
  obtain ⟨z,rfl⟩ := proj_surj g
  by_cases hd : z.val 1 1 = 0
  · left
    intro x
    obtain ⟨y,hy⟩ := reduce_upper z hd x
    refine ⟨y,?_⟩
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
    exact (map_mul π _ _).symm.trans ((congrArg π hy).trans (map_mul π _ _))
  right
  let a : F := -(z.val 0 1 / z.val 1 1)
  have hb : (U a * z).val 0 1 = 0 := by
    simp [coe_mul,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,a,div_mul_cancel₀ _ hd]
  refine ⟨a,fun x => ?_⟩
  obtain ⟨y,hy⟩ := reduce_lower _ hb x
  refine ⟨y,?_⟩
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,upper,← map_mul]
  exact (map_mul π _ _).symm.trans ((congrArg π hy).trans (map_mul π _ _))

end GI.Height.OuterBudget.RankTwo.Normalize
