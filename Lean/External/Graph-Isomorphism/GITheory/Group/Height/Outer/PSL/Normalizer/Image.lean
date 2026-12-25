module

public import GITheory.Group.Height.Outer.PSL.Normalizer.Conjugation

@[expose] public section

/-!
# Diagonal representatives for general linear conjugations

Removing a single diagonal entry of the prescribed determinant leaves a
special linear matrix. Diagonal conjugation preserves each root group.
-/

namespace GI.Height.OuterBudget.Projective

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

theorem diagonal_det [Nonempty ι] (r : Fˣ) :
    ∃ (g : GL ι F) (t : ι → Fˣ), g.val = Matrix.diagonal (fun i => (t i).val) ∧
      GeneralLinearGroup.det g = r := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let t (j : ι) := if j = i then r else 1
  let g : GL ι F := ⟨Matrix.diagonal (fun j => (t j).val), Matrix.diagonal (fun j => (t j)⁻¹.val), by
    simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
  refine ⟨g,t,rfl,Units.ext ?_⟩
  simp [g,t,GeneralLinearGroup.det,apply_ite Units.val]

theorem diagonal_root {g : GL ι F} {t : ι → Fˣ}
    (h : g.val = Matrix.diagonal (fun i => (t i).val)) {i j : ι} (hij : i ≠ j) (a : F) :
    glSpecial g (SpecialLinearGroup.transvection hij a) =
      SpecialLinearGroup.transvection hij ((t i : F) * a * (t j)⁻¹.val) := by
  apply toGL_injective
  rw [glSpecial_toGL,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp only [Units.val_mul,coe_GL_coe_matrix,transvection_coe,h,mul_add,add_mul,
    mul_one,one_mul]
  congr 1
  ext k l
  rw [diagonal_mul,mul_diagonal]
  by_cases hk : i = k
  · subst k
    by_cases hl : j = l
    · subst l
      simp [mul_assoc]
    · simp [hl]
  · simp [hk]

variable {n : ℕ}

theorem glConj_factor (g : GL (Fin (n+3)) F) :
    ∃ (x : PSL(n+3,F)) (e : MulAut PSL(n+3,F)), Preserves e ∧ glConj g = MulAut.conj x * e := by
  obtain ⟨D,t,hd,he⟩ := diagonal_det (ι := Fin (n+3)) (GeneralLinearGroup.det g)
  have hx : g * D⁻¹ ∈ (toGL : SL(n+3,F) →* GL (Fin (n+3)) F).range := by
    rw [range_toGL_eq_ker_det,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨x,hx⟩ := hx
  refine ⟨LinearRoot.proj _ _ x,glConj D,?_,?_⟩
  · intro i j hij a
    refine ⟨(t i : F) * a * (t j)⁻¹.val,?_⟩
    rw [root,root,glConj_proj,diagonal_root hd]
  · rw [← glConj_toGL,hx,← map_mul,inv_mul_cancel_right]

end GI.Height.OuterBudget.Projective
