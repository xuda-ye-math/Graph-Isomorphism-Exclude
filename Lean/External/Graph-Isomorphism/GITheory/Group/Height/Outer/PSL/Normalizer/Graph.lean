module

public import GITheory.Group.Height.Outer.PSL.Normalizer.Conjugation

@[expose] public section

/-!
# The graph automorphism and its action on conjugations

Inverse transpose is involutive on the special linear group. The
center is characteristic, so it induces the same operation on PSL.
-/

namespace GI.Height.OuterBudget.Projective

open Matrix Matrix.SpecialLinearGroup GI.LinearRoot
open scoped MatrixGroups

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

def graphGL (g : GL ι F) : GL ι F where
  val := (g⁻¹.val)ᵀ
  inv := g.valᵀ
  val_inv := by rw [← transpose_mul,Units.mul_inv,transpose_one]
  inv_val := by rw [← transpose_mul,Units.inv_mul,transpose_one]

theorem graphGL_mul (g h : GL ι F) : graphGL (g*h) = graphGL g * graphGL h := by
  apply Units.ext
  simp only [graphGL,_root_.mul_inv_rev,Units.val_mul,transpose_mul]

theorem graphGL_inv (g : GL ι F) : graphGL g⁻¹ = (graphGL g)⁻¹ := by
  apply Units.ext
  simp [graphGL]

theorem graphGL_twice (g : GL ι F) : graphGL (graphGL g) = g := by
  apply Units.ext
  rfl

def dual (x : SpecialLinearGroup ι F) := SpecialLinearGroup.transpose x⁻¹

theorem dual_toGL (x : SpecialLinearGroup ι F) :
    toGL (dual x) = graphGL (toGL x) := by
  apply Units.ext
  change x⁻¹.valᵀ = ((toGL x)⁻¹.val)ᵀ
  rw [← map_inv,coe_GL_coe_matrix]

theorem dual_twice (x : SpecialLinearGroup ι F) : dual (dual x) = x := by
  apply toGL_injective
  rw [dual_toGL,dual_toGL,graphGL_twice]

def graphSpecial : MulAut (SpecialLinearGroup ι F) where
  toFun := dual
  invFun := dual
  left_inv := dual_twice
  right_inv := dual_twice
  map_mul' x y := by
    apply toGL_injective
    rw [dual_toGL,map_mul,graphGL_mul,map_mul,dual_toGL,dual_toGL]

def graph : MulAut (ProjectiveSpecialLinearGroup ι F) := centralAction graphSpecial

theorem graph_proj (x : SpecialLinearGroup ι F) :
    graph (proj ι F x) = proj ι F (dual x) := rfl

theorem graph_sq :
    (graph : MulAut (ProjectiveSpecialLinearGroup ι F)) * graph = 1 := by
  apply MulEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := proj_surj z
  rw [MulAut.mul_apply,graph_proj,graph_proj,dual_twice]
  rfl

theorem graph_glConj (g : GL ι F) : graph * glConj g = glConj (graphGL g) * graph := by
  apply MulEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := proj_surj z
  rw [MulAut.mul_apply,MulAut.mul_apply,glConj_proj,graph_proj,graph_proj,glConj_proj]
  apply congrArg (proj ι F)
  apply toGL_injective
  rw [dual_toGL,glSpecial_toGL,graphGL_mul,graphGL_mul,graphGL_inv,glSpecial_toGL,dual_toGL]

theorem graph_root {n : ℕ} {i j : Fin (n+3)} (hij : i ≠ j) (a : F) :
    graph (root hij a) = root hij.symm (-a) := by
  rw [root,root,graph_proj]
  apply congrArg (proj _ _)
  apply Subtype.ext
  rw [dual,SpecialLinearGroup.transvection_inv,coe_transpose,transvection_coe,
    transpose_add,transpose_one,transpose_single,transvection_coe]

end GI.Height.OuterBudget.Projective
