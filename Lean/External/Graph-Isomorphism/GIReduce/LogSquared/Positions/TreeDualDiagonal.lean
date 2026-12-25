module

public import GIReduce.LogSquared.Positions.TreeDualOuterCost
public import GITheory.Group.Height.Outer.PSL.Quotient
public import GITheory.Group.Height.Outer.Order.Count

@[expose] public section

/-!
# Only one determinant remains in the diagonal kernel for projective linear groups
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open GI.Height.OuterBudget.Projective GI.Simple Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
variable {n : ℕ} {F : Type} [Field F] [Finite F]

theorem kernel_matrix (e : stabilizer n F) (he : e ∈ (fieldMap n F).ker) :
    ∃ g : GL (Fin (n+3)) F, glConj g = e.val := by
  let t := weights e
  let g : GL (Fin (n+3)) F := ⟨Matrix.diagonal (fun i => (t i).val),
    Matrix.diagonal (fun i => (t i)⁻¹.val), by simp [diagonal_mul_diagonal],
    by simp [diagonal_mul_diagonal]⟩
  refine ⟨g,root_ext ?_⟩
  intro i j hij x
  rw [on_root e hij x,scalar_kernel he hij x,weight_ratio e hij]
  unfold GI.Height.OuterBudget.Projective.root
  rw [glConj_proj,diagonal_root (t := t) (g := g) rfl]
  simp only [t,Units.val_inv_eq_inv_val,div_eq_mul_inv]
  ring_nf

omit [Finite F] in
theorem equal_det {g k : GL (Fin (n+3)) F}
    (he : GeneralLinearGroup.det g = GeneralLinearGroup.det k) :
    QuotientGroup.mk' (GI.Simple.inner PSL(n+3,F)) (glConj g) =
      QuotientGroup.mk' (GI.Simple.inner PSL(n+3,F)) (glConj k) := by
  have hx : g * k⁻¹ ∈ (toGL : SL(n+3,F) →* GL (Fin (n+3)) F).range := by
    rw [range_toGL_eq_ker_det,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨x,hx⟩ := hx
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul,← map_inv,← map_mul,← hx,glConj_toGL]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

