module

public import GIReduce.LogSquared.Positions.BlockMotionReassemble

@[expose] public section

/-!
# A left matrix acts on the extracted columns by the transpose on the right
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ) [DecidableEq I]
    [∀ i, NeZero (d i)] (Z : Type) [AddCommGroup Z] [Module (ProductRing K d) Z]

theorem cell_row (a : ProductRing K d) (i : I) (t : Fin (d i)) :
    cell K d i 0 t 1 * a = ∑ u, cell K d i 0 u (a i t u) := by
  funext j
  rw [Finset.sum_apply]
  unfold cell
  rw [← Pi.single_mul_left]
  by_cases he : j = i
  · subst j
    simp_rw [Pi.single_eq_same]
    ext r v
    rw [Matrix.sum_apply,Finset.sum_eq_single v]
    · by_cases h : r = 0
      · subst r
        rw [Matrix.single_mul_apply_same,one_mul,Matrix.single_apply]
        simp
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h,Matrix.single_apply]
        simp [Ne.symm h]
    · intro u _ hu
      simp [hu]
    · simp
  · simp_rw [Pi.single_eq_of_ne he,Finset.sum_const_zero]

theorem pick_action (a : ProductRing K d) (z : Z) (i : I) (t : Fin (d i)) :
    pick K d Z i t (a • z) = ∑ u, a i t u • pick K d Z i u z := by
  apply Subtype.ext
  change cell K d i 0 t 1 • a • z = (corner K d Z i).subtype (∑ u, a i t u • pick K d Z i u z)
  rw [← mul_smul,cell_row,Finset.sum_smul,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  change _ = cell K d i 0 0 (a i t u) • cell K d i 0 u 1 • z
  rw [← mul_smul,cell_mul,mul_one]

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

