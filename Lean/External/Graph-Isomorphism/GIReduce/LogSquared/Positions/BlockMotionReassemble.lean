module

public import GIReduce.LogSquared.Positions.BlockMotionCorner

@[expose] public section

/-!
# Reconstruction of a module element from its columns
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ) [DecidableEq I]
    [∀ i, NeZero (d i)] (Z : Type) [AddCommGroup Z] [Module (ProductRing K d) Z]
    [Fintype I]

def pack (x : Columns K d Z) := ∑ i, ∑ t, cell K d i t 0 1 • (x i t).val

theorem pack_unpack (z : Z) : pack K d Z (unpack K d Z z) = z := by
  change (∑ i, ∑ t, cell K d i t 0 1 • cell K d i 0 t 1 • z) = z
  simp_rw [← mul_smul,cell_mul,one_mul,← Finset.sum_smul]
  rw [total,one_smul]

theorem unpack_pack (x : Columns K d Z) : unpack K d Z (pack K d Z x) = x := by
  funext i t
  apply Subtype.ext
  change cell K d i 0 t 1 • (∑ j, ∑ u, cell K d j u 0 1 • (x j u).val) = _
  rw [Finset.smul_sum,Finset.sum_eq_single i]
  · rw [Finset.smul_sum,Finset.sum_eq_single t]
    · rw [← mul_smul,cell_mul,one_mul]
      exact (x i t).property
    · intro u _ h
      rw [← mul_smul,cell_zero K d i 0 t u 0 _ _ (Ne.symm h),zero_smul]
    · simp
  · intro j _ h
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun u _ => by
      rw [← mul_smul,cell_off K d i j (Ne.symm h),zero_smul]
  · simp

theorem unpack_bijective : Function.Bijective (unpack K d Z) :=
  ⟨Function.LeftInverse.injective (pack_unpack K d Z),
    Function.RightInverse.surjective (unpack_pack K d Z)⟩

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

