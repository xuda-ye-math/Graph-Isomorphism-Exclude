module

public import GIReduce.LogSquared.Positions.TreeCutCornerAssemble

@[expose] public section

/-!
# Each block recovers its own rows and ignores every other one
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)
variable (s : ∀ i, Pivot (b i)) (i : J)
variable (Y : Type) [AddCommGroup Y] [Module (frameRing b) Y]

variable (m : rowSpace b s Y) (x : cols (b i))

theorem row_off (j : J) (h : i ≠ j) :
    atom b i x (s i).t • joinRow b s j Y m = 0 := by
  rw [joinRow,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [← mul_smul,atom_disjoint b i j h,zero_smul]

theorem row_on :
    atom b i x (s i).t • joinRow b s i Y m = (m i x).val := by
  let u := colBasis b i
  calc
    _ = ((pinSpace b s i Y).subtype) (m i (∑ k, u.repr x k • u k)) := by
      rw [joinRow,Finset.smul_sum,map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_smul,atom_mul,map_smul]
      rfl
    _ = _ := by rw [u.sum_repr]; rfl

theorem rows_join_all [Fintype J] : allRows b s Y (joinAll b s Y m) = m := by
  funext j
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change atom b j v (s j).t • (∑ k, joinRow b s k Y m) = (m j v).val
  rw [Finset.smul_sum,Finset.sum_eq_single j,row_on]
  · exact fun k _ h => row_off b s j Y m v k (Ne.symm h)
  · simp

theorem rows_bijective [Fintype J] : Function.Bijective (allRows b s Y) :=
  ⟨Function.LeftInverse.injective (join_all_rows b s Y),
    fun m => ⟨joinAll b s Y m,rows_join_all b s Y m⟩⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

