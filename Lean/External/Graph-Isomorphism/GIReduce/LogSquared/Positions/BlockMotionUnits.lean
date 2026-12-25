module

public import GIReduce.LogSquared.Positions.BlockMotionTwisted

@[expose] public section

/-!
# Matrix units of all simple factors and their joint identity
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ) [DecidableEq I]

def cell (i : I) (r t : Fin (d i)) (a : K i) : ProductRing K d :=
  Pi.single i (Matrix.single r t a)

theorem cell_add (i : I) (r t : Fin (d i)) (a b : K i) :
    cell K d i r t (a+b) = cell K d i r t a + cell K d i r t b := by
  rw [cell,Matrix.single_add,Pi.single_add]
  rfl

theorem cell_mul (i : I) (r t u : Fin (d i)) (a b : K i) :
    cell K d i r t a * cell K d i t u b = cell K d i r u (a*b) := by
  unfold cell
  rw [← Pi.single_mul,Matrix.single_mul_single_same]

theorem cell_zero (i : I) (r t u v : Fin (d i)) (a b : K i) (hne : t ≠ u) :
    cell K d i r t a * cell K d i u v b = 0 := by
  unfold cell
  rw [← Pi.single_mul,Matrix.single_mul_single_of_ne a r t u hne,Pi.single_zero]

theorem cell_off (i j : I) (h : i ≠ j) (r t : Fin (d i)) (u v : Fin (d j))
    (a : K i) (b : K j) : cell K d i r t a * cell K d j u v b = 0 := by
  unfold cell
  rw [← Pi.single_mul_left,Pi.single_eq_of_ne h,mul_zero,Pi.single_zero]

theorem total [Fintype I] : (∑ i, ∑ t, cell K d i t t 1) = 1 := by
  let insert (i : I) : Matrix (Fin (d i)) (Fin (d i)) (K i) →+ ProductRing K d :=
    { toFun := fun x => Pi.single i x
      map_zero' := by rw [Pi.single_zero]
      map_add' := by intros; rw [Pi.single_add] }
  have hi (i : I) : ∑ t, cell K d i t t 1 = Pi.single i 1 :=
    (map_sum (insert i) (fun t => Matrix.single t t 1) Finset.univ).symm.trans
      (congrArg (insert i) Matrix.sum_single_one)
  simp_rw [hi]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
  · rfl
  · exact fun _ _ h => Pi.single_eq_of_ne (Ne.symm h) _
  · simp

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

