module

public import GIReduce.LogSquared.Positions.TreeCutCornerSpace

@[expose] public section

/-!
# Resolving the identity by the basis of each column space
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)

variable (i : J)

def atomInsert : End (b i).E (cols (b i)) →+ frameRing b where
  toFun x := Pi.single i (op x)
  map_zero' := by rw [op_zero,Pi.single_zero]
  map_add' x y := by rw [op_add,Pi.single_add]

def colBasis := Module.finBasis (b i).E (cols (b i))

theorem atom_total : ∑ k, atom b i (colBasis b i k) ((colBasis b i).coord k) =
    Pi.single i (1 : frameEnd (b i)) := by
  let u := colBasis b i
  have h : ∑ k, (u.coord k).smulRight (u k) = 1 := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    exact u.sum_repr v
  exact (map_sum (atomInsert b i) (fun k => (u.coord k).smulRight (u k))
    Finset.univ).symm.trans (congrArg (atomInsert b i) h)

theorem all_atoms [Fintype J] :
    (∑ j, ∑ k, atom b j (colBasis b j k) ((colBasis b j).coord k)) = 1 := by
  simp_rw [atom_total]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j,Pi.single_eq_same]
  · rfl
  · exact fun l _ h => Pi.single_eq_of_ne (Ne.symm h) _
  · simp

end Cut

end Mixed
end GI.LogSquared.Positions
end

