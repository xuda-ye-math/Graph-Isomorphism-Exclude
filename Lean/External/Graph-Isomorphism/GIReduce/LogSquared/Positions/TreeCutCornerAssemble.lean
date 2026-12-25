module

public import GIReduce.LogSquared.Positions.TreeCutCornerBasis

@[expose] public section

/-!
# Reassemble a module element from the rows of its matrix blocks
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

abbrev rowSpace := ∀ j, cols (b j) →ₗ[(b j).E] pinSpace b s j Y

def allRows : Y →+ rowSpace b s Y where
  toFun y j := columnRow b s j Y y
  map_zero' := by
    funext j
    apply LinearMap.ext
    exact fun x => Subtype.ext (smul_zero (atom b j x (s j).t))
  map_add' y z := by
    funext j
    apply LinearMap.ext
    exact fun x => Subtype.ext (smul_add (atom b j x (s j).t) y z)

theorem row_mul (a : frameRing b) (y : Y) (x : cols (b i)) :
    allRows b s Y (a • y) i x = allRows b s Y y i ((a i).unop x) := by
  apply Subtype.ext
  change atom b i x (s i).t • a • y = atom b i ((a i).unop x) (s i).t • y
  rw [← mul_smul,atom_right]

def joinRow (m : rowSpace b s Y) :=
  ∑ k, atom b i (s i).z ((colBasis b i).coord k) • (m i (colBasis b i k)).val

def joinAll [Fintype J] (m : rowSpace b s Y) := ∑ j, joinRow b s j Y m

theorem join_all_rows [Fintype J] (y : Y) : joinAll b s Y (allRows b s Y y) = y := by
  calc
    _ = (∑ j, ∑ k, atom b j (colBasis b j k) ((colBasis b j).coord k)) • y := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k _
      change atom b j (s j).z ((colBasis b j).coord k) •
        atom b j (colBasis b j k) (s j).t • y = _
      rw [← mul_smul,atom_mul,(s j).pair,one_smul]
    _ = y := by rw [all_atoms,one_smul]

end Cut

end Mixed
end GI.LogSquared.Positions
end

