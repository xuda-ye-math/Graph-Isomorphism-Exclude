module

public import GIReduce.LogSquared.Positions.BlockFiltration

@[expose] public section

/-!
# Charging the actual sequence of radical layers, including early exits
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module
variable (A V : Type) [Ring A] [AddCommGroup V] [Module A V]
variable (k : Type) [Field k] [Algebra k A] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V]

variable {F E : Type} [Field F] [Group E] {N : Subgroup E} [N.Normal]
    {n : ℕ} (d : Fin n → Grade F N) (hd : ∀ j, (d j).dim = gradeDim A V k j.val)

include hd in
theorem consumed :
    ((List.ofFn d).map Grade.dim).sum + depthDim A V k n = finrank k V := by
  rw [List.map_ofFn,List.sum_ofFn]
  have he : (∑ j, Grade.dim (d j)) = ∑ j : Fin n, gradeDim A V k j.val :=
    Finset.sum_congr rfl (fun i _ => hd i)
  simp only [Function.comp_apply]
  rw [he,Fin.sum_univ_eq_sum_range]
  exact grade_sum A V k n

include hd in
theorem prefix_mass :
    ((List.ofFn d).map Grade.dim).sum ≤ finrank k V :=
  (Nat.le_add_right _ _).trans_eq (consumed A V k d hd)


end Blocks

end Mixed
end GI.LogSquared.Positions
end

