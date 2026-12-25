module

public import GIReduce.LogSquared.Positions.BlockArrays

@[expose] public section

/-!
# Separate a zero column space from incompatible block dimensions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}
variable {U : Submodule K (Arrays K c e)} (h : Invariant U) (i₀ : Fin e)

variable {I : Type} (P : Shape I) (i j : I)

def Shape.compatible := P.copies i = P.copies j ∧ P.width i = P.width j ∧
  P.degree i = P.degree j ∧ P.left i = P.right j

theorem skip_iff : P.run i j = false ↔ ¬ P.compatible i j ∨ P.left i = 0 := by
  rw [Shape.run,decide_eq_false_iff_not,Shape.compatible]
  have h : 0 < P.left i ↔ P.left i ≠ 0 := Nat.pos_iff_ne_zero
  rw [h]
  tauto

theorem run_iff : P.run i j ↔ P.compatible i j ∧ 0 < P.left i := by
  rw [Shape.run,decide_eq_true_eq,Shape.compatible]
  tauto

include h in
theorem zero_columns :
    finrank K (columns U i₀) = 0 ↔ U = ⊥ := by
  rw [← Submodule.finrank_eq_zero,column_dimension h i₀]
  have hp : e ≠ 0 := (Nat.zero_le i₀.val |>.trans_lt i₀.isLt).ne'
  simp [hp]

end Blocks

end Mixed
end GI.LogSquared.Positions
end

