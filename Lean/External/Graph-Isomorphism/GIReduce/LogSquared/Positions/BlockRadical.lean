module

public import GIReduce.LogSquared.Positions.BlockRealized

@[expose] public section

/-!
# The Jacobson filtration and the common intersection after alignment
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module
variable (A V : Type) [Ring A] [AddCommGroup V] [Module A V]

def stage (j : ℕ) : Submodule A V := (Ring.jacobson A)^j • (⊤ : Submodule A V)

theorem stage_zero : stage A V 0 = ⊤ := by
  rw [stage,Submodule.pow_zero,Ideal.one_eq_top,Submodule.top_smul]

theorem stage_next (j : ℕ) :
    stage A V (j+1) = Ring.jacobson A • stage A V j := by
  rw [stage,stage,Ideal.IsTwoSided.pow_succ,Submodule.mul_smul]

theorem decreasing (j : ℕ) : stage A V (j+1) ≤ stage A V j := by
  rw [stage_next]
  exact Submodule.smul_le_right

theorem stage_end (k : Type) [Field k] [Algebra k A] [Module.Finite k A] :
    stage A V (finrank k A) = ⊥ := by
  rw [stage,GI.FiniteAlgebra.jacobson_pow k,Submodule.bot_smul]

variable {A V} {X Y B : Submodule A V} (hB : Ring.jacobson A • B = ⊥)

include hB in
theorem common_layer (ha : X ⊔ B = Y ⊔ B) :
    Ring.jacobson A • (X ⊔ B) = Ring.jacobson A • X ∧
    Ring.jacobson A • X = Ring.jacobson A • Y ∧
    (Ring.jacobson A • X) ⊓ B ≤ X ⊓ Y := by
  have he (L : Submodule A V) : Ring.jacobson A • (L ⊔ B) = Ring.jacobson A • L := by
    rw [Submodule.smul_sup,hB,sup_bot_eq]
  have hh : Ring.jacobson A • X = Ring.jacobson A • Y := by rw [← he X,ha,he]
  exact ⟨he X,hh,le_inf (inf_le_left.trans Submodule.smul_le_right)
    (inf_le_left.trans (hh.le.trans Submodule.smul_le_right))⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

