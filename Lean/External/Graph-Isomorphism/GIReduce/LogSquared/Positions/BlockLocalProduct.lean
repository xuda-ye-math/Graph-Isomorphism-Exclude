module

public import GIReduce.LogSquared.Positions.BlockOperatorCover

@[expose] public section

/-!
# Corrected lifts of labels in the same complementary fiber differ by a row unit
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
open Batch
namespace Operators
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {R : Context F S V C} {U : Submodule F V}
    (E : R.Corrections ⊤ U) (Y : Subgroup S)
    {I : Type} (W : RightAction (R.batchGroup ⊤ U) I)
    (i : I)

local notation "B" => localAlgebra E Y W i

theorem product_over (g h z : R.batchGroup ⊤ U)
    (hz : z⁻¹*(g*h) ∈ localGroup Y W i) :
    ∃ a : Bˣ, (E.lift g).val * (E.lift h).val = (E.lift z).val * a.val.val := by
  obtain ⟨a,ha⟩ := E.lift_mul g h
  obtain ⟨d,hd⟩ := E.lift_coset hz
  exact ⟨d*includeUnit (E.induced_le (localGroup Y W i)) a,
    ha.trans (by rw [hd,mul_assoc]; rfl)⟩

end Operators

end Blocks

end Mixed
end GI.LogSquared.Positions
end

