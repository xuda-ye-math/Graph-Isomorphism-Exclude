module

public import GIReduce.LogSquared.Positions.BlockAllLayers

@[expose] public section

/-!
# The opposite coefficient algebra recovers the cyclic spans used in row tests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Operators
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : Subalgebra F (RowEnd F V))

theorem span_eq (v : V) :
    (Submodule.span Bᵐᵒᵖ {v}).restrictScalars F = Batch.generated B v := by
  ext w
  change w ∈ Submodule.span Bᵐᵒᵖ {v} ↔ _
  rw [Submodule.mem_span_singleton,Batch.generated_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨_,a.unop.property,h⟩,fun ⟨a,h,e⟩ => ⟨op (⟨a,h⟩ : B),e⟩⟩

theorem finite [Finite V] : Finite B :=
  Finite.of_injective (fun a : B => (a.val.unop : V → V)) fun _ _ h =>
    Subtype.ext (row_ext (congrFun h))

def opUnit (u : Bˣ) : Bᵐᵒᵖˣ :=
  Units.opEquiv.symm (op u)

theorem op_action (u : Bˣ) (v : V) :
    (opUnit B u).val • v = u.val.val.unop v := rfl

def linear (u : (RowEnd F V)ˣ) : V ≃ₗ[F] V :=
  LinearEquiv.ofLinearMap u.val.unop (↑u⁻¹ : RowEnd F V).unop
    (congrArg unop (Units.inv_mul u)) (congrArg unop (Units.mul_inv u))

end Operators

end Blocks

end Mixed
end GI.LogSquared.Positions
end

