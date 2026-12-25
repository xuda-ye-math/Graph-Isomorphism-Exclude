module

public import GIReduce.LogSquared.Positions.BlockConjugate

@[expose] public section

/-!
# The inverse product defect is the common twist on the left module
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

variable {G : Type} [Group G]
structure System (G : Type) [Group G] where
  lift : G → (RowEnd F V)ˣ
  normalizes : ∀ g (a : B),
    (↑(lift g)⁻¹ : RowEnd F V) * a.val * (lift g).val ∈ B
  defect : ∀ g h, ∃ u : Bˣ, (lift g).val * (lift h).val = (lift (g*h)).val * u.val.val

variable {B} (D : System B G)

theorem discrepancy (g h : G) : ∃ a : Bᵐᵒᵖˣ, ∀ v,
    linear (D.lift (g*h)) v = a.val • linear (D.lift h) (linear (D.lift g) v) := by
  obtain ⟨u,hu⟩ := D.defect g h
  refine ⟨opUnit B u⁻¹,fun v => ?_⟩
  let w := Units.map B.val.toMonoidHom u
  change (D.lift (g*h)).val.unop v =
    ((D.lift g).val * (D.lift h).val * (↑w⁻¹ : RowEnd F V)).unop v
  rw [hu]
  change _ = ((D.lift (g*h)).val * w.val * (↑w⁻¹ : RowEnd F V)).unop v
  rw [mul_assoc,Units.mul_inv,mul_one]

variable [Finite V] (k : Type) [Field k] [Algebra k F] [Module k V] [IsScalarTower k F V]

def cover : Sections.Cover Bᵐᵒᵖ k G V where
  act g := (linear (D.lift g)).restrictScalars k
  twist g := twist B (D.lift g) (D.normalizes g)
  compatible g := compatible B (D.lift g) (D.normalizes g)
  unit := discrepancy D

theorem span_moved (v w : V) (g : G) :
    (cover D k).move (Submodule.span Bᵐᵒᵖ {v}) g = Submodule.span Bᵐᵒᵖ {w} ↔
      (Batch.generated B v).map (D.lift g).val.unop = Batch.generated B w := by
  rw [← (Submodule.restrictScalars_injective F Bᵐᵒᵖ V).eq_iff, ← span_eq, ← span_eq]
  rfl

end Operators

end Blocks

end Mixed
end GI.LogSquared.Positions
end

