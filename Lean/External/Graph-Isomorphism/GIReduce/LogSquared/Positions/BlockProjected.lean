module

public import GIReduce.LogSquared.Positions.BlockLocalProduct

@[expose] public section

/-!
# The actual complementary image has compatible semilinear lifts modulo row units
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

variable [Y.Normal] {T : Type} [Group T] (π : S →* T) (hπ : π.ker = Y)
    (τ : (projection W i π).range → W.stabilizer i)
    (hτ : Function.RightInverse τ (projection W i π).rangeRestrict)

omit [Y.Normal] in
include hπ hτ in
theorem kernel_product (g h : (projection W i π).range) :
    (τ (g*h)).val⁻¹ * ((τ g).val * (τ h).val) ∈ localGroup Y W i := by
  let u := (τ (g*h))⁻¹ * (τ g * τ h)
  refine ⟨u.property,?_⟩
  have he : (projection W i π).rangeRestrict u = 1 := by
    unfold u
    rw [map_mul,map_inv,map_mul,hτ,hτ,hτ,inv_mul_cancel]
  change u.val.val ∈ Y
  rw [← hπ,MonoidHom.mem_ker]
  exact congrArg Subtype.val he

include hπ hτ in
def system : System (localAlgebra E Y W i) (projection W i π).range where
  lift g := E.lift (τ g).val
  normalizes g a := by
    have he := transport_operator E Y W i (τ g).val a.property
    rwa [show W.act i (τ g).val = i from (τ g).property] at he
  defect g h := product_over E Y W i _ _ _ (kernel_product Y W i π hπ τ hτ g h)

theorem system_moved [Finite U] (k : Type) [Field k] [Algebra k F] [Module k U]
    [IsScalarTower k F U] (v w : U) (g : (projection W i π).range) :
    (cover (system E Y W i π hπ τ hτ) k).move
      (Submodule.span (localAlgebra E Y W i)ᵐᵒᵖ {v}) g =
        Submodule.span (localAlgebra E Y W i)ᵐᵒᵖ {w} ↔
    (Batch.generated (localAlgebra E Y W i) v).map (E.lift (τ g).val).val.unop =
      Batch.generated (localAlgebra E Y W i) w :=
  span_moved _ k v w g

end Operators

end Blocks

end Mixed
end GI.LogSquared.Positions
end

