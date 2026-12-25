module

public import GIReduce.LogSquared.Positions.BlockProjected

@[expose] public section

/-!
# The cyclic test on the complementary image is exactly the ordered row condition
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

variable [Finite U] (k : Type) [Field k] [Algebra k F] [Module k U]
    [IsScalarTower k F U] (v w : U) (r : R.batchGroup ⊤ U)

abbrev rowCover := cover (system E Y W i π hπ τ hτ) k

def pairLabels := {g | (onImage E Y W i π hπ).act (sourcePoint E Y W i v) g =
      targetPoint E Y W i w r}

omit [Finite U] [Y.Normal] in
theorem fiber_eq (a b : RowFiber E Y W i) :
    a = b ↔ a.val.val.2 = b.val.val.2 := by
  constructor
  · rintro rfl
    rfl
  · intro he
    exact Subtype.ext (Subtype.ext (Prod.ext (a.property.trans b.property.symm) he))

theorem row_labels :
    {g | (rowCover E Y W i π hπ τ hτ k).move
      (Submodule.span (localAlgebra E Y W i)ᵐᵒᵖ {v}) g =
      Submodule.span (localAlgebra E Y W i)ᵐᵒᵖ {(E.lift r⁻¹).val.unop w}} =
      pairLabels E Y W i π hπ v w r := by
  ext g
  rw [Set.mem_ofPred_eq,rowCover,system_moved,pairLabels,Set.mem_ofPred_eq,fiber_eq,
    target_generated]
  have he := onImage_apply E Y W i π hπ (τ g) (sourcePoint E Y W i v)
  rw [hτ] at he
  rw [he]
  rfl

omit [Finite U] in
theorem pair_iff (g : W.stabilizer i) :
    (projection W i π).rangeRestrict g ∈ pairLabels E Y W i π hπ v w r ↔
      rowTest E Y W v w (g.val*r) i :=
  (ordered_iff E Y W i π hπ v w g r).symm

end Operators

end Blocks

end Mixed
end GI.LogSquared.Positions
end

