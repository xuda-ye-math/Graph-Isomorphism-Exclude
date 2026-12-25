module

public import GIReduce.LogSquared.Positions.TreeQuotient

@[expose] public section

/-!
# Each ordered row comparison uses the complementary image and one fixed tail
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {R : Context F S V C} {U : Submodule F V}
    (E : R.Corrections ⊤ U) (Y : Subgroup S)
    {I : Type} (W : RightAction (R.batchGroup ⊤ U) I)

variable [Y.Normal] (i : I) {T : Type} [Group T] (π : S →* T) (hπ : π.ker = Y)

def sourcePoint (x : U) : RowFiber E Y W i := ⟨point E Y W x i,rfl⟩

def targetPoint (z : U) (t : R.batchGroup ⊤ U) : RowFiber E Y W i :=
  ⟨(rowAction E Y W).act (point E Y W z (W.act i t)) t⁻¹,W.act_inv i t⟩

theorem ordered_iff (x z : U) (g : W.stabilizer i) (t : R.batchGroup ⊤ U) :
    rowTest E Y W x z (g.val*t) i ↔
      (onImage E Y W i π hπ).act (sourcePoint E Y W i x)
        ((projection W i π).rangeRestrict g) = targetPoint E Y W i z t := by
  rw [rowTest_pair _ _ _ _ _ _ _ _ g.property,onImage_apply,Subtype.ext_iff]
  rfl

theorem target_generated (z : U) (t : R.batchGroup ⊤ U) :
    (targetPoint E Y W i z t).val.val.2 =
      generated (localAlgebra E Y W i) ((E.lift t⁻¹).val.unop z) := by
  change (generated (localAlgebra E Y W (W.act i t)) z).map (E.lift t⁻¹).val.unop = _
  rw [map_generated,W.act_inv]

omit [Y.Normal] in
theorem kernel_commutes {K : Subgroup S} (hc : R.Commutes K Y)
    (g : R.batchGroup ⊤ U) (hg : g.val ∈ K) (he : E.coeff g = 1)
    {a : RowEnd F U} (ha : a ∈ localAlgebra E Y W i) :
    Commute (E.lift g).val a := by
  have hm := local_central E Y W hc i ha
  apply row_ext
  intro x
  have hu (y : U) : ((E.lift g).val.unop y).val = R.action.act g.val y.val := by
    rw [E.lift_apply,he,R.move_basic]
  apply Subtype.ext
  rw [row_mul,row_mul,hu]
  exact (hm _ hg _ _ (hu x).symm).symm

end Batch

end Mixed
end GI.LogSquared.Positions
end

