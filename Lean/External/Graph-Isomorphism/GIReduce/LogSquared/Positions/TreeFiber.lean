module

public import GIReduce.LogSquared.Positions.TreeCondition
public import GITheory.Abelian.Preliminary.Chart

@[expose] public section

/-!
# Descent from the row stabilizer to the actual complementary image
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

variable (i : I)

abbrev RowFiber := {z : RowPoint E Y W // z.val.1 = i}

variable [Y.Normal]

def onFiber : RightAction (W.stabilizer i) (RowFiber E Y W i) where
  act z g := ⟨(rowAction E Y W).act z.val g.val,by
    change W.act z.val.val.1 g.val = i
    rw [z.property]
    exact g.property⟩
  act_one z := Subtype.ext ((rowAction E Y W).act_one z.val)
  act_mul z g h := Subtype.ext ((rowAction E Y W).act_mul z.val g.val h.val)

theorem trivial_fiber (g : W.stabilizer i) (hg : g.val.val ∈ Y) (z : RowFiber E Y W i) :
    (onFiber E Y W i).act z g = z := by
  have hl : g.val ∈ localGroup Y W z.val.val.1 := by
    rw [z.property]
    exact ⟨g.property,hg⟩
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hl.1 (stable_unit _ z.val.property (E.lift g.val)
    (E.lift_mem hl) (E.lift_inv_mem hl))

variable {T : Type} [Group T] (π : S →* T) (hπ : π.ker = Y)

def projection := π.comp ((R.batchGroup ⊤ U).subtype.comp (W.stabilizer i).subtype)

include hπ in
theorem fiber_kernel : (projection W i π).ker ≤ (onFiber E Y W i).toPerm.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  ext z : 1
  rw [RightAction.toPerm_apply]
  exact trivial_fiber E Y W i g⁻¹ (by rw [← hπ]; exact (projection W i π).ker.inv_mem hg) z

def onImage : RightAction (projection W i π).range (RowFiber E Y W i) :=
  RightAction.ofPerm (GI.Abelian.Preliminary.chartDenote _ _ (fiber_kernel E Y W i π hπ))

theorem onImage_apply (g : W.stabilizer i) (z : RowFiber E Y W i) :
    (onImage E Y W i π hπ).act z ((projection W i π).rangeRestrict g) =
      (onFiber E Y W i).act z g := by
  rw [onImage,RightAction.ofPerm_act,GI.Abelian.Preliminary.chartDenote_apply,
    RightAction.inv_toPerm_apply]

end Batch

end Mixed
end GI.LogSquared.Positions
end

