module

public import GIReduce.LogSquared.Positions.TreeAction

@[expose] public section

/-!
# The row equations are necessary at every successful label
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

def point (x : U) (i : I) : RowPoint E Y W :=
  ⟨(i,generated (localAlgebra E Y W i) x),generated_stable _ _⟩

variable [Y.Normal]

def rowTest (x z : U) (g : R.batchGroup ⊤ U) (i : I) : Prop :=
  (rowAction E Y W).act (point E Y W x i) g = point E Y W z (W.act i g)

theorem rowTest_iff (x z : U) (g : R.batchGroup ⊤ U) (i : I) :
    rowTest E Y W x z g i ↔
      (generated (localAlgebra E Y W i) x).map (E.lift g).val.unop =
        generated (localAlgebra E Y W (W.act i g)) z :=
  ⟨fun h => congrArg (fun t : RowPoint E Y W => t.val.2) h,
    fun h => Subtype.ext (Prod.ext rfl h)⟩

theorem solution_rowTest (x z : U) (g : R.batchGroup ⊤ U)
    (h : ∃ u : (induced C U)ˣ, u.val.val.unop ((E.lift g).val.unop x) = z) (i : I) :
    rowTest E Y W x z g i := by
  obtain ⟨u,rfl⟩ := h
  rw [rowTest_iff,map_generated]
  let v := Units.map (induced C U).val.toMonoidHom u
  exact (generated_unit _ _ v (E.induced_le _ u.val.property)
    (E.induced_le _ (↑u⁻¹ : induced C U).property)).symm

theorem rowTest_pair (x z : U) (i : I) (g t : R.batchGroup ⊤ U)
    (hg : g ∈ W.stabilizer i) :
    rowTest E Y W x z (g*t) i ↔ (rowAction E Y W).act (point E Y W x i) g =
      (rowAction E Y W).act (point E Y W z (W.act i t)) t⁻¹ := by
  unfold rowTest
  rw [W.act_mul,(W.mem_stabilizer i g).mp hg,(rowAction E Y W).act_mul,
    (rowAction E Y W).act_eq_iff _ _ t,eq_comm]

end Batch

end Mixed
end GI.LogSquared.Positions
end

