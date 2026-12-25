module

public import GIReduce.LogSquared.Positions.TreeOrdered

@[expose] public section

/-!
# Simultaneous row comparisons define a relaxed coset, even for an empty row set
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

variable [Y.Normal] (x z : U)

def rowSet := {g | ∀ i, rowTest E Y W x z g i}

theorem rowSet_closed : TernaryClosed (rowSet E Y W x z) := by
  intro g h k hg hh hk i
  unfold rowTest
  have ha := hg i
  have hb := hh (W.act (W.act i g) h⁻¹)
  unfold rowTest at ha hb
  rw [W.inv_act] at hb
  rw [RightAction.act_mul,RightAction.act_mul,ha,← hb,RightAction.act_inv,
    W.act_mul,W.act_mul]
  exact hk _

theorem rowSet_relative (g h : R.batchGroup ⊤ U) (hh : h ∈ rowSet E Y W x z) :
    g*h ∈ rowSet E Y W x z ↔ g ∈ rowSet E Y W x x := by
  constructor
  · intro hg i
    have ha := hg i
    have hb := hh (W.act i g)
    unfold rowTest at ha hb ⊢
    rw [RightAction.act_mul,W.act_mul,← hb] at ha
    exact ((rowAction E Y W).actEquiv h).injective ha
  · intro hg i
    have ha := hg i
    unfold rowTest at ha ⊢
    rw [RightAction.act_mul,ha,W.act_mul]
    exact hh _

theorem rowSet_full {c : GeneratorCoset (R.batchGroup ⊤ U)}
    (he : c.solutions = rowSet E Y W x z) :
    (listGroup c.generators : Set (R.batchGroup ⊤ U)) = rowSet E Y W x x := by
  have hh : c.rep ∈ rowSet E Y W x z := he ▸ mem_rightSet_self _ _
  ext g
  rw [← rowSet_relative E Y W x z g c.rep hh,← he]
  exact (mul_mem_rightSet g _ _).symm

end Batch

end Mixed
end GI.LogSquared.Positions
end

