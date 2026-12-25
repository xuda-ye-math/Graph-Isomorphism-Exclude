module

public import GIReduce.LogSquared.Positions.TreeFamilyRecord

@[expose] public section

/-!
# Return the preliminary tail on the right and issue no row jobs after a rejection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

variable {R K x y} [K.Normal]
    (E : R.Corrections ⊤ (R.orbitSpan K x)) (Y : Subgroup S) [Y.Normal]
    {I : Type} (W : RightAction (sourceGroup R K x) I)

variable (d : Step R K x y)

variable [Finite S] (next : ∀ r : Success R K x y, Work (Stack.Reply (r.tests E Y W)))

def Step.restoreWork : Work (Stack.Reply (d.candidate E Y W)) :=
  match d with
  | .reject _ => Work.direct ⟨none,rfl,by simp [BudgetTest.Short]⟩
  | .accept r => (next r).map (r.restoreRows E Y W)

variable {Z : Type} (l : List Z) (m : ℕ) (price : Z → ℕ)

theorem Step.restore_trace (h : ∀ r, (next r).Traced l m price) :
    (d.restoreWork E Y W next).Traced l m price := by
  cases d with
  | reject _ => exact Work.direct_trace _ _ _ _
  | accept r => exact Work.traced_map _ _ _ _ _ (h r)

end Batch

end Mixed
end GI.LogSquared.Positions
end

