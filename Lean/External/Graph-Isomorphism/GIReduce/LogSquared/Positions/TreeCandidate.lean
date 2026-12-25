module

public import GIReduce.LogSquared.Positions.TreeReturn

@[expose] public section

/-!
# A failed preliminary match gives the empty condition, success restores all row candidates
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

def Step.candidate : Set S :=
  match d with
  | .reject _ => ∅
  | .accept r => r.relaxed E Y W

theorem Step.necessary : mixedSet R.action C x y ⊆ d.candidate E Y W := by
  cases d with
  | reject he => rw [he]; exact Set.empty_subset _
  | accept r => exact r.contained E Y W

theorem Step.closed : TernaryClosed (d.candidate E Y W) := by
  cases d with
  | reject _ => exact fun {_ _ _} h => False.elim h
  | accept r => exact r.closed E Y W

def Step.returnRows [Finite S] (next : ∀ r : Success R K x y, Stack.Reply (r.tests E Y W)) :
    Stack.Reply (d.candidate E Y W) := by
  cases d with
  | reject _ => exact ⟨none,rfl,by simp [BudgetTest.Short]⟩
  | accept r => exact r.restoreRows E Y W (next r)

end Batch

end Mixed
end GI.LogSquared.Positions
end

