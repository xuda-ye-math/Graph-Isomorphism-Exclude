module

public import GIReduce.LogSquared.Positions.TreePassiveGuarded

@[expose] public section

/-!
# Short answers exist also at unvisited requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

theorem short_exists {H : Type} [Group H] [Finite H] {L : Set H} (h : TernaryClosed L) :
    Nonempty (Stack.Reply L) := by
  obtain ⟨c,hc,hs⟩ := BudgetTest.short_answer h
  exact ⟨⟨c,hc,hs⟩⟩

theorem mixed_exists {H F V C : Type} [Group H] [Finite H] [Field F]
    [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module.Finite F C]
    [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] (R : Context F H V C) (x y : V) :
    Nonempty (Stack.Reply (mixedSet R.action C x y)) :=
  short_exists (Stack.closed R.action (finBasis F C) R.commutes x y)

theorem Cyclic.exists_reply {k G : Type} [Field k] [Group G] [Finite G]
    {d : ℕ} {α : Type} (j : Cyclic k G d α) : Nonempty α := by
  let _ := Finite.of_injective _ j.injective
  exact (mixed_exists j.task j.x j.y).map j.restore

end Passive

end Mixed
end GI.LogSquared.Positions
end

