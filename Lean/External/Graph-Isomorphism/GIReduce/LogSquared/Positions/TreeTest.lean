module

public import GIReduce.LogSquared.Positions.StackAtSite

@[expose] public section

/-!
# A field-linear test for an individual label in a cyclic comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Stack
variable {F S V C : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (ρ : ProjectiveRight F S V) {m n : ℕ} (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
    (comm : ∀ g x (c : C), ρ.act g (op c • x) = op c • ρ.act g x) (x y : V)

include a comm in
theorem closed : TernaryClosed (mixedSet ρ C x y) := by
  rw [mixedSet_eq ρ a comm]
  intro g h k hg hh hk
  simp only [Set.mem_ofPred_eq] at hg hh hk ⊢
  rw [RightAction.act_mul,RightAction.act_mul,hg,← hh,RightAction.act_inv,hk,hh]

variable [DecidableEq F]

def test (g : S) := Chart.equalRows b (cyclicRows a (ρ.act g x)) (cyclicRows a y)

theorem test_iff (g : S) : test ρ a b x y g ↔ g ∈ mixedSet ρ C x y := by
  rw [test,Chart.equalRows_iff,cyclicRows_iff]
  rfl

end Stack

end Mixed
end GI.LogSquared.Positions
end

