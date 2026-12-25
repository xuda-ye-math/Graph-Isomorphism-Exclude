module

public import GIReduce.LogSquared.Positions.TreePassivePrices

@[expose] public section

/-!
# Recover a correcting unit for the actual returned representative
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {F V C S I : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)

structure Corrected where
  result : Stack.Reply (mixedSet R.action C x y)
  unit : Cˣ
  correct : ∀ c, result.answer = some c → R.move c.rep unit x = y

variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [DecidableEq F]
    (d : Basis (Fin k) (ZMod p) F) (b : GI.FiniteAlgebra.Coordinates F V)

def correct (q : Stack.Reply (mixedSet R.action C x y)) : Corrected R x y where
  result := q
  unit := (q.answer.bind fun c => cyclicUnit d a b (R.action.act c.rep x) y).getD 1
  correct := by
    intro c hc
    have hv : c.rep ∈ mixedSet R.action C x y := by
      rw [← q.sound,hc]
      exact mem_rightSet_self _ _
    have he := cyclicUnit_correct d a b (R.action.act c.rep x) y
    rw [hc,Option.bind_some]
    cases hu : cyclicUnit d a b (R.action.act c.rep x) y with
    | none => rw [hu] at he; exact False.elim (he hv)
    | some u => rw [hu] at he; exact he

theorem correct_result (q : Stack.Reply (mixedSet R.action C x y)) :
    (correct R a x y d b q).result = q := rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

