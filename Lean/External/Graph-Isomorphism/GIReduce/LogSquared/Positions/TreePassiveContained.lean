module

public import GIReduce.LogSquared.Positions.TreePassiveLocal

@[expose] public section

/-!
# The preliminary orbit test introduces no new child labels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches


open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Passive
open Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

variable {R K x y} [K.Normal]
    (E : R.Corrections ⊤ (R.orbitSpan K x)) (Y : Subgroup S) [Y.Normal]
    {I : Type} (W : RightAction (sourceGroup R K x) I)

variable (d : Step R K x y)

variable [Finite S] (next : ∀ r : Success R K x y, Work (Stack.Reply (r.tests E Y W)))


variable {k G : Type} [Field k] [Group G] (P : Subgroup G)
    (build : ∀ r, ∀ j : (next r).Job, Cyclic k G ((next r).dim j) ((next r).Reply j))

theorem reattach_le (hb : ∀ r j, (build r j).incl.range ≤ P)
    (j : (d.restoreWork E Y W next).Job) :
    (reattach E Y W d next build j).incl.range ≤ P := by
  cases d with
  | reject _ => exact Empty.elim j
  | accept r => exact hb r j

end Passive

end Mixed
end GI.LogSquared.Positions
end

