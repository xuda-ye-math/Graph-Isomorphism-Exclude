module

public import GIReduce.LogSquared.Positions.TreePassiveChildren

@[expose] public section

/-!
# Carry the cyclic input through the preliminary rejection or successful shift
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


variable {k G : Type} [Field k] [Group G]

def reattach (build : ∀ r, ∀ j : (next r).Job, Cyclic k G ((next r).dim j) ((next r).Reply j))
    (j : (d.restoreWork E Y W next).Job) :
    Cyclic k G ((d.restoreWork E Y W next).dim j) ((d.restoreWork E Y W next).Reply j) := by
  cases d with
  | reject _ => exact Empty.elim j
  | accept r => exact build r j

end Passive

end Mixed
end GI.LogSquared.Positions
end

