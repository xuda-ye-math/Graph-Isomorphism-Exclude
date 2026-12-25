module

public import GIReduce.LogSquared.Positions.TreePassiveSelect

@[expose] public section

/-!
# Recover all solutions from the single comparison with the passive gap
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)

open GI.Service
variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Service.Domain G X)
    [∀ i, Fintype ((A.onGroup N.subtype).V i)] [∀ i, DecidableEq ((A.onGroup N.subtype).V i)]
    [∀ i, Fintype ((A.onGroup N.subtype).covectors i)] [∀ i, DecidableEq ((A.onGroup N.subtype).covectors i)]

variable [N.Normal] [DecidableEq (Subgroup G)] (pick : GI.Supplement.Chooser (join A N t))
    (s : List G) (hs : listGroup s = N)
    (P : Set G) (hf : ∀ z ∈ join A N t, ∀ g, z*g ∈ P ↔ g ∈ P)

def Answer (j : Request A N t) := Stack.Reply (j.group.subtype ⁻¹' P)

include hf in
def solve : Query (Answer A N t P) (Stack.Reply P) :=
  let j := select A N t D pick
  .ask j.val fun q => .done
    (Batch.adjoinReply _ _ (generators A N t D s hs) (generators_eq A N t D s hs)
      j.property P hf q D)

include hf in
theorem solve_exact (service : ∀ j, Answer A N t P j) :
    (solve A N t D pick s hs P hf).requests service = [(select A N t D pick).val] := rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

