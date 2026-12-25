module

public import GIReduce.LogSquared.Positions.BlockIssue

@[expose] public section

/-!
# After the intersection test, solve on the restricted group and restore its right tail
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

open BudgetTest GI.FiniteAlgebra.Transport
variable [Finite G] [FiniteDimensional k Z] (hb : U.Stable B)
    (hx : X ⊔ B = ⊤) (hy : Y ⊔ B = ⊤) {x : Z} (hgen : X = Submodule.span A {x})
    {mem : List G → G → Bool} (hm : MembershipSpec mem)

abbrev below (B X : Submodule A Z) : X ⊓ B ≤ B := inf_le_right

abbrev Job (k G : Type) [Field k] [Group G] [Algebra k A] [Module k Z] [IsScalarTower k A Z]
    (B X : Submodule A Z) :=
  (c : GeneratorCoset G) × Child k (Tail.group c) (Differences (below B X) × k)

abbrev Reply (q : Job k G B X) := q.2.Reply

variable (c : GeneratorCoset G) (hc : c.solutions = {g | U.move (X ⊓ B) g = Y ⊓ B})

def tag (q : Child k (Tail.group c) (Differences (below B X) × k)) :
    Query (Reply (k := k) (G := G) (B := B) (X := X)) q.Reply :=
  .ask ⟨c,q⟩ Query.done

include hb hx hy hgen hm hc in
def advance : Query (Reply (k := k) (G := G) (B := B) (X := X))
    (Stack.Reply {g | U.move X g = Y}) :=
  (((U.restrict (Tail.group c)).issue (below B X) (U.source_fixed c hc)
    (U.stable_restrict _ hb) ⟨hx,rfl⟩ (U.aligned hb c hc hy) (Tail.gens c hm)
    hgen (Tail.top c hm) (Tail.length c hm)).substitute (tag c)).bind fun r =>
      .done (Tail.restore c U.spaces X Y (U.required hb c hc) r)

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

