module

public import GIReduce.LogSquared.Positions.BlockAdvance

@[expose] public section

/-!
# The request trace after retagging a child by the actual stabilizer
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

variable (service : ∀ q : Job k G B X, Reply q)

def loadDim (_q : Job k G B X) := finrank k (Differences (below B X) × k)

omit [Finite G] [FiniteDimensional k Z] in
theorem tag_count (c : GeneratorCoset G)
    (l : List (Child k (Tail.group c) (Differences (below B X) × k))) :
    (l.flatMap (fun q => (tag c q).requests service)).map loadDim =
      l.map (fun _ => finrank k (Differences (below B X) × k)) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons,List.map_append,ih]
    rfl

variable (c : GeneratorCoset G) (hc : c.solutions = {g | U.move (X ⊓ B) g = Y ⊓ B})

theorem advance_count :
    ((U.advance hb hx hy hgen hm c hc).requests service).map loadDim =
      if height k (below B X) = 0 then [] else [height k (below B X)+1] := by
  simp only [advance, Query.requests_bind, Query.requests, List.append_nil]
  rw [Query.requests_substitute,tag_count]
  exact (U.restrict (Tail.group c)).issued _ _ _ _ _ hgen _ _ _ _

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

