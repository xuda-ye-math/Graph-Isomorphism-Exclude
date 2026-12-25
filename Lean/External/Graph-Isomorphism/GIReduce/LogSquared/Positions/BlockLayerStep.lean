module

public import GIReduce.LogSquared.Positions.BlockTicket

@[expose] public section

/-!
# Recover the next full quotient coset from the concrete aligned grade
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

namespace Ticket
variable {U} {x y : Z} (t : U.Ticket x y) [FiniteDimensional k Z]

def input : Layer A k (Tail.group t.coset) :=
  (U.atDepth (t.depth+1)).shrink (U.stable_layer t.depth)
    t.coset (t.exactSet.trans (U.previous _ _ t.depth))
    (shadow_span x _) (shadow_span y _) (layer_killed A Z t.depth)

theorem input_width : t.input.width = gradeDim A Z k t.depth :=
  (U.atDepth (t.depth+1)).shrink_width (U.stable_layer t.depth)
    t.coset (t.exactSet.trans (U.previous _ _ t.depth))
    (shadow_span x _) (shadow_span y _) (layer_killed A Z t.depth)

theorem input_room : t.input.room ≤ finrank k Z := by
  refine ((U.atDepth (t.depth+1)).shrink_room (U.stable_layer t.depth)
    t.coset (t.exactSet.trans (U.previous _ _ t.depth))
    (shadow_span x _) (shadow_span y _) (layer_killed A Z t.depth)).trans ?_
  exact (Nat.le_add_right _ _).trans_eq
    ((stage A Z (t.depth+1)).restrictScalars k).finrank_quotient_add_finrank

def lift [Finite G] (r : Stack.Reply t.input.labels) :
    Stack.Reply (U.solutionsAt x y (t.depth+1)) :=
  let a := (U.atDepth (t.depth+1)).unshrink (U.stable_layer t.depth)
    t.coset (t.exactSet.trans (U.previous _ _ t.depth))
    (shadow_span x _) (shadow_span y _) (layer_killed A Z t.depth) r
  ⟨a.answer,a.sound.trans (U.exact_shadow _ _ _).symm,a.short⟩

end Ticket

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

