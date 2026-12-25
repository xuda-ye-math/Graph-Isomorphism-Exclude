module

public import GIReduce.LogSquared.Positions.BlockGenerators

@[expose] public section

/-!
# Deriving the aligned layer from a successful comparison of the two sums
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
variable (U : Cover A k G Z)

variable (hb : U.Stable B) (c : GeneratorCoset G)
    (hc : c.solutions = {g | U.move (X ⊔ B) g = Y ⊔ B})

variable [Algebra k A] [IsScalarTower k A Z] [FiniteDimensional k Z] {x y : Z}
    (hx : X = Submodule.span A {x}) (hy : Y = Submodule.span A {y})
    (hk : Ring.jacobson A • B = ⊥)

include hb hc hx hy hk in
def shrink : Layer A k (Tail.group c) where
  W := ↥(X ⊔ B)
  finite := inferInstanceAs (FiniteDimensional k ((X ⊔ B).restrictScalars k))
  action := U.spaceAction c hc
  band := B.submoduleOf (X ⊔ B)
  left := X.submoduleOf (X ⊔ B)
  right := (U.move Y c.rep⁻¹).submoduleOf (X ⊔ B)
  point := innerGen le_sup_left hx
  target := innerGen (le_sup_left.trans (U.sum_aligned hb c hc).le) (U.cyclic_move hy _)
  stable := (U.restrict (Tail.group c)).inside_stable (U.sum_stable c hc)
    (U.stable_restrict _ hb) le_sup_right
  killed := inner_killed le_sup_right hk
  aligned := full_sum rfl
  aligned' := full_sum (U.sum_aligned hb c hc)
  cyclic := inner_cyclic le_sup_left hx
  cyclic' := inner_cyclic _ (U.cyclic_move hy _)

theorem shrink_width : (U.shrink hb c hc hx hy hk).width = finrank k B :=
  inner_dim k (show B ≤ X ⊔ B from le_sup_right)

theorem shrink_room : (U.shrink hb c hc hx hy hk).room ≤ finrank k Z :=
  ((X ⊔ B).restrictScalars k).finrank_le

theorem shrink_labels :
    (U.shrink hb c hc hx hy hk).labels = Tail.smaller c U.spaces X Y :=
  U.sum_smaller hb c hc

def unshrink [Finite G] (r : Stack.Reply (U.shrink hb c hc hx hy hk).labels) :
    Stack.Reply {g | U.move X g = Y} :=
  Tail.restore c U.spaces X Y (U.sum_needed hb c hc)
    ⟨r.answer,r.sound.trans (U.shrink_labels hb c hc hx hy hk),r.short⟩

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

