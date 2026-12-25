module

public import GIReduce.LogSquared.Positions.ChartNode
public import GIReduce.LogSquared.Positions.ChartStore

@[expose] public section

/-!
# Feeding the marked product answers to the scalar node
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)
    (E : Choices D (D.context M) x)
    (pieces : Pieces D (D.subgroup s).subtype (D.context M) x y r)
    (inner : ∀ q : Coupling.Pair D.lifted.ambient, q.Reply)
    (f : ∀ q : Coupling.Pair (naming D (D.subgroup s).subtype), q.Reply)
    (service : LinearReplies D (namedMap D (D.subgroup s).subtype) (named D (D.subgroup s).subtype)
      (F := F) (V := V)
      ((D.subgroup s).subtype_injective.comp (naming D (D.subgroup s).subtype).subtype_injective)
      h main)

def fromProducts [Finite F]
    (hp : Prepared D (D.subgroup s).subtype (D.context M) x y E (D.subgroup s).subtype_injective
      h (D.presentation h s).actual (D.presentation h s).actual_top pieces) :
    (D.node M h s b x y).Result :=
  deliver D M h main s b x y E
    (fill D (D.subgroup s).subtype (D.context M) x y (D.subgroup s).subtype_injective
      h (D.presentation h s).actual (D.presentation h s).actual_top pieces inner)
    f service (fill_exact D (D.subgroup s).subtype (D.context M) x y E
      (D.subgroup s).subtype_injective h (D.presentation h s).actual
      (D.presentation h s).actual_top pieces inner (D.pulled M).disjoint hp)

end Chart

end Mixed
end GI.LogSquared.Positions
end

