module

public import GIReduce.LogSquared.Positions.ChartAssembly
public import GIReduce.LogSquared.Coordinates.AtlasAnswer

@[expose] public section

/-!
# An exact mixed node result from the batch entries of a scalar line model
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

local instance ambientEq [DecidableEq X] [Fintype ι] : DecidableEq D.lifted.ambient :=
  D.lifted.mixed_faithful.decidableEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)
    (E : Choices D (D.context M) x)
    (c : D.subgroup s → Tables.Subset.Cells (naming D (D.subgroup s).subtype) (Short A w u r))
    (f : ∀ q : Coupling.Pair (naming D (D.subgroup s).subtype), q.Reply)
    (service : LinearReplies D (namedMap D (D.subgroup s).subtype) (named D (D.subgroup s).subtype)
      (F := F) (V := V)
      ((D.subgroup s).subtype_injective.comp (naming D (D.subgroup s).subtype).subtype_injective)
      h main)

def Ready :=
  Saved D (D.subgroup s).subtype (D.context M) x y E (D.presentation h s).actual c

def deliver [Finite F] (hc : Ready D M h s x y E c) : (D.node M h s b x y).Result where
  answer := assemble (S := D.subgroup s) D (D.subgroup s).subtype (D.context M) x y (D.subgroup s).subtype_injective
    h main b (Basis.singleton (Fin 1) F) (D.presentation h s).actual
    (D.presentation h s).actual_top c f service
  sound := assemble_exact D (D.subgroup s).subtype (D.context M) x y E (D.subgroup s).subtype_injective
    h main b (Basis.singleton (Fin 1) F) (D.presentation h s).actual
    (D.presentation h s).actual_top c f service (D.pulled M).disjoint hc
  short := compact D (D.subgroup s).subtype (D.context M) x y (D.subgroup s).subtype_injective
    h main b (Basis.singleton (Fin 1) F) (D.presentation h s).actual
    (D.presentation h s).actual_top c f service

end Chart

end Mixed
end GI.LogSquared.Positions
end

