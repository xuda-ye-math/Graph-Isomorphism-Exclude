module

public import GIReduce.LogSquared.Positions.ChartPrice
public import GIReduce.LogSquared.Coordinates.AtlasNode

@[expose] public section

/-!
# Projecting the join back to the actual line action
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
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

attribute [local instance] Atlas.rightModule Atlas.rightTower
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) (x y : V) (E : Choices D (D.context M) x) {r : ℕ}

theorem accepts {z : D.lifted.ambient}
    (h : ∃ c : Fˣ, c.val • M.model.act (D.projection z) x = y) :
    z ∈ relaxed D (D.context M) x y E r :=
  contains D (D.context M) x y E h

theorem preserves [Fintype ι] [Finite F] [FiniteDimensional F V] {z : D.lifted.ambient}
    (hr : ∀ g, η g * z ∈ relaxed D (D.context M) x y E r) :
    ∀ g ∈ core D η fixedNames r, ∃ c : Fˣ,
      c.val • M.model.act (D.projection (η g)) x = x :=
  fun _ hg => stabilized D η fixedNames (D.context M) x y E (D.pulled M).disjoint hr hg

end Chart

end Mixed
end GI.LogSquared.Positions
end

