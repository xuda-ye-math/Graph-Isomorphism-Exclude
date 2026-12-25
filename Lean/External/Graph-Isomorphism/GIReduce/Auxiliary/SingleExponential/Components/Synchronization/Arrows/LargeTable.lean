module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Large
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree.Table

@[expose] public section

/-!
# The necessary proper table of a failed level

Use the failed rules for the same level as the cells. In particular
`B.tested.T` on a thin failure tests precisely the relaxed children.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree.FailedLarge

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    {A : Demand P R x y d} {l : List G} {s C : ℕ} (F : FailedLarge A l s C)

abbrev T : Table G F.deck.Index := F.level.table F.child.rules

theorem entry (i j : F.deck.Index) (g : G) :
    g ∈ F.T i j ↔ F.deck.action.act i g = j ∧ ∃ u, F.level.nodeTarget F.child.rules i g u :=
  Iff.rfl

theorem compatible : Compatible F.deck.action F.T := F.level.compatible F.child.rules

theorem proper : Matches F.deck.action F.T ≠ Set.univ :=
  fun h => F.failed (F.level.successful_of_full F.child.rules h)

theorem keep : solutions P R x y ⊆ Matches F.deck.action F.T :=
  F.level.keep F.child

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree.FailedLarge
