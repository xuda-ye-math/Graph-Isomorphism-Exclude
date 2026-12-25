module

public import GIReduce.LogSquared.Positions.SpanShift

@[expose] public section

/-!
# Restoring the full short span coset without any additional kernel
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


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
attribute [local instance] pointType
open GI.FiniteAlgebra.Transport
variable {r : ℕ}

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (U W : Submodule F V) (z : D.lifted.ambient)

structure ProductSpan where
  answer : Option (GeneratorCoset (HeavyProduct D))
  sound : answers answer = productSet D R U W
  short : BudgetTest.Short answer

def restoreSpan (t : ProductSpan D R U (backSpan D R W z)) :
    R.SpanReply (heavyCore D) U W z where
  answer := t.answer.map (GeneratorCoset.project (coordinates D).symm.toMonoidHom)
  sound := by
    rw [← image_product,← t.sound]
    cases t.answer with
    | none => exact (Set.image_empty _).symm
    | some c => exact GeneratorCoset.project_correct _ _
  short := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hq
    rw [GeneratorCoset.project,List.length_map,Nat.card_congr (coordinates D).toEquiv]
    exact t.short c hc

end Chart

end Mixed
end GI.LogSquared.Positions
end

