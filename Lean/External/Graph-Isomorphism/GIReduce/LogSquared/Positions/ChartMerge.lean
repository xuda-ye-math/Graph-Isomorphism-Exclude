module

public import GIReduce.LogSquared.Positions.ChartNaming

@[expose] public section

/-!
# Reassemble the shifted branches in the original acting group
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

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)

open GI.FiniteAlgebra.Transport MulOpposite
attribute [local instance] vectorEq heavyVectors formEq forms pointType

variable (s : List S) (solve : S → Option (GeneratorCoset (naming D η)))

abbrev namedMap := η.comp (naming D η).subtype

def combine := restore [] (naming D η) (nameReps D η s) solve

theorem shifted_goal (t : S) :
    goal D (namedMap D η) R x y (η t) =
      {g : naming D η | g.val * t ∈ mixedSet (R.action.comap η) C x y} := by
  ext g
  change (∃ c : Cˣ, R.move (η g.val * η t) c x = y) ↔
    ∃ c : Cˣ, R.move (η (g.val * t)) c x = y
  rw [map_mul]

theorem combine_exact [Finite S] (hs : listGroup s = ⊤) (hu : Fintype.card X ≤ u)
    {m : ℕ} (a : Basis (Fin m) F C)
    (he : ∀ t ∈ nameReps D η s, answers (solve t) = goal D (namedMap D η) R x y (η t)) :
    answers (combine D η s solve) = mixedSet (R.action.comap η) C x y := by
  have hk : listGroup ([] : List S) = ⊥ := by simp [listGroup]
  have hr := (name_output D η s hs hu).1.covers
  rw [mixedSet_eq _ a (scalars D η R)]
  refine restore_correct (R.action.comap η).subspaces _ _ ⊥ (naming D η) [] _
    solve hk bot_le (by rwa [sup_eq_right.mpr bot_le]) ?_
  intro t ht
  rw [he t ht,shifted_goal,mixedSet_eq _ a (scalars D η R)]
  rfl

end Chart

end Mixed
end GI.LogSquared.Positions
end

