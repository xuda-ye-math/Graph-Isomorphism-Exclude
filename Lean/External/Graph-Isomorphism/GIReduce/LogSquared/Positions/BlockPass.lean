module

public import GIReduce.LogSquared.Positions.BlockStepCost

@[expose] public section

/-!
# Pass to the next quotient only after success and stop issuing requests on failure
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

variable (x y : Z)
open GI.FiniteAlgebra.Transport

open Coupling FrameTree.Levels
variable [FiniteDimensional k Z]

namespace Factory
variable {U x y} {b : ℕ} (D : U.Factory x y b) (f : ∀ q, D.Answer q)
variable [Finite G]

def extend {j : ℕ} (hj : j < finrank k A) (r : Stack.Reply (U.solutionsAt x y j)) :
    Query D.Answer (Stack.Reply (U.solutionsAt x y (j+1))) :=
  match he : r.answer with
  | none => .done ⟨none,U.no_next x y r he,by simp [BudgetTest.Short]⟩
  | some c => D.step (U.ticket x y hj r c he)

theorem silent {j : ℕ} (hj : j < finrank k A) (r : Stack.Reply (U.solutionsAt x y j))
    (he : r.answer = none) :
    (D.extend hj r).requests f = [] ∧ ((D.extend hj r).run f).answer = none := by
  unfold extend
  split
  · exact ⟨rfl,rfl⟩
  · rename_i _ hh
    rw [he] at hh
    contradiction

theorem extend_price {j : ℕ} (hj : j < finrank k A) (r : Stack.Reply (U.solutionsAt x y j)) :
    let ds := ((D.extend hj r).requests f).map D.dim
    squares ds ≤ (b+4)*(gradeDim A Z k j)^2 ∧
      ∀ n ∈ ds, n ≤ finrank k Z := by
  unfold extend
  split
  · exact ⟨Nat.zero_le _,by simp [Query.requests]⟩
  · rename_i c he
    exact D.step_price f (U.ticket x y hj r c he)

def sweep : (j : ℕ) → j ≤ finrank k A →
    Query D.Answer (Stack.Reply (U.solutionsAt x y j))
  | 0, _ => .done D.initial
  | j+1, h => (sweep j (Nat.le_of_succ_le h)).bind (D.extend h)

def solve [Module.Finite k A] :
    Query D.Answer (Stack.Reply {g | U.move (Submodule.span A {x}) g = Submodule.span A {y}}) :=
  (D.sweep (finrank k A) le_rfl).bind fun r =>
    .done ⟨r.answer,r.sound.trans (U.approx_end _ _),r.short⟩

end Factory

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

