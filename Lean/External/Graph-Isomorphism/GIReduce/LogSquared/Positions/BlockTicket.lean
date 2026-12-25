module

public import GIReduce.LogSquared.Positions.BlockShrink

@[expose] public section

/-!
# Only a successful short coset below the final depth starts another grade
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

abbrev solutionsAt (j : ℕ) := U.approx (Submodule.span A {x}) (Submodule.span A {y}) j

omit [Algebra k A] [IsScalarTower k A Z] in
theorem antitone (j : ℕ) : U.solutionsAt x y (j+1) ⊆ U.solutionsAt x y j := by
  intro g hg
  let B := stage A Z (j+1)
  let C := stage A Z j
  have hh (P : Submodule A Z) : P ⊔ B ⊔ C = P ⊔ C := by
    rw [sup_assoc, sup_eq_right.mpr (show B ≤ C from decreasing A Z j)]
  change U.move _ _ ⊔ B = _ ⊔ B at hg
  change U.move _ _ ⊔ C = _ ⊔ C
  rw [← hh, hg, hh]

structure Ticket where
  depth : ℕ
  remaining : depth < finrank k A
  coset : GeneratorCoset G
  exactSet : coset.solutions = U.solutionsAt x y depth
  short : 2^coset.generators.length ≤ Nat.card G

omit [Algebra k A] [IsScalarTower k A Z] in
theorem no_next {j : ℕ} (r : Stack.Reply (U.solutionsAt x y j)) (he : r.answer = none) :
    (∅ : Set G) = U.solutionsAt x y (j+1) := by
  have hs := r.sound
  rw [he] at hs
  exact (Set.eq_empty_of_subset_empty ((U.antitone x y j).trans hs.ge)).symm

def ticket {j : ℕ} (hj : j < finrank k A) (r : Stack.Reply (U.solutionsAt x y j))
    (c : GeneratorCoset G) (he : r.answer = some c) : U.Ticket x y :=
  ⟨j,hj,c,by have hs := r.sound; rw [he] at hs; exact hs,r.short c he⟩

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

