module

public import GIReduce.LogSquared.Positions.TreeDualImageGrade

@[expose] public section

/-!
# Add the dimensions along the actual short-circuiting sequence of grades
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open GI.LogSquared.Classical.Natural
variable {K L B : Type} [Group K] [Group L] [Group B] (f : K →* L)
    (δ : K →* B) {p M : ℕ} [Fact p.Prime] (lay : ImageLayer f δ p M)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    {P : Type} [Fintype P] [DecidableEq P] [DecidableEq K] (D : Domain K P)
    [Finite K] (send : Packets p f R fee) (leaf : Cut.AffineBase (ZMod p) K R fee)
    {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
open Cut
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {A F Z : Type} [Ring A] [Field F] [Finite F] [Algebra (ZMod p) F] [Algebra F A]
    [AddCommGroup Z] [Module A Z] [Module F Z] [IsScalarTower F A Z]
    [FiniteDimensional F Z]
    (U : Blocks.Sections.Cover A F G Z) (x y : Z) (b : Cut.Graded U x y p)
include lay hj

def imageGrades (n : ℕ) (hn : n ≤ finrank F A) :
    Cut.Plan R fee (U.solutionsAt x y n)
      (M^3 * finrank (ZMod p) F * ∑ i ∈ Finset.range n, gradeDim A Z F i) := by
  induction n with
  | zero =>
    have he : U.solutionsAt x y 0 = Set.univ := U.approx_zero _ _
    rw [he]
    exact ⟨.done (allLabels (shortSeeds G)),fun _ => Nat.zero_le _⟩
  | succ n ih =>
    let a := ih (Nat.le_of_succ_le hn)
    let k := afterTicket f δ lay D send leaf j hj U x y b hn
    refine ⟨a.program.bind (fun r => (k r).program),fun r => ?_⟩
    rw [Query.requests_bind,List.map_append,List.sum_append,Finset.sum_range_succ,mul_add]
    exact Nat.add_le_add (a.bound r) ((k _).bound r)

def imageAll [Module.Finite F A] :
    Cut.Plan R fee {g | U.move (Submodule.span A {x}) g = Submodule.span A {y}}
      (M^3 * (finrank (ZMod p) F * finrank F Z)) := by
  rw [← Nat.mul_assoc]
  exact Cut.rename (Cut.widen (imageGrades f δ lay D send leaf j hj U x y b (finrank F A) le_rfl)
    (Nat.mul_le_mul_left _ (grade_all A Z F).le)) (U.approx_end _ _)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

