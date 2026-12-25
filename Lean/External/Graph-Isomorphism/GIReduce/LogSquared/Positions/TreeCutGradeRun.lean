module

public import GIReduce.LogSquared.Positions.TreeCutGradeCompare

@[expose] public section

/-!
# Adaptive traversal of the Jacobson filtration with additive prime dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

variable {p : ℕ} [Fact p.Prime] [Finite K] [DecidableEq K] [Group.IsSolvable S]
    {P : Type} [Fintype P] [DecidableEq P] (D : Domain K P)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p f.ker)

variable {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
    (u : Supply (ZMod p) K)
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {A F Z : Type} [Ring A] [Field F] [Finite F] [Algebra (ZMod p) F] [Algebra F A]
    [AddCommGroup Z] [Module A Z] [Module F Z] [IsScalarTower F A Z]
    [FiniteDimensional F Z]
variable (U : Blocks.Sections.Cover A F G Z) (x y : Z) (b : Graded U x y p)
    (z : ∀ t, GradeTools (b t) K) (s : Passive.Seeds G)

def afterGrade {n : ℕ} (hn : n < finrank F A) (a : Stack.Reply (U.solutionsAt x y n)) :
    On (gradesNet f U x y b) (U.solutionsAt x y (n+1))
      (finrank (ZMod p) F * gradeDim A Z F n) := by
  cases he : a.answer with
  | none => exact ⟨.done ⟨none,U.no_next x y a he,fun _ h => by contradiction⟩,
      fun _ => Nat.zero_le _⟩
  | some c => exact atTicket f D l hl hp j hj u U x y b z (U.ticket x y hn a c he)

def runGrades (n : ℕ) (hn : n ≤ finrank F A) :
    On (gradesNet f U x y b) (U.solutionsAt x y n)
      (finrank (ZMod p) F * ∑ i ∈ Finset.range n, gradeDim A Z F i) := by
  induction n with
  | zero =>
    have he : U.solutionsAt x y 0 = Set.univ := U.approx_zero _ _
    rw [he]
    exact ⟨.done (allLabels s),fun _ => Nat.zero_le _⟩
  | succ n ih =>
    let a := ih (Nat.le_of_succ_le hn)
    let k := afterGrade f D l hl hp j hj u U x y b z hn
    refine ⟨a.program.bind (fun r => (k r).program),fun r => ?_⟩
    rw [Query.requests_bind,List.map_append,List.sum_append,Finset.sum_range_succ,mul_add]
    exact Nat.add_le_add (a.bound r) ((k _).bound r)

def completeGrades [Module.Finite F A] :
    On (gradesNet f U x y b)
      {g | U.move (Submodule.span A {x}) g = Submodule.span A {y}}
      (finrank (ZMod p) F * finrank F Z) :=
  rename (widen (runGrades f D l hl hp j hj u U x y b z s (finrank F A) le_rfl)
    (Nat.mul_le_mul_left _ (grade_all A Z F).le)) (U.approx_end _ _)

end Cut

end Mixed
end GI.LogSquared.Positions
end

