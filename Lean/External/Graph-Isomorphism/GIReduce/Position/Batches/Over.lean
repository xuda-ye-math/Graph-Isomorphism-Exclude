module

public import GIReduce.Position.Budget.Child

@[expose] public section

/-!
# Recursive replies over an actual subgroup

The child keeps the full complementary projective action and algebra.
Only the solution coset and its generators are restricted to the actual
recursive group. The short answer bound therefore uses that group.
-/

namespace GI.Position.BudgetTest.Child

open GI.FiniteAlgebra.Transport

variable {F H V T : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V] [Group T]
  (ψ : T →* H) (q : Child F H V)

structure Over where
  answer : Option (GeneratorCoset T)
  sound : answers answer = ψ ⁻¹' q.solutions
  short : Short answer

theorem over_ternary : TernaryClosed (ψ ⁻¹' q.solutions) := by
  intro g h k hg hh hk
  change ψ (g*h⁻¹*k) ∈ q.solutions
  rw [map_mul,map_mul,map_inv]
  exact q.ternary hg hh hk

theorem over_exists [Finite T] : Nonempty (Over ψ q) := by
  obtain ⟨a,ha,hs⟩ := short_answer (over_ternary ψ q)
  exact ⟨a,ha,hs⟩

def Over.project (a : Over ψ q) : Option (GeneratorCoset H) :=
  a.answer.map (GeneratorCoset.project ψ)

theorem Over.project_iff (a : Over ψ q) (v : T) :
    ψ v ∈ answers (a.project ψ q) ↔ ψ v ∈ q.solutions := by
  have he : answers (a.project ψ q) = ψ '' answers a.answer := by
    rw [project]
    cases a.answer with
    | none => exact (Set.image_empty _).symm
    | some b => exact b.project_correct _
  rw [he,a.sound]
  exact ⟨fun ⟨u,hu,h⟩ => h ▸ (show ψ u ∈ q.solutions from hu),fun h => ⟨v,h,rfl⟩⟩

end GI.Position.BudgetTest.Child
