module

public import GIReduce.Auxiliary.SingleExponential.Correction
public import GIReduce.Algebra.Finite.Transport.Result

@[expose] public section

/-!
# A transversal of one-span requests

Each translated subproblem returns its own compressed coset. Nothing
relates the generator order or the choice of representative across
different tails. Their union is compressed in the original group.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch GI.Position

universe u w
variable {F : Type w} {V C : Type u} {G X K Y : Type}
  [Field F] [Group G] [Group K] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]

structure Split (q : Input F G X V C) (K Y : Type) [Group K] where
  f : K →* G
  tails : List G
  coverage : ∀ g, ∃ r ∈ tails, ∃ k, f k * r = g
  child : G → Input F K Y V C
  spec : ∀ r k, k ∈ (child r).solutions ↔ f k * r ∈ q.solutions

namespace Split

variable {q : Input F G X V C} (s : Split q K Y)
  (run : ∀ r, (s.child r).Reply)

def placed (r : G) := Result.shift s.f r (run r).answer

def responses := s.tails.map (s.placed run)

theorem union : (⋃ a ∈ s.responses run, answers a) = q.solutions := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨a,ha,hg⟩
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    rw [placed,Result.shift_exact,(run r).sound] at hg
    obtain ⟨k,hk,rfl⟩ := hg
    exact (s.spec r k).mp hk
  · intro hg
    obtain ⟨r,hr,k,rfl⟩ := s.coverage g
    refine ⟨s.placed run r,List.mem_map_of_mem hr,?_⟩
    rw [placed,Result.shift_exact,(run r).sound]
    exact ⟨k,(s.spec r k).mpr hg,rfl⟩

def combined := GeneratorCoset.merge (s.responses run)

theorem exact : answers (s.combined run) = q.solutions :=
  (GeneratorCoset.merge_correct _ ((s.union run).symm ▸ q.ternary)).trans (s.union run)

variable [Fintype X] [DecidableEq X] [DecidableEq G]

def merge : q.Reply :=
  let : Finite G := q.finite_group
  ⟨BudgetTest.shorten q.member (s.combined run),
    (BudgetTest.shorten_exact _ q.member_spec _).trans (s.exact run),
    BudgetTest.shorten_limit _ q.member_spec _⟩

end Split
end GI.Auxiliary.SingleExponential
