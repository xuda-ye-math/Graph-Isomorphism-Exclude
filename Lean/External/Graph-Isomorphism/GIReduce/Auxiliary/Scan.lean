module

public import GIReduce.Auxiliary.Listing

@[expose] public section

/-!
# A complete answer on a bounded auxiliary group

Test the listed representatives by the linear unit calculation.
Merge the successful singleton cosets and shorten their generators.
This is a base algorithm. The order bound alone gives a factorial
worst case if applied without first restricting the group.
-/

noncomputable section

namespace GI.Auxiliary

open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u w

variable {F : Type w} {S X : Type} {V C : Type u} [Field F] [Group S]
  [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V]

namespace Input

variable (q : Input F S X V C)

variable [DecidableEq F] {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F)

def check (g : S) := (q.D.correction e q.a q.b q.source q.target g).isSome

theorem check_iff (g : S) : q.check e g ↔ g ∈ q.solutions :=
  q.D.correction_iff _ _ _ _ _ _

variable [Fintype X] [DecidableEq X] [DecidableEq S]

def successes : List (GeneratorCoset S) :=
  (q.listing.filter (q.check e)).map fun g => ⟨[],g⟩

theorem successes_length : (q.successes e).length ≤ q.count := by
  rw [successes,List.length_map]
  exact (List.length_filter_le _ _).trans q.listing_length

omit [DecidableEq S] in
private theorem point (g h : S) : h ∈ (⟨[],g⟩ : GeneratorCoset S).solutions ↔ h = g := by
  change h * g⁻¹ ∈ listGroup ([] : List S) ↔ _
  simp [listGroup,mul_inv_eq_one]

theorem successes_eq : (⋃ a ∈ q.successes e, a.solutions) = q.solutions := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨a,ha,hg⟩
    obtain ⟨h,hs,rfl⟩ := List.mem_map.mp ha
    rw [(point h g).mp hg]
    exact (q.check_iff e _).mp (List.mem_filter.mp hs).2
  · intro h
    exact ⟨⟨[],g⟩,List.mem_map.mpr ⟨g,List.mem_filter.mpr
      ⟨q.listed g,(q.check_iff e g).mpr h⟩,rfl⟩,(point g g).mpr rfl⟩

def scan : q.Reply :=
  let : Finite S := q.finite_group
  let a := GeneratorCoset.mergeSuccesses (q.successes e)
  ⟨BudgetTest.shorten q.member a,(BudgetTest.shorten_exact q.member q.member_spec a).trans
    ((GeneratorCoset.mergeSuccesses_correct _ ((q.successes_eq e).symm ▸ q.ternary)).trans
      (q.successes_eq e)),BudgetTest.shorten_limit q.member q.member_spec a⟩

end Input

def scanSolver [DecidableEq F] {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) : Solver.{u,w} F := fun q => q.scan e

end GI.Auxiliary
