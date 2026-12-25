module

public import GIReduce.Table.Subset.Roster
public import GIReduce.Position.Batches.Table

@[expose] public section

/-!
# Solving the outer batch table

Use the subset action on the original positions. The input may list any
invariant family of batches in any order. This construction needs neither
faithfulness on the rows nor an oracle for general orbit tables.
-/

namespace GI.Position.Batches.Family

open Tables GI.FiniteAlgebra.Transport Coupling

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {G X L : Type} [Group G] [Group L] [DecidableEq X] [Fintype X]
  {D : Context F H V C} {w : H →* Wreath G X} {t : ℕ}
  (A : Family D w t) (x y : V) (E : A.Choices x) (η : L →* H)
  (p : Roster ((subsets w).comap η)) (hp : ∀ B, B ∈ p.points ↔ B ∈ A.batches)
  (d : Tables.Subset.Domain X) (s : List L) (hs : listGroup s = ⊤)
  (c : Tables.Subset.Cells L p.Index)
  (f : ∀ q : Pair L, q.Reply)
  (hc : ∀ i j, answers (c i j) = A.cell x y E η (p.atRow i) (p.atRow j))

def outerSolver : Tables.Subset.Solver p.action :=
  (Tables.Subset.subsets (RightAction.ofPerm (positionImage w η)) d s hs).roster p s hs

include hp hc in
theorem outer_exact :
    answers (((outerSolver η p d s hs).run c).run f) = A.relaxed x y E η := by
  have h : Tables.Subset.meaning c = p.restrict (A.cell x y E η) :=
    funext fun i => funext fun j => hc i j
  have h' := (p.compatible (A.compatible x y E η)).ternary
  rw [← h] at h'
  rw [(outerSolver η p d s hs).exact _ h',h]
  ext g
  rw [p.restrict_iff]
  exact forall_congr' fun B => imp_congr_left (hp B)

theorem outer_count :
    (((outerSolver η p d s hs).run c).requests f).length ≤ 2^(20*Fintype.card X+7) :=
  (outerSolver η p d s hs).count c f

theorem outer_short :
    BudgetTest.Short (((outerSolver η p d s hs).run c).run f) :=
  (outerSolver η p d s hs).short c f

end GI.Position.Batches.Family
