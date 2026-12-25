module

public import GIReduce.Position.Budget.Outer

@[expose] public section

/-!
# Restoring exact transport after the outer subset computation

This combines the mixed tests with the actual table dialogue. The final
selection is existential. A constructive choice of the small-index
solvable subgroup and execution of its linear requests are separate tasks.
-/

noncomputable section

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

open WreathAction GI.FiniteAlgebra Module

variable {P : Type*} [Fintype P] [DecidableEq P] [DecidableEq L]
    (R : Domain (w.comp η) P) {n m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F C)

include hp hc in
theorem outer_restore [Finite H] [Finite F]
    (hbudget : A.scheme = .budget) (hw : Function.Injective w) (hη : Function.Injective η)
    (ht : 0 < t) (hd : Fintype.card X ≤ 2^t)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t) :
    match (((outerSolver η p d s hs).run c).run f) with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some q => Verified x y η R d.points b a D t q := by
  have hb : A.scheme = .full → DoubleTest := by simp [hbudget]
  have hq := A.outer_exact x y E η p hp d s hs c f hc
  generalize (((outerSolver η p d s hs).run c).run f) = q at hq ⊢
  have h := A.restore_optional_for x y E η R d.points b a hb hw hη ht hd hl d.full q hq
  cases q <;> exact h

end GI.Position.Batches.Family
