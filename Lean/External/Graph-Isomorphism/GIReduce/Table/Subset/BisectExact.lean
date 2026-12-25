module

public import GIReduce.Table.Subset.Bisect

@[expose] public section

/-!
# Exact point-table matching for every valid intersection service
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (c : Cells G X)
  (f : ∀ q : Pair G, q.Reply)

omit [Fintype X] in
theorem split_exact (ht : Rectangle (meaning c)) (next : Finset X → Finset X → Plan G (Result G))
    (m : ℕ) (ih : Accurate ρ c next f m) (I J : Finset X) (hi : 2 ≤ I.card)
    (hm : I.card ≤ m+1) :
    answers ((split d next I J).run f) = Exact ρ (meaning c) I J := by
  have h := pieces_exact ρ d c next f m ih I J hi hm
  dsimp only at h
  have hc := (exact_rectangle ρ (meaning c) ht).entry I J
  rw [← h] at hc
  rw [split,Query.run_bind,Query.run]
  exact (GeneratorCoset.merge_correct _ hc).trans h

theorem bisect_exact (hs : listGroup s = ⊤) (ht : Rectangle (meaning c)) (m : ℕ) :
    Accurate ρ c (bisect ρ d s c (m+1)) f m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I J hI
    rw [bisect]
    split
    next e =>
      split
      next h =>
        have hj := e.symm.trans h
        rw [Finset.card_eq_zero.mp h,Finset.card_eq_zero.mp hj,Query.run,whole_correct hs,exact_empty]
      next h =>
        split
        next he =>
          rw [atom_exact _ _ hs]
          exact congrArg₂ (Exact ρ (meaning c)) (Domain.single_eq I he).symm
            (Domain.single_eq J (e.symm.trans he)).symm
        next he =>
          have hm : 0 < m := by omega
          have hh : m = m-1+1 := by omega
          have ha := ih (m-1) (by omega)
          conv at ha => arg 3; arg 5; rw [← hh]
          exact split_exact ρ d c f ht _ (m-1) ha I J (by omega) (by omega)
    next h =>
      apply Eq.symm
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ he => h (exact_card _ _ _ _ he)

end GI.Tables.Subset
