module

public import GIReduce.Algebra.Finite.Cost.Secondary

@[expose] public section

/-!
# Depth of the main recursion

The width in the bounded-width branch is strictly below the current
dimension. This pays for the transition into the narrow routine and
the subsequent return to the main procedure. Coset branches operate
on siblings and contribute their maximum depth.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Model

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {D extra rate H : ℕ} {E : Engine.{u,v} p P D extra} (M : Model E rate H)
    (t : Tariff.{u,v} p P rate) (σ : Selector.{u,v} p P)

def positive (N : Frame.{u,v} p P) (x : E.Job N)
    (hn : 0 < N.dimension) (hD : N.dimension ≤ D) :
    Report rate (E.positive σ N x hn hD).work (4*N.dimension+H+1) := by
  rw [Engine.positive]
  refine Report.visit ?_ (t.search N hn)
  cases σ.choose N hn with
  | cut C =>
    refine M.split N x hD C _ _ _ _ _ (by omega) ?_ ?_
    · intro R y
      exact (positive R.frame y (R.dimension.symm ▸ C.lower_pos)
        (R.dimension.le.trans (C.lower_lt.le.trans hD))).relax (by
          have := R.dimension.trans_lt C.lower_lt
          omega)
    · intro R y
      exact (positive R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD))).relax (by
          have := R.dimension.trans_lt C.upper_lt
          omega)
  | commuting s hi ha =>
    refine branches N s hi (E.closed N x) _ ?_
    intro w
    exact (M.abelian t σ (N.restrict s) (E.branch N x s w) hn hD ha).relax (by
      rw [Frame.restrict_dimension]
      omega)
  | blocks s m hm hi B =>
    refine branches N s hi (E.closed N x) _ ?_
    intro w
    refine (M.narrow t (N.dimension/m) (fun L y h₁ _ h₃ => E.positive σ L y h₁ h₃)
      ?_ (N.restrict s) (E.branch N x s w) hn hD B).relax ?_
    · intro L y h₁ h₂ h₃
      exact positive L y h₁ h₃
    · have := Nat.div_lt_self hn hm
      rw [Frame.restrict_dimension]
      omega
termination_by N.dimension
decreasing_by
  · exact R.dimension.trans_lt C.lower_lt
  · exact R.dimension.trans_lt C.upper_lt
  · exact h₂.trans_lt (Nat.div_lt_self hn hm)

theorem relaxed {G : Type*} [Group G] {S : Set G} {a b : ℕ}
    (r : Result S extra a) (h : a ≤ b) : (r.relax h).work = r.work := rfl

def solve (N : Frame.{u,v} p P) (x : E.Job N) (hD : N.dimension ≤ D) :
    Report rate (E.solve σ N x hD).work (4*N.dimension+H+2) := by
  rw [Engine.solve]
  split
  · rename_i hn
    rw [relaxed]
    exact (M.positive t σ N x hn hD).visit (free rate)
  · rename_i hn
    have h := Nat.eq_zero_of_not_pos hn
    rw [relaxed]
    rw [M.zero]
    exact (Report.leaf (t.zero N h)).relax (by omega)

end GI.FiniteAlgebra.Dispatch.Cost.Model
