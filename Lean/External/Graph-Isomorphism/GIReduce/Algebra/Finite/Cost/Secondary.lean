module

public import GIReduce.Algebra.Finite.Cost.Model

@[expose] public section

/-!
# The commuting and bounded-width subroutines

A commuting recursion drops dimension at each split. A narrow recursion
spends one visit on a width test. Below the width it restarts the main
procedure. Its upper branch drops dimension without changing the width.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Model

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {D extra rate H : ℕ} {E : Engine.{u,v} p P D extra} (M : Model E rate H)
    (t : Tariff.{u,v} p P rate) (σ : Selector.{u,v} p P)

def abelian (N : Frame.{u,v} p P) (x : E.Job N) (hn : 0 < N.dimension)
    (hD : N.dimension ≤ D) (ha : N.Abelian) :
    Report rate (E.abelian σ N x hn hD ha).work (N.dimension+H) := by
  rw [Engine.abelian]
  cases σ.abelian N hn ha with
  | base h =>
    change Report rate (E.scalar N x h).work _
    rw [M.scalar]
    exact (Report.leaf (t.simple N hn ha)).relax (by omega)
  | cut C =>
    refine (Report.visit ?_ (t.simple N hn ha)).relax (h := N.dimension-1+H+1) (by omega)
    refine M.split N x hD C _ _ _ _ _ (by omega) ?_ ?_
    · intro R y
      exact (abelian R.frame y (R.dimension.symm ▸ C.lower_pos)
        (R.dimension.le.trans (C.lower_lt.le.trans hD))
        (R.abelian (C.lower_abelian ha))).relax (by
          have := R.dimension.trans_lt C.lower_lt
          omega)
    · intro R y
      exact (abelian R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD))
        (R.abelian (C.upper_abelian ha))).relax (by
          have := R.dimension.trans_lt C.upper_lt
          omega)
termination_by N.dimension
decreasing_by
  · exact R.dimension.trans_lt C.lower_lt
  · exact R.dimension.trans_lt C.upper_lt

def narrow (k : ℕ)
    (small : ∀ N, ∀ x, 0 < N.dimension → N.dimension ≤ k → N.dimension ≤ D →
      Result (E.hits N x) extra (N.dimension^30))
    (bill : ∀ N x h₁ h₂ h₃,
      Report rate (small N x h₁ h₂ h₃).work (4*N.dimension+H+1))
    (N : Frame.{u,v} p P) (x : E.Job N) (hn : 0 < N.dimension) (hD : N.dimension ≤ D)
    (B : N.Family k) :
    Report rate (E.narrow k small N x hn hD B).work (N.dimension+3*k+H+2) := by
  rw [Engine.narrow]
  split
  · rename_i hs
    exact ((bill N x hn hs hD).visit (t.narrow N k B)).relax (by omega)
  · rename_i hs
    let C := B.cut (Nat.lt_of_not_ge hs)
    refine Report.visit ?_ (t.narrow N k B)
    refine M.split N x hD C _ _ _ _ _ (by omega) ?_ ?_
    · intro R y
      have ht := R.dimension.le.trans (B.cut_small _)
      exact (bill R.frame y (R.dimension.symm ▸ C.lower_pos) ht
        (R.dimension.le.trans (C.lower_lt.le.trans hD))).relax (by omega)
    · intro R y
      exact (narrow k small bill R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD)) (R.preserve (B.upper C))).relax (by
          have := R.dimension.trans_lt C.upper_lt
          omega)
termination_by N.dimension
decreasing_by exact R.dimension.trans_lt C.upper_lt

end GI.FiniteAlgebra.Dispatch.Cost.Model
