module

public import GIReduce.Algebra.Finite.Cost.Bounds.Schedule

@[expose] public section

/-!
# Charging commuting and bounded-width calls

Quotient families keep their original size. The selected cut is small
even after a restriction to the first endpoint stabilizer. Both budgets
return to the main solver only with the required generator reserve.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Schedule

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {D extra H : ℕ} {E : Engine.{u,v} p P D extra} {c : Capacity P}
    {T : Rates.{u,v} p c} (S : Schedule E T H)

def abelian (N : Frame.{u,v} p P) (x : E.Job N) (hn : 0 < N.dimension)
    (hD : N.dimension ≤ D) (ha : N.Abelian) (e : Fits c N (N.dimension+H)) (hx : S.valid N x) :
    Ticket T (E.abelian (effective p P) N x hn hD ha) (N.dimension+H) := by
  rw [Engine.abelian]
  refine ⟨?_,shortened _⟩
  have hs : Frame.SimpleChoice.fits N ((effective p P).abelian N hn ha) := N.abelian_fits hn ha
  cases he : (effective p P).abelian N hn ha with
  | base h =>
    change Report _ (E.scalar N x h).work _
    rw [S.scalar]
    exact (Report.leaf (plus (T.simple e ha) (S.fees N x h hx _ e))).relax (by omega)
  | cut C =>
    rw [he] at hs
    let d := N.dimension-1+H
    have hd : d+1 = N.dimension+H := by unfold d; omega
    refine (S.split N x hD C _ _ _ _ d (by unfold d; omega)
      (e.weaken hd.le) hx hs (T.simple e ha) ?_ ?_).relax hd.le
    · intro R y er hy
      have ht : R.frame.dimension + H ≤ d := by
        have := R.dimension.trans_lt C.lower_lt
        omega
      exact (abelian R.frame y (R.dimension.symm ▸ C.lower_pos)
        (R.dimension.le.trans (C.lower_lt.le.trans hD))
        (R.abelian (C.lower_abelian ha)) (er.weaken ht) hy).relax R.dimension.le ht
    · intro R y er hy
      have ht : R.frame.dimension + H ≤ d := by
        have := R.dimension.trans_lt C.upper_lt
        omega
      exact (abelian R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD))
        (R.abelian (C.upper_abelian ha)) (er.weaken ht) hy).relax R.dimension.le ht
termination_by N.dimension
decreasing_by
  · exact R.dimension.trans_lt C.lower_lt
  · exact R.dimension.trans_lt C.upper_lt

def narrow (k : ℕ)
    (small : ∀ N, ∀ x, 0 < N.dimension → N.dimension ≤ k → N.dimension ≤ D →
      Result (E.hits N x) extra (N.dimension^30))
    (bill : ∀ N x h₁ h₂ h₃, Fits c N (4*N.dimension+H+1) → S.valid N x →
      Ticket T (small N x h₁ h₂ h₃) (4*N.dimension+H+1))
    (N : Frame.{u,v} p P) (x : E.Job N) (hn : 0 < N.dimension) (hD : N.dimension ≤ D)
    (B : N.Family k) (hb : FamilySize c B) (e : Fits c N (N.dimension+3*k+H+2)) (hx : S.valid N x) :
    Ticket T (E.narrow k small N x hn hD B) (N.dimension+3*k+H+2) := by
  rw [Engine.narrow]
  split
  · rename_i hs
    let t := bill N x hn hs hD (e.weaken (by omega)) hx
    exact ⟨(t.report.visit (plus (T.narrow e B hb) (free _))).relax (by omega),t.short⟩
  · rename_i hs
    let C := B.cut (Nat.lt_of_not_ge hs)
    refine ⟨S.split N x hD C _ _ _ _ _ (by omega) e hx (hb.cut _) (T.narrow e B hb) ?_ ?_,
      shortened _⟩
    · intro R y er hy
      have ht := R.dimension.le.trans (B.cut_small _)
      have hd : 4*R.frame.dimension + H + 1 ≤ N.dimension + 3*k + H + 1 := by omega
      exact (bill R.frame y (R.dimension.symm ▸ C.lower_pos) ht
        (R.dimension.le.trans (C.lower_lt.le.trans hD)) (er.weaken hd) hy).relax
        ((Engine.pay ht).trans (Nat.mul_le_mul_right _ R.dimension.le)) hd
    · intro R y er hy
      have hd : R.frame.dimension+3*k+H+2 ≤ N.dimension+3*k+H+1 := by
        have := R.dimension.trans_lt C.upper_lt
        omega
      exact (narrow k small bill R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD)) (R.preserve (B.upper C))
        ((hb.upper C).preserve R) (er.weaken hd) hy).relax
          (Nat.mul_le_mul_right _ R.dimension.le) hd
termination_by N.dimension
decreasing_by exact R.dimension.trans_lt C.upper_lt

end GI.FiniteAlgebra.Dispatch.Cost.Schedule
