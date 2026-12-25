module

public import GIMachine.Auxiliary.SingleExponential.Projection.Board

@[expose] public section

/-!
# Forward iteration of independent projection

An emitted report is kept unchanged. At the end of the allotted
rounds an unreported state is stable and admits the cyclic unit test.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected

namespace Board

variable (q : Board)

abbrev Place := q.Current ⊕ q.Report

def step (R : q.Current) : q.Place :=
  (R.round q.d q.b q.a.2 q.c.2 q.hl q.hr).elim Sum.inr (fun T => .inl T.val)

def move : q.Place → q.Place := Sum.elim q.step Sum.inr

theorem still (z : q.Report) (k : ℕ) : q.move^[k] (.inr z) = .inr z :=
  Function.iterate_fixed (f := q.move) (x := Sum.inr z) rfl k

def Agrees (z : q.Report) : q.Place → Prop
  | .inr t => t = z
  | .inl R => ∃ hs : R.stage.Stable, R.finish q.d q.b q.a.2 hs = z

theorem agrees (R : q.Current) (k : ℕ) (hs : (Stage.next^[k] R.stage).Stable) :
    q.Agrees (R.run q.d q.b q.a.2 q.c.2 q.hl q.hr k hs).1 (q.move^[k] (.inl R)) := by
  induction k generalizing R with
  | zero =>
    rw [State.run]
    exact ⟨hs,rfl⟩
  | succ k ih =>
    rw [State.run,Function.iterate_succ_apply]
    change q.Agrees _ (q.move^[k] (q.step R))
    unfold step
    split
    · next t ht =>
        rw [ht,Sum.elim_inl,q.still]
        rfl
    · next T hT =>
        rw [hT,Sum.elim_inr]
        exact ih _ (R.route T.property hs)

abbrev last := q.move^[2*q.n] (.inl q.initial)

theorem final_agrees : q.Agrees q.project q.last :=
  q.agrees q.initial (2*q.n) (q.initial.cap q.b)

theorem final_report (z : q.Report) (hz : q.last = .inr z) : z = q.project :=
  show q.Agrees q.project (.inr z) from hz ▸ q.final_agrees

theorem final_state (R : q.Current) (hR : q.last = .inl R) :
    ∃ hs : R.stage.Stable, R.finish q.d q.b q.a.2 hs = q.project :=
  show q.Agrees q.project (.inl R) from hR ▸ q.final_agrees

end Board

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
