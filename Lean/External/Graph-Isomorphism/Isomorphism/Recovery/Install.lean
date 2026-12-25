module

public import Isomorphism.Recovery.Transfer
public import Isomorphism.LogSquared.Evaluator
public import GITheory.Bound.LogSquared.Scale

@[expose] public section

/-!
# Full answers at both rates, conditional on the corresponding clean service
-/

namespace GI.Recovery

variable {p : RAM.Program} {a b : ℕ}

theorem Service.single (h : Service p (fun n d => 2^(a*d) * (n+2)^b)) :
    ∃ (q : RAM.Program) (e f : ℕ), ∀ n d (G H : SimpleGraph (Fin n)) w,
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      FullAnswers q G H w (2^(e*d) * (n+2)^f) := by
  apply h.transfer id a (a*3+3*b+3)
  intro n d j hj
  have hm := rate_mono id a b (d+3) hj
  exact hm.trans ((Nat.le_mul_of_pos_left _ (show 0 < 1+2*n*n by omega)).trans
    (LogSquaredBudget.single_batch a b n d))

theorem Service.logSquared (h : Service p (LogSquaredBudget a b)) :
    UniformLogSquaredFullGI :=
  h.transfer (fun d => Nat.clog 2 (d+2)^2) (9*a) (3*b) fun n d _ hj =>
    (LogSquaredBudget.mono hj le_rfl).trans (LogSquaredBudget.query a b n d)

theorem Service.joint (h : Service p (LogSquaredBudget a b)) :
    ∃ q e f, FullBound q e f ∧ LogSquared.Measured q e f :=
  LogSquared.joint h.logSquared

end GI.Recovery
