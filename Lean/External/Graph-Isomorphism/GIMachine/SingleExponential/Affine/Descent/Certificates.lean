module

public import GIMachine.Quartic.Affine.Descent.Certificates
public import GIMachine.SingleExponential.Affine.Descent.Actions
public import GIMachine.SingleExponential.Affine.Descent.Machine
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIMachine.SingleExponential.Affine.Descent.Width
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Local trace certificates for quotient and residual recursion
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} (D : ∀ d, Procedures d i)

def SingleExponentialCert (z : Positive i) (r : z.x.Reply) (n : ℕ) :=
  Trace (singleExponentialProgram D z.d z.singleExponentialCap) (width z.singleExponentialCap) (fresh z.input)
    (Solvable.reply z.u r.answer) [] (3*n)

theorem Leaf.singleExponentialCert (z : Leaf i) (he : ((D z.d).select z.M z.h z.hn).1 = .inr ⟨z.hs⟩) :
    SingleExponentialCert D z.toPositive ((D z.d).simple z.x z.h z.hn z.hs).1 1 :=
  (Trace.done z.fresh_size_singleExponential (z.singleExponentialSolve D he)).raise (by decide)

theorem Upper.singleExponentialNo (w : Upper i) (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C)
    (a : w.task.x.Reply) (hu : a.answer = none) {n : ℕ} (child : SingleExponentialCert D w.task a n)
    (empty : (w.z.x.quotient w.C).solutions = ∅) :
    SingleExponentialCert D w.z (w.z.x.noQuotient w.C empty) (1+n) := by
  have ret := reply_size_singleExponential w.task.toProblem a w.saved_size_singleExponential
  unfold SingleExponentialCert at child
  rw [hu] at child ret
  have call := Trace.call w.z.fresh_size_singleExponential (push_size w.saved_size_singleExponential) (w.singleExponentialCall D he) child
    (Trace.done ret (w.singleExponentialAbsent D))
  exact call.raise (by omega)

theorem Residual.singleExponentialYes (w : Residual i)
    (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C)
    (a : w.toUpper.task.x.Reply) (hu : a.answer = some w.b) (b : w.task.x.Reply)
    {n m : ℕ} (up : SingleExponentialCert D w.toUpper.task a n) (down : SingleExponentialCert D w.task b m) :
    SingleExponentialCert D w.z (w.z.x.restore w.C w.b w.hb b) (1+n+m) := by
  let r : Restore i := ⟨w,b⟩
  have upper := reply_size_singleExponential w.toUpper.task.toProblem a w.toUpper.saved_size_singleExponential
  have lower := reply_size_singleExponential w.task.toProblem b w.saved_size_singleExponential
  unfold SingleExponentialCert at up down
  rw [hu] at up upper
  have shifted := Trace.done lower (r.finish_step_singleExponential D)
  have resume := Trace.call upper (push_size w.saved_size_singleExponential) (w.singleExponentialCall D) down shifted
  have call := Trace.call w.z.fresh_size_singleExponential (push_size w.toUpper.saved_size_singleExponential)
    (w.toUpper.singleExponentialCall D he) up resume
  exact call.raise (by omega)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
