module

public import GIMachine.Quartic.Affine.Descent.Certificates
public import GIMachine.Enumeration.Affine.Descent.Actions
public import GIMachine.Enumeration.Affine.Descent.Machine
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIMachine.Enumeration.Affine.Descent.Width
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Local trace certificates for quotient and residual recursion
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} (D : ∀ d, Procedures d i)

def EnumerationCert (z : Positive i) (r : z.x.Reply) (n : ℕ) :=
  Trace (enumerationProgram D z.d z.enumerationCap) (width z.enumerationCap) (fresh z.input)
    (Solvable.reply z.u r.answer) [] (3*n)

theorem Leaf.enumerationCert (z : Leaf i) (he : ((D z.d).select z.M z.h z.hn).1 = .inr ⟨z.hs⟩) :
    EnumerationCert D z.toPositive ((D z.d).simple z.x z.h z.hn z.hs).1 1 :=
  (Trace.done z.fresh_size_enumeration (z.enumerationSolve D he)).raise (by decide)

theorem Upper.enumerationNo (w : Upper i) (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C)
    (a : w.task.x.Reply) (hu : a.answer = none) {n : ℕ} (child : EnumerationCert D w.task a n)
    (empty : (w.z.x.quotient w.C).solutions = ∅) :
    EnumerationCert D w.z (w.z.x.noQuotient w.C empty) (1+n) := by
  have ret := reply_size_enumeration w.task.toProblem a w.saved_size_enumeration
  unfold EnumerationCert at child
  rw [hu] at child ret
  have call := Trace.call w.z.fresh_size_enumeration (push_size w.saved_size_enumeration) (w.enumerationCall D he) child
    (Trace.done ret (w.enumerationAbsent D))
  exact call.raise (by omega)

theorem Residual.enumerationYes (w : Residual i)
    (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C)
    (a : w.toUpper.task.x.Reply) (hu : a.answer = some w.b) (b : w.task.x.Reply)
    {n m : ℕ} (up : EnumerationCert D w.toUpper.task a n) (down : EnumerationCert D w.task b m) :
    EnumerationCert D w.z (w.z.x.restore w.C w.b w.hb b) (1+n+m) := by
  let r : Restore i := ⟨w,b⟩
  have upper := reply_size_enumeration w.toUpper.task.toProblem a w.toUpper.saved_size_enumeration
  have lower := reply_size_enumeration w.task.toProblem b w.saved_size_enumeration
  unfold EnumerationCert at up down
  rw [hu] at up upper
  have shifted := Trace.done lower (r.finish_step_enumeration D)
  have resume := Trace.call upper (push_size w.saved_size_enumeration) (w.enumerationCall D) down shifted
  have call := Trace.call w.z.fresh_size_enumeration (push_size w.toUpper.saved_size_enumeration)
    (w.toUpper.enumerationCall D he) up resume
  exact call.raise (by omega)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
