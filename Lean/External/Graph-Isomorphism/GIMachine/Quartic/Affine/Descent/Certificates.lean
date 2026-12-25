module

public import GIMachine.Quartic.Affine.Descent.Actions
public import GIMachine.Quartic.Affine.Descent.Width

@[expose] public section

/-!
# Local trace certificates for quotient and residual recursion

A leaf uses one transition. A failed upper child returns after two
local transitions. A successful upper child requires exactly three
local transitions including the eventual right shift.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} (D : ∀ d, Procedures d i)

def Cert (z : Positive i) (r : z.x.Reply) (n : ℕ) :=
  Trace (program D z.d z.cap) (width z.cap) (fresh z.input)
    (Solvable.reply z.u r.answer) [] (3*n)

theorem Leaf.cert (z : Leaf i) (he : ((D z.d).select z.M z.h z.hn).1 = .inr ⟨z.hs⟩) :
    Cert D z.toPositive ((D z.d).simple z.x z.h z.hn z.hs).1 1 :=
  (Trace.done z.fresh_size (z.solve D he)).raise (by decide)

theorem Upper.no (w : Upper i) (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C)
    (a : w.task.x.Reply) (hu : a.answer = none) {n : ℕ} (child : Cert D w.task a n)
    (empty : (w.z.x.quotient w.C).solutions = ∅) :
    Cert D w.z (w.z.x.noQuotient w.C empty) (1+n) := by
  have ret := reply_size w.task.toProblem a w.saved_size
  unfold Cert at child
  rw [hu] at child ret
  have call := Trace.call w.z.fresh_size (push_size w.saved_size) (w.call D he) child
    (Trace.done ret (w.absent D))
  exact call.raise (by omega)

theorem Residual.yes (w : Residual i)
    (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C)
    (a : w.toUpper.task.x.Reply) (hu : a.answer = some w.b) (b : w.task.x.Reply)
    {n m : ℕ} (up : Cert D w.toUpper.task a n) (down : Cert D w.task b m) :
    Cert D w.z (w.z.x.restore w.C w.b w.hb b) (1+n+m) := by
  let r : Restore i := ⟨w,b⟩
  have upper := reply_size w.toUpper.task.toProblem a w.toUpper.saved_size
  have lower := reply_size w.task.toProblem b w.saved_size
  unfold Cert at up down
  rw [hu] at up upper
  have shifted := Trace.done lower (r.finish_step D)
  have resume := Trace.call upper (push_size w.saved_size) (w.call D) down shifted
  have call := Trace.call w.z.fresh_size (push_size w.toUpper.saved_size)
    (w.toUpper.call D he) up resume
  exact call.raise (by omega)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
