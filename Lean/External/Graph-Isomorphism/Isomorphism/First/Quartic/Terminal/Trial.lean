module

public import Isomorphism.First.Quartic.Terminal.Rows
public import Isomorphism.First.Quartic.Terminal.Build
public import Isomorphism.First.Quartic.LabelCells.Impose
public import Isomorphism.First.Quartic.LabelStack.Branch

@[expose] public section

/-!
# Exact active execution of one entry in the subset recurrence

The absent-target branch emits one zero bit and makes no request. In
the present-target branch we impose precisely the matrix entry and the
cached answer for the smaller target, in this order.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables GI.Tables.Label.Frontier

namespace Attempt

variable (q : Attempt)

def result := q.A.J.T.D.wire ((q.A.call q.y).run q.A.J.T.D.B.f)

def log := (q.A.call q.y).requests q.A.J.T.D.B.f

abbrev Present := {q : Attempt // q.flag = true}
abbrev Missing := {q : Attempt // q.flag = false}

theorem present_run :
    Run (fun q : Present => q.val.A.J.T.D.B) (fun q => q.val.input)
      (fun q => q.val.result) (fun q => q.val.log) := by
  have h := LabelCells.impose (fun q : Present => q.val.A.J.T.D)
    (fun q => q.val.data) (fun q => q.val.compact)
  refine (h.after (x := fun q => q.val.input) ?_).congr (fun _ => rfl) ?_ ?_
  · intro α Γ e hw
    exact data_word (t := fun i => (e i).val) hw (fun i => (e i).property)
  · intro q
    rw [result,Cell.call,Label.Frontier.trial,ite_eq_left (of_decide_eq_true q.property)]
    rfl
  · intro q
    rw [log,Cell.call,Label.Frontier.trial,ite_eq_left (of_decide_eq_true q.property)]
    rfl

theorem missing_run :
    Run (fun q : Missing => q.val.A.J.T.D.B) (fun q => q.val.input)
      (fun q => q.val.result) (fun q => q.val.log) := by
  have h : Run (fun q : Missing => q.val.A.J.T.D.B) (fun q => q.val.input)
      (fun _ => [false]) (fun _ => []) := Run.basic (fun _ _ => Word.bit _ false)
  refine h.congr (fun _ => rfl) ?_ ?_
  · intro q
    rw [result,Cell.call,Label.Frontier.trial,ite_eq_right (of_decide_eq_false q.property)]
    rfl
  · intro q
    rw [log,Cell.call,Label.Frontier.trial,ite_eq_right (of_decide_eq_false q.property)]
    rfl

theorem run : Run (fun q : Attempt => q.A.J.T.D.B) input result log := by
  apply (Run.onFlag (x := input) (y := result) (l := log)
    (B := fun q : Attempt => q.A.J.T.D.B) flag present_run missing_run).after
  intro α Γ e hw
  exact (flag_word (t := e) hw).append hw

end Attempt

namespace Cell

variable (A : Cell)

def task := Label.Frontier.entry A.J.T.D.S A.J.T.D.B.r A.J.T.D.B.t A.J.T.D.B.hd A.J.T.c
    A.J.z A.J.x A.Y

theorem run :
    Run (fun A : Cell => A.J.T.D.B) input (fun A => A.J.T.D.wire (A.task.run A.J.T.D.B.f))
      (fun A => A.task.requests A.J.T.D.B.f) := by
  apply collect (fun A : Cell => A.J.T.D) (m := fun A => A.J.T.m) call input
  · intro α Γ e hw
    exact (readRound (J := fun i => (e i).J) (readNat hw).2).p.put
  · intro α Γ e hw
    exact (readRound (J := fun i => (e i).J) (readNat hw).2).m.put
  · exact Attempt.run.pull (fun i : Σ A : Cell, Fin A.J.T.m => ⟨i.1,i.2⟩)

end Cell

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
