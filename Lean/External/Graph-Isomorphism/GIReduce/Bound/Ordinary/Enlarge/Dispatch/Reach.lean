module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Copies

@[expose] public section

/-!
# Linking concrete ordinary resets to the global record bound

An occurrence refers to the actual parent and child masses in
the task tree. The reset estimate supplies the width premise of
the record transition. No local width estimate for the preceding
frame is required at a reset.
-/

namespace GI.Tasks.Record

theorem reached_mass {tree : TaskTree} {W : ℕ} {x y : Record}
    (h : Reaches tree W x y) : tree.HasMass y.mass := by
  cases h with
  | start _ hm _ =>
    rw [hm]
    cases tree
    exact TaskTree.HasMass.root
  | next _ _ _ hm => exact hm

end GI.Tasks.Record

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks GI.Bound GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem record_start {tree : TaskTree} {W : ℕ} (hl : tree.label = F.taskLabel)
    (hm : tree.mass = F.taskMass) (hw : j.degree ≤ W) :
    Record.Reaches tree W F.localRecord F.localRecord :=
  .start _ hl.symm hm.symm (F.slotWidth_le.trans hw)

end GI.Faithful.Ordinary.Frame

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked GI.Tasks

set_option exponentiation.threshold 1024

variable {d a N : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)
    (q : s.Ticket w)

variable {tree : TaskTree} {top : Monomial} {W : ℕ} {x : Record}
    (h : Initial tree (HeightScale.expand N))
    (hr : Record.Reaches tree W x F.localRecord)
    (ht : F.degree ≤ top.eval (Scales.mk d).P N)
    (hw : (resetPower a top).eval (Scales.mk d).P N ≤ W)

include h hr ht hw ord

theorem reset_move : Record.Move W F.localRecord q.frame.localRecord :=
  .reset (q.frame.slotWidth_le.trans
    ((s.global_reset w ord q h (Record.reached_mass hr) ht).trans hw))

theorem reset_reach (hs : Label.Step q.frame.taskLabel F.taskLabel)
    (hm : tree.HasMass q.frame.taskMass) :
    Record.Reaches tree W x q.frame.localRecord :=
  .next hr hs (s.reset_move w ord q h hr ht hw) hm

theorem early_reach {v : F.Stage false} {hd : 5 ≤ d} (y : v.Child w hd)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hm : tree.HasMass y.val.frame.taskMass) :
    Record.Reaches tree W x y.val.frame.localRecord :=
  v.reset_reach w ord y.val h hr ht hw
    (child_step w y.val models estimates (v.child_positive w hd y)) hm

end GI.Faithful.Ordinary.Frame.Stage
