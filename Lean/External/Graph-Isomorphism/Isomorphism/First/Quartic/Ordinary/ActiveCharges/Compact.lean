module

public import Isomorphism.First.Quartic.Ordinary.Regular.Arms

@[expose] public section

/-!
# Compactness of every restored row reply

An exact set of pairs can have arbitrarily many redundant generators.
For row replies we therefore use the actual restoration code. Both
the original recovery and the joined recovery shrink the list before
it reaches the layer program, even on incorrect answer traces.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ActiveCharges

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks


open GI.Faithful.Linked

universe n i

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {c : Rules}
    {B : GI.Tasks.Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request c => z.val.Reply) x}
    {w : GeneratorCoset (u.cover.group × u.cover.group)}
    {work calls m k : ℕ}

def CompactBody (size : ℕ) {G : Type} (f : R.ShortAnswers c)
    (q : R.ShortProgram c (Tables.Answer G)) : Prop :=
  Tables.Compact size (q.run f)

theorem earlyCompact {s : F.Stage false} (P : Raised.Comparison s w R c m k)
    (L : ∀ q : s.Ticket w, Raised.Request go s w work calls q)
    (fee : ℕ) (f : R.ShortAnswers c) :
    CompactBody (u.degree+u.degree) f (P.program L fee) := by
  unfold CompactBody
  rw [P.run]
  exact (s.left w).recover_short (s.right w) _

theorem lateCompact {s : F.Stage true} (J : s.Joined w)
    (P : s.Expanded go w J work calls)
    (L : ∀ q : J.Ticket, GI.Tasks.Branch.Fragment go q.Reply q.job.Good True
      (20480*F.activeMass true) 0 m k)
    (fee : ℕ) (f : R.ShortAnswers c) :
    CompactBody (u.degree+u.degree) f (P.continueWith (J.answer fee) L) := by
  unfold CompactBody
  rw [P.continueWith_run]
  exact J.answer_short _ _ _

variable (a : Site)

set_option maxHeartbeats 1200000

theorem first (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) :
    CompactBody (a.y.job.degree+a.y.job.degree) a.f (a.early w).body := by
  unfold Site.early
  apply earlyCompact

theorem last (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) :
    CompactBody (a.y.job.degree+a.y.job.degree) a.f (a.rest.late w).body := by
  apply lateCompact

theorem copy (z : GeneratorCoset a.y.frame.Fiber)
    (w : GeneratorCoset ((a.y.frame.originalPair z).cover.group ×
      (a.y.frame.originalPair z).cover.group)) :
    CompactBody ((a.y.frame.originalPair z).degree + (a.y.frame.originalPair z).degree)
      a.f (a.rest.lateCopy z w).body := by
  apply lateCompact

end GI.Quartic.OrdinaryRAM.Regular.ActiveCharges
