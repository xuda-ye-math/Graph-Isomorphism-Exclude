module

public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Local
public import Isomorphism.First.Quartic.Ordinary.RowProgram.LateProbe

@[expose] public section

/-!
# Assembling both local late passes and the final decoder

The response function is arbitrary. The script is chosen uniformly
over the row instance, the initial state and that response function.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM

namespace Supported

variable (r : Supported)

abbrev Replies := ∀ q : r.joined.Ticket, q.Reply

def lateDialogue (f : r.Replies) : Dialogue r.LateValue (r.joined.Ticket) where
  root := r.x.visible
  state := r.lateState
  final := r.lateFinal
  first := r.firstLate
  second := r.secondLate
  request q := (visibleUpper r.x.measure q.frame).input
  response q := q.job.encodeReply (f q)
  restore q := q.restore (f q)

end Supported

theorem late_round {q : LateSide} {k : ℕ} {p t : Code}
    (hp : LateProbe q k p) (ht : LatePull q k t)
    (r : Supported) (f : r.Replies) :
    (Round.mk p t).Correct (r.lateDialogue f) (q r) k r.x.d where
  probe := by
    intro z
    cases z with
    | none => exact hp r none
    | some u => exact hp r (some u)
  pull u := ht r u (f (q r u))

def LateLocal (k : ℕ) (s : Script) : Prop :=
  ∀ (r : Supported) (f : r.Replies), s.Correct (r.lateDialogue f) k r.x.d

theorem late_local (k : ℕ) : ∃ s, LateLocal k s := by
  obtain ⟨p,hp⟩ := late_first_probe k
  obtain ⟨t,ht⟩ := late_first_pull k
  obtain ⟨u,hu⟩ := late_second_probe k
  obtain ⟨v,hv⟩ := late_second_pull k
  obtain ⟨w,hw⟩ := late_finish Layers.heightOperations k
  exact ⟨⟨⟨p,t⟩,⟨u,v⟩,w⟩,fun r f =>
    ⟨late_round hp ht r f,late_round hu hv r f,hw r.toEntry⟩⟩

end GI.Quartic.OrdinaryRAM.Regular.Comparison

