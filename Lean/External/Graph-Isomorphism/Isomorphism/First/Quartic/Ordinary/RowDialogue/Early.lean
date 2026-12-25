module

public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Local
public import Isomorphism.First.Quartic.Ordinary.RowProgram.EarlyProbe

@[expose] public section

/-!
# Assembling both local early passes and the final decoder

The response function is arbitrary. The script is chosen uniformly
over the row instance, the initial state and that response function.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM

namespace Entry

variable (r : Entry false)

abbrev Replies := ∀ q : r.A.Ticket r.B, q.Reply

def earlyDialogue (f : r.Replies) : Dialogue r.EarlyValue (r.A.Ticket r.B) where
  root := r.x.visible
  state := r.earlyState
  final := r.earlyFinal
  first := r.firstEarly
  second := r.secondEarly
  request q := (visibleUpper r.x.measure q.frame).input
  response q := q.job.encodeReply (f q)
  restore q := q.restore (f q)

end Entry

theorem early_round {q : EarlySide} {k : ℕ} {p t : Code}
    (hp : EarlyProbe q k p) (ht : EarlyPull q k t)
    (r : Entry false) (f : r.Replies) :
    (Round.mk p t).Correct (r.earlyDialogue f) (q r) k r.x.d where
  probe := by
    intro z
    cases z with
    | none => exact hp r none
    | some u => exact hp r (some u)
  pull u := ht r u (f (q r u))

def EarlyLocal (k : ℕ) (s : Script) : Prop :=
  ∀ (r : Entry false) (f : r.Replies), s.Correct (r.earlyDialogue f) k r.x.d

theorem early_local (k : ℕ) : ∃ s, EarlyLocal k s := by
  obtain ⟨p,hp⟩ := early_first_probe k
  obtain ⟨t,ht⟩ := early_first_pull k
  obtain ⟨u,hu⟩ := early_second_probe k
  obtain ⟨v,hv⟩ := early_second_pull k
  obtain ⟨w,hw⟩ := early_finish Layers.heightOperations k
  exact ⟨⟨⟨p,t⟩,⟨u,v⟩,w⟩,fun r f =>
    ⟨early_round hp ht r f,early_round hu hv r f,hw r⟩⟩

end GI.Quartic.OrdinaryRAM.Regular.Comparison

