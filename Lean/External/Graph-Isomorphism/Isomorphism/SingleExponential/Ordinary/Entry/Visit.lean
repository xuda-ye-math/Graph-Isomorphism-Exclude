module

public import GIReduce.Bound.SingleExponential.Ordinary.Dialogue
public import Isomorphism.First.Quartic.First.Linear.Trace

@[expose] public section

/-!
# Actual visits to the prepaid frame

The saved history contains all answers in order. Replacing the local
counters by one root charge does not create a visible transition.
Widening the packet bound also leaves the transmitted question and
the answer consumed by the continuation unchanged.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large
open GI.Quartic.Large.Linear (Visit Answers)
open GI.Quartic.Large.Replay (start record event Reached)

variable {d : ℕ} {hd : 5 ≤ d} {j : Internal d} {F : Frame j} {p : Rules}
    {v u out : Bits}

theorem visit_dialogue (f : GI.Quartic.Large.Linear.Answers F p) (q : Task F p) :
    Visit f v out u (dialogue q) ↔ Visit f v out u q := by
  induction q generalizing u with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z _ ih => exact or_congr Iff.rfl (ih (f z))

variable (f : GI.Quartic.Large.Linear.Answers F (rules p))

def narrow (z : F.Request p) := f (widen F z)

theorem visit_widen (q : Task F p) :
    Visit f v out u (Query.reindex (widen F) q) ↔ Visit (narrow f) v out u q := by
  induction q generalizing u with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z _ ih => exact or_congr Iff.rfl (ih (f (widen F z)))

variable (A : Continuation p d hd) (he : F.Exact)

theorem body_visit {q : Task F (rules p)}
    (hq : Reached f ((solver A).expand j F he) v q) :
    Visit f v (event q) (start F) (body A F he) :=
  by
    have h := Linear.visit_of_reached hq
    exact (visit_dialogue f (body A F he)).mp h

theorem exit_visit (h : F.Reached hd) :
    let z := question p F h
    Visit f v out u (body A F he) ↔
      (v = u ∧ out = true :: ShortRead.Second.question j.measure z.val) ∨
      (v = record (z.val.wireReply (f z)) u ∧
        out = false :: j.encodeReply (F.process hd 0 (f z)).1) := by
  intro z
  rw [body,dite_eq_left h]
  rfl

theorem mixed_visit (h : ¬F.Reached hd) :
    Visit f v out u (body A F he) ↔ Visit (narrow f) v out u (A j F he h) := by
  rw [body,dite_eq_right h]
  exact visit_widen f _

end GI.SingleExponential.Frames
