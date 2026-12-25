module

public import Isomorphism.First.Quartic.Ordinary.Residual.Trace
public import Isomorphism.First.Quartic.First.Linear.Trace

@[expose] public section

/-!
# The exact point reached by an ordinary transcript

Split the complete request list just before the next unanswered
question. Replaying the first part builds the input word, in reverse
chronological order. The first question of the second part is the
required output. If no questions remain, return the final answer.
-/

namespace GI.Quartic.OrdinaryRAM

open GI.Faithful GI.Faithful.Ordinary GI.RAM
open GI.Quartic.Large.Replay (record)
open GI.Quartic.Large.Linear (Visit)

def history (u : Bits) (pre : List (Bits × Bits)) :=
  pre.foldl (fun w z => record z.2 w) u

def Seen (v out u : Bits) (l : List (Bits × Bits)) (result : Bits) : Prop :=
  ∃ pre rest, l = pre ++ rest ∧ v = history u pre ∧ out = event result rest

variable {d : ℕ} {j : Internal d} {F : Frame j} {c : Rules}

def pair (f : Large.Linear.Answers F c) (z : F.Request c) :=
  (ShortRead.Second.question j.measure z.val, z.val.wireReply (f z))

theorem visit {f : Large.Linear.Answers F c} {v out u : Bits} {q : Large.Replay.Task F c}
    (h : Visit f v out u q) :
    Seen v out u ((q.requests f).map (pair f)) (j.encodeReply (q.run f)) := by
  induction q generalizing u with
  | charge _ _ ih => exact ih h
  | done a =>
    rw [Visit] at h
    exact ⟨[],[],rfl,h.1,h.2⟩
  | ask z next ih =>
    rw [Visit] at h
    rw [Query.requests,List.map_cons,Query.run]
    rcases h with h | h
    · exact ⟨[],_,rfl,h.1,h.2⟩
    obtain ⟨pre,rest,e,v₀,o⟩ := ih (f z) h
    exact ⟨pair f z :: pre,rest,congrArg (List.cons _) e,v₀,o⟩

end GI.Quartic.OrdinaryRAM
