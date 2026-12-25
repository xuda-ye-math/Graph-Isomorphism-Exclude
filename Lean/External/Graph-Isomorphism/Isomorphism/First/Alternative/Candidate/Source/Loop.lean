module

public import Isomorphism.First.Alternative.Candidate.Source.Cycle

@[expose] public section

/-!
# Repeated interruption within a loop

A resumed body can either issue another request or return to the loop
test. Every interruption while the body is running pays only for the
poll and cleanup, independent of the number of completed iterations.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM

variable {X E : Type*} {C : Channel X E} {R p q : Program} {b : Test}
    {s t u : Stores E} {l r : List X} {n m : ℕ}

theorem Path.resume_loop (body : Path C R q s t l n)
    (tail : Path C (.seq R (cycle C.stop b p)) (cycle C.stop b p) t u r m) :
    Path C (.seq R (cycle C.stop b p)) (.seq q (cycle C.stop b p)) s u (l++r)
      (n + 5*(l.length+1) + m) := by
  induction body with
  | done run =>
    exact (tail.front (run.leads _)).mono (by simp; omega)
  | @ask _ _ _ x w _ _ _ emit _ ih =>
    exact (Path.ask (emit.seq (paused_batch C x w)) (ih tail)).mono
      (by rw [List.length_cons]; omega)

theorem Path.iteration (clean : C.Good s) (test : ∀ e, b.eval (s e) = true)
    (body : Path C R p s t l n)
    (tail : Path C (.seq R (cycle C.stop b p)) (cycle C.stop b p) t u r m) :
    Path C (.seq R (cycle C.stop b p)) (cycle C.stop b p) s u (l++r)
      (n + 6*(l.length+1) + m) := by
  cases body with
  | done run =>
    exact (tail.front (cycle_leads clean test run)).mono (by simp; omega)
  | @ask _ _ _ x w _ _ _ emit next =>
    have h := cycle_leads clean test emit (paused_batch C x w)
    exact (Path.ask h (next.resume_loop tail)).mono (by rw [List.length_cons]; omega)

end GI.Graph.FirstPlans.Alternative.Candidate.Source
