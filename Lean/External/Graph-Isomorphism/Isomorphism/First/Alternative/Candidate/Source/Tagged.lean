module

public import Isomorphism.First.Alternative.Candidate.Source.Path

@[expose] public section

/-!
# Tags for a sequence and a branch

Each call in a subprogram is marked once on the way out and inspected
once on the way back. The marks distinguish both sides even if the
child requests or their reply packets are identical.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM

variable {X E : Type*} {C : Channel X E} {R R' p q : Program} {s t u : Stores E}
    {l r : List X} {n m : ℕ} {f : Bool}

theorem mark (C : Channel X E) (x : X) (w : Bits) (f : Bool) :
    Batch (tag C.saved C.stop f) (C.pause x w) (C.pause x (f::w)) 2 :=
  fun a => RunsTo.choose_yes (by simp [Test.eval,Channel.pause]) (C.tag_run x w f a)

theorem unmarked (h : C.Good t) (f : Bool) : Batch (tag C.saved C.stop f) t t 2 :=
  fun a => RunsTo.choose_no (by simp [Test.eval,h a]) (Executes.skip _).within

theorem Path.tagged (h : Path C R p s t l n) (ht : C.Good t)
    (routes : Routes C f R' (.seq R (tag C.saved C.stop f))) :
    Path C R' (.seq p (tag C.saved C.stop f)) s t l (n + 6*(l.length+1)) := by
  induction h with
  | done run => exact (Path.done (run.seq (unmarked ht f))).mono (by simp; omega)
  | @ask _ _ _ x w _ _ _ emit _ ih =>
    exact (Path.ask (emit.seq (mark C x w f)) ((ih ht).front (routes x w))).mono
      (by rw [List.length_cons]; omega)

theorem Path.series (h : Path C R p s t l n) (ht : C.Good t)
    (tail : Path C R' (.seq q (tag C.saved C.stop true)) t u r m)
    (routes : Routes C false R' (.seq R (follow C.saved C.stop q))) :
    Path C R' (.seq p (follow C.saved C.stop q)) s u (l++r)
      (n + 6*(l.length+1) + m) := by
  induction h with
  | done run =>
    have pre := (run.leads (follow C.saved C.stop q)).trans
      (Leads.no (by intro a; simp [Test.eval,ht a]))
    exact (tail.front pre).mono (by simp; omega)
  | @ask _ _ _ x w _ _ _ emit _ ih =>
    have he : Batch (follow C.saved C.stop q) (C.pause x w) (C.pause x (false::w)) 2 :=
      fun a => RunsTo.choose_yes (by simp [Test.eval,Channel.pause]) (C.tag_run x w false a)
    exact (Path.ask (emit.seq he) ((ih ht tail).front (routes x w))).mono
      (by rw [List.length_cons]; omega)

end GI.Graph.FirstPlans.Alternative.Candidate.Source
