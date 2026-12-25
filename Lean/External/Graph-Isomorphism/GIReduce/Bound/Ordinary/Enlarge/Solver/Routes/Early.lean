module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Ticket

@[expose] public section

/-!
# Early projected intersection under a change of scope

The comparison uses local short requests. The restoration phase
runs the actual global callbacks in its chosen order. After replacing
the callbacks by their results, the local view is the original S2
algorithm, with the same list of positive ordinary calls.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {a k b : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    (U : Stage.Resources a r c u)
    (recursiveCalls : ∀ p : F.Pending ht hd k, R.ShortProgram C p.Reply)
    (f : R.ShortAnswers C)

variable (w : GeneratorCoset (u.cover.group × u.cover.group))
    (ord : GI.Simple.ExceptionalOrder.{0} d a) (T : Tables.Reduction r d)


def early : B.Replay recursiveCalls ((Remaining.rows (F := F) (ht := ht) (hd := hd) (k := k) w).Reply) :=
  let s := F.earlyStage ht
  let n := Stage.fee u a r.operation
  Replay.charge (n := n) <| (B.short recursiveCalls (s.compareRows w ord T U.toSupply)).bind fun z =>
    (substitute ((s.left w).restore (s.right w) n z) (B.ticket U recursiveCalls w ord)).bind fun out =>
      B.short recursiveCalls (.charge n (.done ((s.left w).recover (s.right w) out)))

theorem early_view : (B.early U recursiveCalls w ord T).view f =
    (F.earlyStage ht).rowsQuery w ord hd T U (Route.restore (snapshot recursiveCalls f) w) := by
  dsimp only [early,Replay.charge,Replay.bind,short,substitute]
  erw [B.ticket_view]
  rfl

theorem early_visits : (B.early U recursiveCalls w ord T).visits f =
    Route.earlyVisits ord T U (snapshot recursiveCalls f) w (B.see f) := by
  dsimp only [early,Replay.charge,Replay.bind,short,substitute]
  rw [List.nil_append,List.append_nil,B.ticket_trace]
  unfold simulate
  erw [B.ticket_view]
  rfl

end GI.Faithful.Ordinary.Frame.Bridge
