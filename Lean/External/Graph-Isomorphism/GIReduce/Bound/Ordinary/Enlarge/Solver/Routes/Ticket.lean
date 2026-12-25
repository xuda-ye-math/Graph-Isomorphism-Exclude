module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Exit

@[expose] public section

/-!
# Early restoration callbacks in the original scope

Every unreached restoration is sent to the mixed recursive
controller. The visit list omits the terminal restorations and
keeps the original multiplicity of the other requests.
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


def ticket (q : (F.earlyStage ht).Ticket w) : B.Replay recursiveCalls q.Reply :=
  let s := F.earlyStage ht
  B.exit recursiveCalls q.frame r.operation (s.child_controls w q).1 (s.child_bits w ord U q)
    (fun hn => B.call recursiveCalls (.ordinary (.restore w ⟨q,hn⟩)))

theorem ticket_view :
    (fun q => (B.ticket U recursiveCalls w ord q).view f) =
      (F.earlyStage ht).handle w ord hd U (Route.restore (snapshot recursiveCalls f) w) := by
  funext q
  dsimp only [ticket]
  erw [B.exit_view]
  rfl

theorem ticket_trace (l : List ((F.earlyStage ht).Ticket w)) :
    l.flatMap (fun q => (B.ticket U recursiveCalls w ord q).visits f) =
      (l.filterMap ((F.earlyStage ht).activeChild w hd)).map
        (fun q => (Pending.ordinary (.restore w q) : F.Pending ht hd k)) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons,List.filterMap_cons,ih]
    unfold ticket exit Stage.activeChild
    by_cases hn : q.frame.Reached hd
    · rw [dite_eq_left hn,dite_eq_left hn]
      rfl
    rw [dite_eq_right hn,dite_eq_right hn]
    rfl

end GI.Faithful.Ordinary.Frame.Bridge
