module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Substitute

@[expose] public section

/-!
# Replaying the terminal and positive upper branches

The reached test is made once on the actual child. It either
issues the terminal short question through the bridge, or invokes
the global callback and charges the usual processing fee.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {a k b : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    (U : Stage.Resources a r c u)
    (recursiveCalls : ∀ p : F.Pending ht hd k, R.ShortProgram C p.Reply)
    (f : R.ShortAnswers C)


def snapshot : F.Recalls ht hd k c := fun p => .done ((recursiveCalls p).run f)

variable {v : Internal d} (H : Frame v) (e : ℕ) (h : H.topLog ≤ F.topLog)
    (hb : packetPrice.eval (Scales.mk d).P v.measure ≤ c.prices.bits.eval (Scales.mk d).P u.measure)
    (go : ¬ H.Reached hd → B.Replay recursiveCalls v.Reply)

def exit : B.Replay recursiveCalls v.Reply :=
  if hn : H.Reached hd then
    B.short recursiveCalls (.ask (F.terminal H hd h hb hn) fun z =>
      let p := H.process hd e z
      .charge p.2 (.done p.1))
  else (go hn).charge (H.actualFee hd e 0)

theorem exit_view :
    (B.exit recursiveCalls H e h hb go).view f =
      F.exitOrContinue H hd e h hb (fun hn => (go hn).view f) := by
  unfold exit exitOrContinue
  split <;> rfl

variable {copies : ℕ} (edge : F.UpperEdge H copies) (hc : copies ≤ 4)

def upper : B.Replay recursiveCalls v.Reply :=
  B.exit recursiveCalls H r.operation edge.top.le (edge.exit_bits hc U)
    (fun hn => B.call recursiveCalls (.ordinary (.upper H edge hc hn)))

theorem upper_view : (B.upper U recursiveCalls H edge hc).view f =
    Route.upperProgram U (snapshot recursiveCalls f) H edge hc := by
  erw [upper,B.exit_view]
  rfl

theorem upper_visits : (B.upper U recursiveCalls H edge hc).visits f =
    Route.upperVisits H edge hc ht hd k := by
  unfold upper exit Route.upperVisits
  split <;> rfl

end GI.Faithful.Ordinary.Frame.Bridge
