module

public import GIMachine.Window.Quartic.Direct
public import Isomorphism.First.Quartic.Guard.Entry

@[expose] public section

/-!
# Fixed direct branch at a small root

The caller keeps its group parameter, stack suffix and private storage.
A completed reply in register zero is marked with a false bit in register 27.
The actual charge in the query is the charge of this same invocation.
-/

noncomputable section

namespace GI.RAM.QuarticDirect

open GI.RAM.Driver GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative.Direct (registers inner scratch)
open GI.Quartic.Window (solve)

def finish (k : ℕ) : Program :=
  .seq (QuarticWindow.directProgram (3+k)) (.op (.push 27 false))

variable {d : ℕ} (x : Faithful.Input d)

theorem finish_run {k : ℕ} (s : State) (hs : (inner k).prepared d s) (tail : Bits) (e : ℕ) :
    let r := solve e x
    RunsTo (finish k) (registers.state s x.payload.encode tail)
      (registers.returned s (x.encodeReply r.1) tail)
      (1 + QuarticWindow.directFactor (3+k) * r.2^120 + 1) := by
  have hr := QuarticWindow.direct_run (3+k) e x (registers.state s x.payload.encode tail)
    (by simp [Registers.state, registers]) (scratch x s hs tail)
  have he := hr.seq (Executes.op _ (.push 27 false)).within
  have hm : s.reg 27 = [] := hs.1.1
  simp (disch := decide) only [Registers.state, registers, Op.apply, Op.cost,
    State.swap_set _ (show 28 ≠ 0 by decide), State.set_set, State.set_other, hm] at he
  exact he

theorem small_intervals (k e : ℕ) (B : Code)
    (f : ∀ y : (Faithful.layout d).Child x, y.val.Reply)
    (hs : x.degree + 2 ≤ GI.Quartic.requestScale d) :
    let r := solve e x
    Intervals registers (QuarticGuard.dispatch (finish k) B) ((inner k).prepared d) (wire d)
      x f (.charge r.2 (.done r.1)) (.start x.payload.encode)
      (4 + (200*(x.degree+2+d)^2 + (1 + QuarticWindow.directFactor (3+k) * r.2^120 + 1))) :=
  QuarticGuard.small_intervals x (finish k) B f hs
    (fun s h tail => finish_run x s h tail e) (solve e x).2

end GI.RAM.QuarticDirect
