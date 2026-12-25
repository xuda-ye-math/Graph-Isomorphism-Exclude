module

public import GIMachine.First.Listed.Pop
public import Isomorphism.First.Caller.Listed.Interface
public import Isomorphism.First.Caller.Orbit.Start

@[expose] public section

/-!
# A single conjunction step of a listed block

The selected cell is taken from a length-delimited stack. The other
operand is the current accumulator. A missing operand follows the
same branch as the numbered pair operation, so the log is exact even
when the operation makes no request.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k d : ℕ} {r : Rates}
    (B : Orbits.Meet deg k r) (hd : 5 ≤ d) (w : Graph.Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))

def step := Block.seq (.basic (pop deg)) B.code

def unitCost (N : ℕ) := (B.A+40)*N^max 7 B.b

def test (deg : ℕ) := Test.nonempty (31+deg)

theorem step_price {N x a : ℕ} (hn : 0 < N) (hx : x ≤ N^7) (ha : a ≤ N) :
    1 + (1 + (26*x+11) + B.A*a^B.b) ≤ unitCost B N := by
  have hu := Orbits.scale (A := B.A) ha hn (le_max_right 7 B.b)
  have hz := hx.trans (Nat.pow_le_pow_right hn (le_max_left 7 B.b))
  have hp := Nat.pow_pos (n := max 7 B.b) hn
  rw [unitCost,Nat.add_mul]
  omega

include hv in
theorem one (x z : Tables.Answer w.baseGroup) (hx : Compact w.p x) (hz : Compact w.p z)
    (s : State) (hs : Orbits.Ready w h hf deg s) (tail : Bits) {N : ℕ}
    (hc : Orbits.cost w h hf f (Pair.meet (w.firstBase h hf) ((by decide : 1 ≤ 5).trans hd)
      r (w.firstTable h hf) x z) ≤ N) :
    let D := Pair.meet (w.firstBase h hf) ((by decide : 1 ≤ 5).trans hd)
      r (w.firstTable h hf) x z
    Segment (Resolve.rawPort k w h hf f) (test deg) (step B)
      (active deg s (Driver.frame (Orbits.wire w h hf x) ++ tail) (Orbits.wire w h hf z))
      (active deg s tail (Orbits.wire w h hf (D.run f))) (D.requests f) (unitCost B N) := by
  intro D
  let u := active deg s tail (Orbits.wire w h hf x ++ Orbits.wire w h hf z)
  have hu : Orbits.Ready w h hf deg u := (hs.set (.inr (by omega)) _).set (.inl rfl) _
  have hp := pop_run deg s (hs.1.1 1 (.inl (by decide))) (hs.1.1 2 (.inl (by decide)))
    (Orbits.wire w h hf x) tail (Orbits.wire w h hf z)
  have hm : LocalRun (Resolve.rawPort k w h hf f) B.code u
      (u.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f)
      (B.A * (Orbits.cost w h hf f D)^B.b) :=
    B.run d hd w h hf f hv x z hx hz u hu (State.set_here ..)
  have hr := LocalRun.after hp hm
  rw [show u.set 0 (Orbits.wire w h hf (D.run f)) =
    active deg s tail (Orbits.wire w h hf (D.run f)) from State.set_set ..] at hr
  have ht := (Orbits.base_le f D).trans hc
  have hl := Orbits.wire_size (show (Orbits.bits w h hf).length+2 ≤ N by omega) x hx
  intro t log m cont
  refine Segment.mono (Segment.step (v := test deg) ?_ hr) (step_price B (by omega) hl hc) cont
  simp (disch := omega) only [test,Test.eval,active,State.set_other,State.set_here,frame_test]
  rfl

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
