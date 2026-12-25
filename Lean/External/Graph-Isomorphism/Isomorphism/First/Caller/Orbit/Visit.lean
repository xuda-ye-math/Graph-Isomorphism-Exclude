module

public import Isomorphism.First.Caller.Orbit.Cost
public import GIMachine.First.Sweep.Bounded
public import GIMachine.First.Sweep.Control

@[expose] public section

/-!
# Visiting a single orbit

The accumulator is held in reverse order while the orbit solver runs.
Its group coordinate is restored in front of the new orbit answer.
The intersection operation therefore receives exactly two cosets.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg k d a : ℕ} {r : Rates} {M : Services r a}
    (L : Resolver deg k M) (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (i : Fin (w.firstTable h hf).rows) (z : Tables.Answer w.baseGroup)

def visit (deg : ℕ) (p : Block) :=
  Block.seq (.basic (send deg)) (.seq p (.basic (transfer (33+deg) 0)))

theorem visit_price {N e n q i c A : ℕ} (he : 7 ≤ e) (hq : q+2 ≤ N) (hi : i ≤ q)
    (hn : n ≤ N^7) (hc : c ≤ A*N^e) :
    1+(5*n+13*q+18*i+13)+(1+c+(5*n+1)) ≤ (A+57)*N^e := by
  have hb := hn.trans (Nat.pow_le_pow_right (by omega) he)
  have hm := Nat.le_self_pow (by omega : e ≠ 0) N
  rw [Nat.add_mul]
  omega

include hv in
theorem visit_run (hz : Compact w.p z) (s : State) (hs : Ready w h hf deg s)
    (hi : s.reg (31+deg) = ones i.val) (ha : s.reg (33+deg) = [])
    (h₀ : s.reg 0 = wire w h hf z) {N e : ℕ} (he : 7 ≤ e) (hl : L.b ≤ e)
    (hn : cost w h hf f (subproblem M hd w h hf i) ≤ N) :
    let D := subproblem M hd w h hf i
    LocalRun (Resolve.rawPort k w h hf f) (visit deg L.code) s
      (s.set 0 (wire w h hf z ++ wire w h hf (shrink (w.firstBase h hf) (D.run f))))
      (D.requests f) ((L.A+57)*N^e) := by
  let D := subproblem M hd w h hf i
  let X := wire w h hf z
  let Y := wire w h hf (shrink (w.firstBase h hf) (D.run f))
  let Q := query w h hf i
  let u := (s.set (33+deg) X.reverse).set 0 Q
  have hu : Ready w h hf deg u := (hs.set (.inr (by omega)) _).set (.inl rfl) _
  have hb : (bits w h hf).length + 2 ≤ N :=
    le_trans (Nat.le_add_right _ _) ((base_le f D).trans hn)
  have hc := send_run deg i.val X (bits w h hf) s h₀ hs.2 hi ha
    (hs.1.1 1 (.inl (by decide))) (hs.1.1 2 (.inl (by decide)))
  have hr : LocalRun (Resolve.rawPort k w h hf f) L.code u (u.set 0 Y)
      (D.requests f) (L.A * cost w h hf f D ^ L.b) :=
    L.run d hd w h hf f hv i u hu (State.set_here ..)
  unfold u at hr
  rw [State.set_set] at hr
  have ht := LocalRun.after hc (hr.before (join_run deg X Y s ha))
  refine ht.mono (visit_price he hb ?_ (wire_size hb z hz) (scale hn (by omega) hl))
  have := bits_lower (w := w) (h := h) (hf := hf)
  omega

end GI.Graph.FirstPlans.Frame.Orbits
