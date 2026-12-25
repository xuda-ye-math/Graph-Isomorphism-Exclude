module

public import Isomorphism.First.Caller.Orbit.Visit

@[expose] public section

/-!
# One orbit visit followed by a single intersection

The accumulator is compact at every iteration. The branch on an
empty operand is the one used by the specified pair operation, so
that the request log is preserved even when there is no call.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg k d a : ℕ} {r : Rates} {M : Services r a}
    (L : Resolver deg k M) (B : Meet deg k r)

def exponent := max 7 (max L.b B.b)
def factor := L.A + B.A + 64

def body (deg : ℕ) (p q : Block) :=
  Block.seq (.seq (visit deg p) q) (.basic (advance deg))

variable (M) (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (i : Fin (w.firstTable h hf).rows) (z : Tables.Answer w.baseGroup)

def update := Orbit.step ((by decide : 1 ≤ 5).trans hd) (subproblem M hd w h hf) i z

def moved (deg i n : ℕ) (s : State) :=
  (s.set (31+deg) (ones i)).set (32+deg) (ones n)

theorem body_price {u v b : ℕ} (hb : 0 < b) :
    1+(1+(u+57)*b+v*b)+3 ≤ (u+v+64)*b := by
  simp only [Nat.add_mul]
  omega

variable {M}

include hv in
theorem body_run (hz : Compact w.p z) (s : State) (hs : Ready w h hf deg s)
    (hi : s.reg (31+deg) = ones i.val) (ha : s.reg (33+deg) = [])
    (h₀ : s.reg 0 = wire w h hf z) {n N : ℕ} (hc : s.reg (32+deg) = ones (n+1))
    (hn : cost w h hf f (update M hd w h hf i z) ≤ N) :
    let D := update M hd w h hf i z
    LocalRun (Resolve.rawPort k w h hf f) (body deg L.code B.code) s
      (moved deg (i.val+1) n (s.set 0 (wire w h hf (D.run f))))
      (D.requests f) (factor L B * N^exponent L B) := by
  let R := w.firstBase h hf
  let T := w.firstTable h hf
  let P := subproblem M hd w h hf i
  let K := fun y => Pair.meet R ((by decide : 1 ≤ 5).trans hd) r T z (shrink R y)
  have hq : cost w h hf f (P.bind K) ≤ N :=
    (charged f (Orbit.units R T i * T.measure R ^ r.operation) _).trans hn
  have hp := (children f P K).1.trans hq
  have hk := (children f P K).2.trans hq
  have ht := (base_le f P).trans hp
  have hN : 0 < N := by omega
  have hv₁ := visit_run L hd w h hf f hv i z hz s hs hi ha h₀
    (le_max_left 7 (max L.b B.b)) (by omega) hp
  let u := s.set 0 (wire w h hf z ++ wire w h hf (shrink R (P.run f)))
  let D := K (P.run f)
  have hv₂ : LocalRun (Resolve.rawPort k w h hf f) B.code u (u.set 0 (wire w h hf (D.run f)))
      (D.requests f) (B.A*cost w h hf f D^B.b) :=
    B.run d hd w h hf f hv z (shrink R (P.run f)) hz (shrink_compact R _) u
      (hs.set (.inl rfl) _) (State.set_here ..)
  have hr := hv₁.seq (hv₂.mono (scale hk hN (show B.b ≤ exponent L B by unfold exponent; omega)))
  unfold u at hr
  rw [State.set_set] at hr
  have hs' := hr.before (advance_run deg i.val n _
    (by rw [State.set_other _ (by omega),hi]) (by rw [State.set_other _ (by omega),hc]))
  change LocalRun _ _ _ (moved _ _ _ (s.set 0 (wire w h hf ((P.bind K).run f))))
    ((P.bind K).requests f) _
  rw [Query.run_bind,Query.requests_bind]
  exact hs'.mono (body_price (Nat.pow_pos hN))

end GI.Graph.FirstPlans.Frame.Orbits
