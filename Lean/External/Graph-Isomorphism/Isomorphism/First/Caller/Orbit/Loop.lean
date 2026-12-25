module

public import Isomorphism.First.Caller.Orbit.Step

@[expose] public section

/-!
# The ordered sweep over every source row

The cursor moves forward as the remaining count decreases. Repeated
visits to the same orbit therefore produce exactly the requested trace.
The empty table executes zero iterations.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg k d a : ℕ} {r : Rates} {M : Services r a}
    (L : Resolver deg k M) (B : Meet deg k r)

def loop (deg : ℕ) (p q : Block) :=
  Block.loop (.nonempty (32+deg)) (body deg p q)

theorem overwrite (s : State) (u v : Bits) (deg i n j : ℕ) :
    moved deg j 0 ((moved deg i n (s.set 0 u)).set 0 v) =
      moved deg j 0 (s.set 0 v) := by
  unfold moved
  rw [State.swap_set _ (show 32+deg ≠ 0 by omega),State.swap_set _ (show 31+deg ≠ 0 by omega),
    State.set_set,State.swap_set _ (show 32+deg ≠ 31+deg by omega),State.set_set,State.set_set]

variable (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))

include hv in
theorem loop_run (is : List (Fin (w.firstTable h hf).rows)) (j : ℕ)
    (ho : is.map Fin.val = List.range' j is.length) (hx : j + is.length = (w.firstTable h hf).rows)
    (z : Tables.Answer w.baseGroup) (hz : Compact w.p z) (s : State) (hs : Ready w h hf deg s)
    (hi : s.reg (31+deg) = ones j) (ha : s.reg (33+deg) = [])
    (h₀ : s.reg 0 = wire w h hf z) (hc : s.reg (32+deg) = ones is.length)
    {N : ℕ} (hn : cost w h hf f (Orbit.loop ((by decide : 1 ≤ 5).trans hd)
      (subproblem M hd w h hf) is z) ≤ N) :
    let D := Orbit.loop ((by decide : 1 ≤ 5).trans hd) (subproblem M hd w h hf) is z
    LocalRun (Resolve.rawPort k w h hf f) (loop deg L.code B.code) s
      (moved deg (w.firstTable h hf).rows 0 (s.set 0 (wire w h hf (D.run f))))
      (D.requests f) ((factor L B * N^exponent L B + 1)*is.length + 1) := by
  induction is generalizing j z s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hx
    subst j
    change s.reg (32+deg) = [] at hc
    simp only [Orbit.loop,Query.run,Query.requests,moved,List.length_nil,ones_zero,
      State.set_eq _ h₀,State.set_eq _ hi,State.set_eq _ hc,Nat.mul_zero,Nat.zero_add]
    exact LocalRun.stop (by simp [Test.eval,hc])
  | cons i is ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ho
    obtain ⟨rfl,ho⟩ := ho
    rw [List.length_cons] at hx hc
    let P := update M hd w h hf i z
    let K := Orbit.loop ((by decide : 1 ≤ 5).trans hd) (subproblem M hd w h hf) is
    change cost _ _ _ _ (P.bind K) ≤ N at hn
    have hq := body_run L B hd w h hf f hv i z hz s hs hi ha h₀ hc
      ((children f P K).1.trans hn)
    let t := moved deg (i.val+1) is.length (s.set 0 (wire w h hf (P.run f)))
    have ht : Ready w h hf deg t :=
      ((hs.set (.inl rfl) _).set (.inr (by omega)) _).set (.inr (by omega)) _
    have hp : Compact w.p (P.run f) := Orbit.step_compact _ _ _ _ _
    have hr := ih (i.val+1) ho (by omega) (P.run f) hp t ht
      (by simp (disch := omega) only [t,moved,State.set_other,State.set_here])
      (by simp (disch := omega) only [t,moved,State.set_other,ha])
      (by simp (disch := omega) only [t,moved,State.set_other,State.set_here])
      (State.set_here ..) ((children f P K).2.trans hn)
    have he := LocalRun.step (v := .nonempty (32+deg)) (by simp [Test.eval,hc,ones_succ]) hq hr
    unfold t at he
    rw [overwrite] at he
    change LocalRun _ _ _ (moved _ _ _ (s.set 0 (wire w h hf ((P.bind K).run f))))
      ((P.bind K).requests f) _
    rw [Query.run_bind,Query.requests_bind,List.length_cons,Nat.mul_succ]
    exact he.mono (by omega)

end GI.Graph.FirstPlans.Frame.Orbits
