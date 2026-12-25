module

public import Isomorphism.First.Caller.Orbit.Price

@[expose] public section

/-!
# The complete outer orbit sweep

The same two finite blocks are reused at every row. The exact packet
is read once to obtain the row count. The program then initializes the
full group, computes each orbit intersection and emits the final list.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.RAM.First.Sweep GI.Tables

def program (deg : ℕ) (S : Seed) (p q : Block) :=
  Block.seq (.basic (initial S deg)) (.seq (loop deg p q) (.basic (finish deg)))

variable {d deg k a : ℕ} {r : Rates} {M : Services r a}
    (S : Seed) (L : Resolver deg k M) (B : Meet deg k r)
    (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))

def visits (M : Services r a) :=
  Orbit.loop ((by decide : 1 ≤ 5).trans hd) (subproblem M hd w h hf)
    (List.finRange (w.firstTable h hf).rows) (Orbit.start (w.firstBase h hf))

include hv in
theorem run (s : State) (hs : (localPort deg).prepared d s) (hw : s.reg 0 = bits w h hf)
    {N : ℕ} (hn : cost w h hf f (visits hd w h hf M) ≤ N) :
    let D := visits hd w h hf M
    LocalRun (Resolve.rawPort k w h hf f) (program deg S L.code B.code) s
      (s.set 0 (output w (D.run f))) (D.requests f) (coefficient S L B * N^bound S L B) := by
  let z := Orbit.start (w.firstBase h hf)
  let n := (w.firstTable h hf).rows
  let u := (loaded w h hf deg s).set 0 (wire w h hf z)
  have hu : Ready w h hf deg u := (loaded_ready w h hf s hs).set (.inl rfl) _
  have hz : Compact w.p z := shrink_compact _ _
  have hi : u.reg (31+deg) = ones 0 := by
    simp (disch := omega) only [u,loaded,State.set_other]
    exact hs.1 _ (.inr (by omega))
  have ha : u.reg (33+deg) = [] := by
    simp (disch := omega) only [u,loaded,State.set_other]
    exact hs.1 _ (.inr (by omega))
  have hc : u.reg (32+deg) = ones (List.finRange n).length := by
    simp (disch := omega) only [u,n,loaded,State.set_other,State.set_here,List.length_finRange]
  have hr := loop_run L B hd w h hf f hv (List.finRange n) 0 (ordered n)
    (by simp [n]) z hz u hu hi ha (State.set_here ..) hc hn
  dsimp only [u] at hr
  rw [State.set_set,List.length_finRange] at hr
  have he := LocalRun.after (initial_run w h hf S s hs hw)
    (hr.before (finish_run w h hf _ s hs))
  have hb : (bits w h hf).length+2 ≤ N :=
    le_trans (Nat.le_add_right _ _) ((base_le f _).trans hn)
  have ht := bits_lower (w := w) (h := h) (hf := hf)
  have hj : Compact w.p ((visits hd w h hf M).run f) := Orbit.loop_compact _ _ _ _ _ hz
  exact he.mono (price _ _ (show 7 ≤ exponent L B from le_max_left _ _)
    hb (show n ≤ (bits w h hf).length by unfold n; omega) (wire_size hb _ hj))

end GI.Graph.FirstPlans.Frame.Orbits
