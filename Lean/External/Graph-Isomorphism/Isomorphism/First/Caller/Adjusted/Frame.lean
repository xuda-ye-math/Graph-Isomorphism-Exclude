module

public import Isomorphism.First.Caller.Adjusted.Block
public import Isomorphism.First.Caller.Adjusted.Program

@[expose] public section

/-!
# Keeping the original alignment through the inner dialogue

The aligned packet is stored in reverse order in the first free
register. One transfer then places it before the returned coset,
restoring all temporary registers.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.AdjustedBlock

open GI.RAM GI.RAM.First.Sweep GI.Tables

def save (deg : ℕ) := Program.seq (copy 0 (43+deg) (44+deg)) (transfer (43+deg) (42+deg))

def saved (deg : ℕ) (s : State) (w : Bits) := s.set (42+deg) w.reverse

def enter (deg : ℕ) := Program.seq (save deg)
  (First.relocate 0 (43+deg) (adjust.forward (43+deg+30)))

def leave (deg : ℕ) := Program.seq (transfer (42+deg) 0)
  (First.relocate 0 (43+deg) (adjust.back (43+deg+30)))

def program (deg : ℕ) (body : Block) :=
  Block.seq (.basic (enter deg)) (.seq body (.basic (leave deg)))

variable {deg d a : ℕ} {w : Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    {s : State} (hr : ready deg w h hf s)

include hr in
theorem save_run (u : Bits) (he : s.reg 0 = u) :
    RunsTo (save deg) s (saved deg s u) (18*u.length+5) := by
  have e (i : ℕ) (hi : 42+deg ≤ i) := hr.1.1 i (.inr (by omega))
  have c := copy_exec s (show 0 ≠ 43+deg by omega) (show 0 ≠ 44+deg by omega)
    (by omega) (e _ (by omega))
  rw [he, e (43+deg) (by omega), List.append_nil] at c
  have mv := transfer_exec (s.set (43+deg) u) (show 43+deg ≠ 42+deg by omega) u
    (State.set_here ..)
  rw [State.set_set, s.set_eq (e (43+deg) (by omega)), State.set_other _ (by omega),
    e (42+deg) (by omega), List.append_nil] at mv
  exact (c.seq mv).within.mono (by omega)

include hr in
theorem load_run (u v : Bits) :
    RunsTo (transfer (42+deg) 0) ((saved deg s u).set 0 v) (s.set 0 (u ++ v))
      (5*u.length+1) := by
  have mv := transfer_exec ((saved deg s u).set 0 v) (show 42+deg ≠ 0 by omega)
    u.reverse (by rw [saved, State.set_other _ (by omega), State.set_here])
  rw [saved, State.set_here, State.swap_set _ (show 0 ≠ 42+deg by omega), State.set_set,
    State.set_set, State.set_eq _ (hr.1.1 (42+deg) (.inr (by omega))),
    List.reverse_reverse, List.length_reverse] at mv
  exact mv.within

include hr in
theorem inside (u v : Bits) :
    let t := (saved deg s u).set 0 v
    (localPort (deg+13)).prepared d t ∧ t.reg (30+deg) = Orbits.bits w h hf ∧
      t.reg (42+deg) = u.reverse := by
  refine ⟨⟨fun i hi => ?_,?_⟩,?_,?_⟩
  · rw [State.set_other _ (show i ≠ 0 by omega), saved,
      State.set_other _ (show i ≠ 42+deg by omega)]
    exact hr.1.1 i (by omega)
  · change ((saved deg s u).set 0 v).reg 26 = _
    rw [State.set_other _ (by decide), saved, State.set_other _ (by omega)]
    exact hr.1.2
  · rw [State.set_other _ (by omega), saved, State.set_other _ (by omega), hr.2]
  · rw [State.set_other _ (by omega), saved, State.set_here]

variable (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) a)

def answer (z : Answer x.acting) :=
  (Faithful.Payload.cosetCodec w.p).option.put (z.map (GeneratorCoset.project x.scope.base.action))

include hr in
theorem enter_run (hx : x.Valid) (he : s.reg 0 = adjustInput x) :
    RunsTo (enter deg) s ((saved deg s (adjustInput x)).set 0 (adjustOutput x))
      (1+(18*(adjustInput x).length+5) +
        adjust.A (43+deg+30) * ((adjustInput x).length+2)^adjust.b) := by
  refine (save_run hr _ he).seq (First.relocate_run 0 (43+deg) _ _ _ _
    (adjust.forward_run _ x hx) _ ?_ ?_ (by omega))
  · rw [saved, State.set_other _ (by omega), he]
  · intro i hi
    rw [saved, State.set_other _ (by omega)]
    exact hr.1.1 i (.inr (by omega))

include hr in
theorem leave_run (z : Answer x.acting) :
    RunsTo (leave deg) ((saved deg s (adjustInput x)).set 0 (answer x z))
      (s.set 0 (Orbits.wire w h hf (x.restore z)))
      (1+(5*(adjustInput x).length+1) +
        adjust.A (43+deg+30) * ((backInput x z).length+2)^adjust.b) := by
  have he := First.relocate_run 0 (43+deg) _ _ _ _ (adjust.back_run _ x z)
    (s.set 0 (backInput x z)) (State.set_here ..)
    (fun i hi => by
      rw [State.set_other _ (show i ≠ 0 by omega)]
      exact hr.1.1 i (.inr (by omega))) (by omega)
  rw [State.set_set] at he
  exact (load_run hr (adjustInput x) (answer x z)).seq he

end GI.Graph.FirstPlans.Frame.Layers.AdjustedBlock
