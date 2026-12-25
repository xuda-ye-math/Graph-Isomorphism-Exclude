module

public import Isomorphism.First.Caller.Orbit.Start
public import Isomorphism.First.Caller.Orbit.Loop
public import GIMachine.First.Sweep.Finish

@[expose] public section

/-!
# Closing the loop and returning the projected answer

All loop registers return to their original values. The last operation
emits the list required by the paired lifting program, before any slot
relocation by the graph controller.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {d deg : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (z : Tables.Answer w.baseGroup)

def output := (Codec.permutation w.p).list.put ((w.ambient z).map Prod.fst)

def finish (deg : ℕ) := Program.seq (tidy deg) (First.relocate 0 (30+deg) First.Sweep.finish)

theorem clear_run (s : State) (hs : (localPort deg).prepared d s) (b : Bits) :
    RunsTo (tidy deg)
      (moved deg (w.firstTable h hf).rows 0 ((loaded w h hf deg s).set 0 b)) (s.set 0 b)
      (2*(w.firstTable h hf).rows+2*(bits w h hf).length+3) := by
  have hn : (s.set (30+deg) (bits w h hf)).reg (32+deg) = [] := by
    rw [State.set_other _ (by omega)]
    exact hs.1 _ (.inr (by omega))
  rw [moved,loaded,ones_zero,State.swap_set _ (show 31+deg ≠ 32+deg by omega),
    State.swap_set _ (show 0 ≠ 32+deg by omega),State.set_set,State.set_eq _ hn,
    State.swap_set _ (show 0 ≠ 31+deg by omega)]
  exact tidy_run deg _ _ _ s (hs.1 _ (.inr le_rfl)) (hs.1 _ (.inr (by omega)))

theorem output_eq :
    output w z = (Codec.permutation w.p).list.put
      (Tables.generators (z.map (GeneratorCoset.project (w.firstBase h hf).action))) := by
  cases z with
  | none => rfl
  | some y =>
    change (Codec.permutation w.p).list.put ((y.generators.map w.baseGroup.subtype).map Prod.fst)
      = (Codec.permutation w.p).list.put (y.generators.map (w.firstBase h hf).action)
    rw [List.map_map]
    rfl

theorem finish_run (s : State) (hs : (localPort deg).prepared d s) :
    RunsTo (finish deg)
      (moved deg (w.firstTable h hf).rows 0 ((loaded w h hf deg s).set 0 (wire w h hf z)))
      (s.set 0 (output w z)) (1+(2*(w.firstTable h hf).rows+2*(bits w h hf).length+3)+
        (32*(wire w h hf z).length+12)) := by
  apply (clear_run w h hf s hs _).seq
  have he : ∀ i, 30+deg ≤ i → (s.set 0 (wire w h hf z)).reg i = [] := by
    intro i hi
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 _ (.inr hi)
  have ht := First.relocate_run 0 (30+deg) _ _ _ _
    (fun u hl _ => First.Sweep.finish_run
      (z.map (GeneratorCoset.project (w.firstBase h hf).action)) u hl)
    (s.set 0 (wire w h hf z)) (State.set_here ..) he (by omega)
  rw [State.set_set,← output_eq] at ht
  exact ht

end GI.Graph.FirstPlans.Frame.Orbits
