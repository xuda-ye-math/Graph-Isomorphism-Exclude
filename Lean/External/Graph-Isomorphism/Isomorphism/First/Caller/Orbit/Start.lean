module

public import Isomorphism.First.Caller.Orbit.Resolver
public import GIMachine.First.Sweep.Seed
public import GIMachine.First.Sweep.Start
public import GIMachine.First.Seed.Projection

@[expose] public section

/-!
# Initializing the full-group accumulator

The copied table remains in the loop frame. The empty list of visited
rows corresponds to the full group with the identity representative.
The numbered compression decisions agree with the original group.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {d deg : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

def loaded (deg : ℕ) (s : State) :=
  (s.set (30+deg) (bits w h hf)).set (32+deg) (ones (w.firstTable h hf).rows)

theorem loaded_ready (s : State) (hs : (localPort deg).prepared d s) :
    Ready w h hf deg (loaded w h hf deg s) := by
  refine ⟨⟨fun i hi => ?_,?_⟩,?_⟩
  · rw [loaded,State.set_other _ (show i ≠ 32+deg by omega),
      State.set_other _ (show i ≠ 30+deg by omega)]
    exact hs.1 i (by omega)
  · change (loaded w h hf deg s).reg 26 = _
    simp (disch := omega) only [loaded,State.set_other]
    exact hs.2
  · simp (disch := omega) only [loaded,State.set_other,State.set_here]

theorem load_run (s : State) (hs : (localPort deg).prepared d s) (hw : s.reg 0 = bits w h hf) :
    RunsTo (start deg) s (loaded w h hf deg s) (30*(bits w h hf).length+17) := by
  have ht := start_run deg w.p (w.firstTable h hf).rows
    ((Tables.Packet.codec w.p (w.firstTable h hf).rows).put
      ((w.firstTable h hf).packet (w.firstBase h hf)).body) s hw
    (hs.1 1 (.inl (by decide))) (hs.1 2 (.inl (by decide)))
    (hs.1 _ (.inr le_rfl)) (hs.1 _ (.inr (by omega)))
  rw [hw] at ht
  exact ht

theorem wire_start :
    wire w h hf (Orbit.start (w.firstBase h hf)) =
      (Faithful.Payload.cosetCodec w.p).option.put
        (some ⟨compressGenerators (w.body.1.map Prod.fst),1⟩) := by
  let R := w.firstBase h hf
  have hg : R.gens.map R.action = w.body.1.map Prod.fst := by
    rw [← w.first_generators h hf,List.map_map]
    rfl
  change (Faithful.Payload.cosetCodec w.p).option.put
    (some ⟨(Fibers.compress R R.gens).map R.action,R.action 1⟩) = _
  rw [Fibers.compress_map,hg,map_one]

def bankStart (deg : ℕ) := 30+(deg+4)

def initial (S : Seed) (deg : ℕ) :=
  Program.seq (start deg) (First.relocate 0 (bankStart deg) (S.program (bankStart deg+30)))

theorem initial_run (S : Seed) (s : State) (hs : (localPort deg).prepared d s)
    (hw : s.reg 0 = bits w h hf) :
    RunsTo (initial S deg) s
      ((loaded w h hf deg s).set 0 (wire w h hf (Orbit.start (w.firstBase h hf))))
      (1+(30*(bits w h hf).length+17)+S.A (bankStart deg+30)*((bits w h hf).length+2)^S.b) := by
  let u := loaded w h hf deg s
  have hu : u.reg 0 = bits w h hf := by simp (disch := omega) only [u,loaded,State.set_other,hw]
  have he : ∀ i, bankStart deg ≤ i → u.reg i = [] :=
    fun i hi => (loaded_ready w h hf s hs).1.1 i (.inr hi)
  apply (load_run w h hf s hs hw).seq
  rw [wire_start]
  have ht := S.run (bankStart deg+30) w.body.1 (w.firstMatrix h hf)
  rw [← w.first_packet h hf] at ht
  exact First.relocate_run 0 (bankStart deg) _ _ _ _ ht u hu he
    (by unfold bankStart; omega)

end GI.Graph.FirstPlans.Frame.Orbits
