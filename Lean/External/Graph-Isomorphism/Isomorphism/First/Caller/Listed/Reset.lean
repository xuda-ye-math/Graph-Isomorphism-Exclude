module

public import GIMachine.First.Listed.Bank
public import Isomorphism.First.Caller.Listed.Conjunction

@[expose] public section

/-!
# Seeding the accumulator of each alternative

The program copies the retained table into the empty slot and
applies the same faithful compression used by the outer orbit sweep.
This also gives the specified answer for an empty conjunction.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg d : ℕ} (S : Seed) {w : Graph.Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {s : State}

def reset (deg : ℕ) :=
  Program.seq (copy (30+deg) 0 1)
    (First.relocate 0 (Orbits.bankStart deg) (S.program (Orbits.bankStart deg+30)))

def seedFee (deg n : ℕ) := 1+(13*n+3)+S.A (Orbits.bankStart deg+30)*(n+2)^S.b

theorem reset_run (hs : Orbits.Ready w h hf deg s) (h₀ : s.reg 0 = []) :
    RunsTo (reset S deg) s (s.set 0 (Orbits.wire w h hf (Orbit.start (w.firstBase h hf))))
      (seedFee S deg (Orbits.bits w h hf).length) := by
  have hc := copy_exec s (show 30+deg ≠ 0 by omega) (show 30+deg ≠ 1 by omega)
    (by decide) (hs.1.1 1 (.inl (by decide)))
  rw [hs.2,h₀,List.append_nil] at hc
  have hq := S.run (Orbits.bankStart deg+30) w.body.1 (w.firstMatrix h hf)
  rw [← w.first_packet h hf] at hq
  have hv := First.relocate_run 0 (Orbits.bankStart deg) _ _ _ _ hq
    (s.set 0 (Orbits.bits w h hf)) (State.set_here ..)
    (fun i hi => (hs.set (.inl rfl) _).1.1 i (.inr hi)) (by unfold Orbits.bankStart; omega)
  rw [State.set_set] at hv
  rw [Orbits.wire_start]
  exact hc.within.seq hv

theorem bank_ready (hs : Orbits.Ready w h hf deg s) (xs ys : Bits) :
    Orbits.Ready w h hf deg (First.Listed.bank deg s xs ys) :=
  (hs.set (.inr (by omega)) _).set (.inr (by omega)) _

theorem begin_run (hs : Orbits.Ready w h hf deg s) (h₀ : s.reg 0 = [])
    (ha : s.reg (31+deg) = []) (x xs ys : Bits) :
    RunsTo (.seq (fetch deg) (reset S deg)) (First.Listed.bank deg s (Driver.frame x ++ xs) ys)
      (active deg (First.Listed.bank deg s xs ys) x (Orbits.wire w h hf (Orbit.start (w.firstBase h hf))))
      (1 + (16*x.length+7) + seedFee S deg (Orbits.bits w h hf).length) :=
  (fetch_run deg s (hs.1.1 1 (.inl (by decide))) ha x xs ys).seq
    (reset_run S ((bank_ready hs xs ys).set (.inr (by omega)) x)
      (by simp (disch := omega) only [First.Listed.bank,State.set_other,h₀]))

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
