module

public import Isomorphism.First.Caller.Layer.Step

@[expose] public section

/-!
# The final one-row packet

The control bit is false precisely on a singleton reached by the
hierarchy. The output is the faithful projection of the recompressed
answer, even when the root cell is absent.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Level GI.RAM.First.Sweep GI.Tables

variable {deg k a d N : ℕ} {r : Rates} {M : Orbits.Services r a}
    (P : Prepare) (B : Stage deg k M)
    (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r)
    (ρ : RightAction w.baseGroup (Fin 1)) (c : Cells w.baseGroup 1)

def root : Root :=
  ⟨w.p,columns (w.firstBase h hf) ρ,(packet (w.firstBase h hf) ρ c).body.2⟩

theorem root_answer :
    (root w h hf ρ c).answer =
    Orbits.wire w h hf (shrink (w.firstBase h hf) (c 0 0)) :=
  congrArg (GI.Faithful.Payload.cosetCodec w.p).option.put
    (First.Restrict.compact_project (w.firstBase h hf) (c 0 0))

theorem terminal_run (hn : 1 ≤ (w.firstTable h hf).rows) (hs : SmallCells w.p c)
    (hN : (Orbits.bits w h hf).length+16 ≤ N)
    (s : State) (hr : Orbits.Ready w h hf deg s) :
    LocalRun (Resolve.rawPort k w h hf f) (walk deg (prep P deg) B.code)
      (s.set 0 (marked (packet (w.firstBase h hf) ρ c)))
      (s.set 0 (Orbits.wire w h hf (shrink (w.firstBase h hf) (c 0 0))))
      [] (levelWork P B N) := by
  let z := root w h hf ρ c
  have hl : z.bits.length+16 ≤ N^14 := packet_length w h hf c ρ hn hs hN
  have h₀ : 0 < N := by omega
  have he := finish.run (deg+4) z _ (space w h hf (hr.set (.inl rfl) z.bits))
    (State.set_here ..)
  rw [State.set_set,show z.answer = _ from root_answer w h hf ρ c] at he
  have hc := he.mono (finish_fee P B (by omega) h₀)
  have hx := LocalRun.after (P := Resolve.rawPort k w h hf f)
    (pop_run false z.bits s) (LocalRun.basic hc)
  exact (last (v := .top 0) (a := body deg (prep P deg) B.code)
    (by simp [Test.eval]) hx).mono (stop_fee P B h₀)

end GI.Graph.FirstPlans.Frame.Layers
