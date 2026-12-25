module

public import GIReduce.Table.First.Plans
public import Isomorphism.Services

@[expose] public section

/-!
# Simulating a single table on the faithful graph domain

The program sees the graph payload itself. Its polynomial overhead
includes filling the table, restoring the paired generators and all
register operations. Each encoded input has one reply trace and one
output order independent of the caller's remaining state.
-/

namespace GI.Graph.FirstPlans

open GI.RAM

structure Simulation (ctx : Interface) (M : FirstPlans) where
  program : Program
  A : ℕ
  k : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst),
    ∃ (f : w.FirstReplies h hf M.rates) (xs : w.Items), M.trace hd w h hf f xs ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        RunsTo program s (s.set ctx.slot (w.output xs))
          (A * (w.encode.length + 2 + d + M.charge hd w h hf f) ^ k)

variable {ctx : Interface}

def Simulation.payload (M : Strategy) (I : Simulation ctx M.first) :
    PayloadImplementation ctx where
  program := I.program
  C := I.A * 3^I.k
  a := (M.first.work.param+1)*I.k
  b := (4*M.first.work.size+1)*I.k
  execute := by
    intro d hd w h hf
    obtain ⟨f,xs,tr,run⟩ := I.run d hd w h hf
    obtain ⟨he,hl⟩ := M.first_trace hd w h hf tr
    exact ⟨xs, he, hl, fun s hs hw =>
      (run s hs hw).mono (Budget.overhead _ _ (M.first_price hd w h hf f))⟩

/-- A literal simulation of the tree answer is sufficient. The general
interface above also admits different correct short replies and ordering. -/
def Simulation.direct (M : Strategy) (program : Program) (A k : ℕ)
    (run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst),
      let y := M.first.run hd w h hf
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        RunsTo program s (s.set ctx.slot (w.output (w.ambient y.answer)))
          (A * (w.encode.length + 2 + d + y.tree.cost) ^ k)) :
    Simulation ctx M.first where
  program := program
  A := A
  k := k
  run := by
    intro d hd w h hf
    refine ⟨w.firstReplies h hf (M.services d hd) M.rates, _,
      w.firstRun_trace h hf (M.tables d hd) _ (M.serviceCorrect d hd), ?_⟩
    simp only [charge, Strategy.first, Payload.firstRun_charge]
    exact run d hd w h hf

end GI.Graph.FirstPlans

namespace GI

theorem main_of_first_table {ctx : Graph.Interface} (controller : Graph.Controller ctx)
    (M : Graph.Strategy) (sim : Graph.FirstPlans.Simulation ctx M.first) :
    UniformGI :=
  main_of_payload_services controller (sim.payload M)

end GI
