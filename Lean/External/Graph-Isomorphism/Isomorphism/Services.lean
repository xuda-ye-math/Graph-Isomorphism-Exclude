module

public import Isomorphism.Payload
public import Isomorphism.Overhead
public import GIReduce.Graph.Strategy

@[expose] public section

/-!
# Composition of the charged reductions and their bit implementations

The strategy specifies a particular finite output list for every valid
payload and internal degree. The simulation must compute exactly that
list from the two words and restore the entire surrounding frame.
This is a separate obligation from every numerical charge estimate.
-/

namespace GI.Graph

open RAM

/-- Uniform polynomial overhead in the input, degree and declared work. -/
structure Simulation (ctx : Interface) (M : Strategy) where
  program : Program
  A : ℕ
  k : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d (listGroup w.body.1)),
    w.FaithfulFirst → ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
      RunsTo program s (s.set ctx.slot (w.output (M.reply w hd h)))
        (A * (w.encode.length + 2 + d + (M.raw w hd h).2) ^ k)

variable {ctx : Interface} {M : Strategy}

def Simulation.payload (I : Simulation ctx M) : PayloadImplementation ctx where
  program := I.program
  C := I.A * 3^I.k
  a := (M.work.param+1)*I.k
  b := (4*M.work.size+1)*I.k
  execute := by
    intro d hd w h hf
    obtain ⟨he,hs⟩ := M.correct hd w h hf
    exact ⟨_,he,hs,fun s hr hb =>
      (I.run d hd w h hf s hr hb).mono (Budget.overhead _ _ (M.price hd w h))⟩

end GI.Graph

namespace GI

open Graph GraphCost

variable {ctx : Graph.Interface}

theorem positive_of_services (caller : Controller ctx) (M : Strategy) (I : Simulation ctx M) :
    OnPositiveRows (RAM.Block.link I.program caller.code)
      (combinedC caller.A (I.A * 3^I.k) ((4*M.work.size+1)*I.k))
      ((M.work.param+1)*I.k) (combinedExponent caller.k ((4*M.work.size+1)*I.k)) :=
  positive_of_graph_services caller I.payload.toString

theorem main_of_services (caller : Controller ctx) (M : Strategy) (I : Simulation ctx M) :
    UniformGI :=
  uniform_of_positive_rows (positive_of_services caller M I)

theorem window_of_services (caller : Controller ctx) (M : Strategy) (I : Simulation ctx M) :
    PolynomialWindow :=
  polynomial_window_of_uniform (main_of_services caller M I)

end GI
