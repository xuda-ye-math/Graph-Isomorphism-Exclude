module

public import Isomorphism.GraphCost
public import Isomorphism.Protocol
public import Isomorphism.Positive
public import Isomorphism.Window

@[expose] public section

/-!
# Conditional graph-level program and time guarantee

Only the supplied bit-level implementations remain parameters here. There
is no invocation primitive in the resulting finite program. This is the
outer composition step, before construction of either implementation.
-/

namespace GI

open Graph GraphCost

variable {ctx : Graph.Interface}

def graphProgram (caller : Controller ctx) (kernel : StringImplementation ctx) : RAM.Program :=
  RAM.Block.link kernel.program caller.code

theorem positive_of_graph_services (caller : Controller ctx) (kernel : StringImplementation ctx) :
    OnPositiveRows (graphProgram caller kernel)
      (combinedC caller.A kernel.C kernel.b) kernel.a
      (combinedExponent caller.k kernel.b) := by
  intro n G H r s hn hr hs
  obtain ⟨hG, hH⟩ := (actualDegree_le_iff hr hs _).mp le_rfl
  have hd : 5 ≤ internalDegree r s := le_max_left _ _
  have short := kernel.short _ hd
  obtain ⟨final, work, qs, eval, output, trace, localBound⟩ :=
    caller.simulate G H r s hn hr hs hG hH _ short
  obtain ⟨ans, correct, eq⟩ := output.exact (flags_of_string _ G H hG hH)
  obtain ⟨count, width⟩ := trace.bounds short
  refine ⟨ans, correct, eval.runsIn eq (kernel.execute _ hd) ?_⟩
  rw [← eq]
  exact combined qs (fun q => q.payload.encode.length) _ _ _ _ _ _ _ _ localBound count width

theorem main_of_graph_services (caller : Controller ctx) (kernel : StringImplementation ctx) :
    UniformGI :=
  uniform_of_positive_rows (positive_of_graph_services caller kernel)

theorem window_of_graph_services (caller : Controller ctx) (kernel : StringImplementation ctx) :
    PolynomialWindow :=
  polynomial_window_of_uniform (main_of_graph_services caller kernel)

end GI
