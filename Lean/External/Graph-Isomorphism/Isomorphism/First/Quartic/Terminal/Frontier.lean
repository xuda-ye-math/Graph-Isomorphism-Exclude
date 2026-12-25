module

public import Isomorphism.First.Quartic.Terminal.Advance
public import Isomorphism.First.Quartic.Terminal.Edges
public import Isomorphism.First.Quartic.Terminal.Memory

@[expose] public section

/-!
# Active compilation of the subset solver

This includes the empty matrix. No permutation or subset table is
assumed as advice. The only size parameter in the input beyond the
matrix and the generators is a unary upper bound on the number of masks.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board

theorem run :
    Run (fun T : Board => T.D.B) base
      (fun T => T.D.wire (T.task.run T.D.B.f)) (fun T => T.task.requests T.D.B.f) := by
  have h := Run.iterate (B := fun T : Board => T.D.B) m tape requests Stage.run poly size
  exact ((h.after begin_run).before end_run).congr
    (fun _ => rfl) (fun _ => rfl) full_log

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board
