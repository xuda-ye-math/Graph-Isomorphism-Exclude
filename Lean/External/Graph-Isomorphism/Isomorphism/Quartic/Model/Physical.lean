module

public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Layers
public import Isomorphism.Quartic.Model.Entry.First
public import Isomorphism.Quartic.Model.Entry.Second

@[expose] public section

/-!
# Graph execution with only the two physical ordinary entries

Both copies of the synchronous block use the same finite code. Only
the selected cut and the one-coordinate whole cover can demand runs.
The program text, graph prices and polynomial window are unchanged.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary GI.RAM.QuarticProjection

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors) (A : Active base k) (e : ℕ)
    (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m r)

include hm in
theorem source_window (C : Large.Entry.Source m (solvers main A))
    (B : Large.TopProgram m (projections main base k e)) :
    HasWindow (sharedProgram m r X.code C.code B.code) :=
  window main A e hm X
    (C.first e (Exact.layers (Frame.Quartic.Model.rules base k).index e))
    (C.second e (Exact.layers (Frame.Quartic.Model.rules base k).index e)
      (P := projections main base k e) (fun d _ => Exact.projection_correct main d _ _) B)

include hm in
theorem entry_window (Q : Large.Entry.Replay m (solvers main A))
    (L : Layers m (projections main base k e)) :
    HasWindow (layerProgram m r X.code Q.code L.code) := by
  unfold layerProgram
  rw [← top_code L]
  exact source_window main A e hm X Q.source (top L)

include hm X in
theorem uniform_of_entry (Q : Large.Entry.Replay m (solvers main A))
    (L : Layers m (projections main base k e)) : UniformQuarticGI :=
  (entry_window main A e hm X Q L).uniform

end GI.Quartic.Model
