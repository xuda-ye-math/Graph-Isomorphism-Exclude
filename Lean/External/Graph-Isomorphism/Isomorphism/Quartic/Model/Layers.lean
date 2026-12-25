module

public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Shared
public import Isomorphism.First.Quartic.Projection.Program

@[expose] public section

/-!
# Graph assembly with elementary projection exits compiled

The remaining projection program handles only the residual request.
The same exact-frame computation serves both ordinary passes, either as
a synchronous block or as one program acting on the reply transcript.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary GI.RAM.QuarticProjection

def layerProgram (m : ℕ) (r : Tables.Rates) (prepared : RAM.Block)
    (turn residual : RAM.Program) : RAM.Program :=
  replayProgram m r prepared turn (RAM.QuarticProjection.program m residual)

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors) (A : Active base k) (e : ℕ)
    (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m r)

include hm in
theorem short_layers (C : Large.ShortBlock m (solvers main A))
    (L : Layers m (projections main base k e)) :
    HasWindow (sharedProgram m r X.code C.code (RAM.QuarticProjection.program m L.code)) := by
  rw [← top_code L]
  exact shared_window main A e hm X C (top L)

include hm in
theorem layers_window (Q : Large.Replay m (solvers main A))
    (L : Layers m (projections main base k e)) :
    HasWindow (layerProgram m r X.code Q.code L.code) :=
  short_layers main A e hm X Q.shortBlock L

include hm X in
theorem uniform_of_layers (Q : Large.Replay m (solvers main A))
    (L : Layers m (projections main base k e)) : UniformQuarticGI :=
  (layers_window main A e hm X Q L).uniform

theorem fixed_layers {e : ℕ} (X : Table.PreparedBlock 40 65 r)
    (Q : Large.Replay 65 (solvers main A)) (L : Layers 65 (projections main base k e)) :
    HasWindow (layerProgram 65 r X.code Q.code L.code) :=
  layers_window main A e le_rfl X Q L

end GI.Quartic.Model
