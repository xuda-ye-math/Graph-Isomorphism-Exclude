module

public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Short
public import Isomorphism.Quartic.Model.Execution
public import Isomorphism.First.Quartic.Large.Second.Compile

@[expose] public section

/-!
# One ordinary source for both structural passes

The compiled program uses the same block twice. Its first copy converts
each short question into an internal call. Its second copy runs the top
projection and the optional faithful diagonal test. A single replay
program can also supply both copies.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary

def sharedProgram (m : ℕ) (r : Tables.Rates) (prepared body : RAM.Block)
    (top : RAM.Program) : RAM.Program :=
  program m r prepared (promoted m body) (body.substitute (Large.Whole.localCode m top))

def replayProgram (m : ℕ) (r : Tables.Rates) (prepared : RAM.Block)
    (turn top : RAM.Program) : RAM.Program :=
  sharedProgram m r prepared (Large.Replay.block m turn) top

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors) (A : Active base k) (e : ℕ)
    (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m r)
    (C : Large.ShortBlock m (solvers main A))
    (B : Large.TopProgram m (projections main base k e))

include hm in
theorem shared_window : HasWindow (sharedProgram m r X.code C.code B.code) :=
  promoted_window main A e hm X C
    (C.second e (Exact.layers (Frame.Quartic.Model.rules base k).index e)
      (P := projections main base k e) (fun d _ => Exact.projection_correct main d _ _) B)

include hm X C B in
theorem uniform_of_short : UniformQuarticGI :=
  (shared_window main A e hm X C B).uniform

variable (Q : Large.Replay m (solvers main A))

include hm in
theorem replay_window (B : Large.TopProgram m (projections main base k e)) :
    HasWindow (replayProgram m r X.code Q.code B.code) :=
  shared_window main A e hm X Q.shortBlock B

include hm X Q in
theorem uniform_of_replay (B : Large.TopProgram m (projections main base k e)) : UniformQuarticGI :=
  (replay_window main A e hm X Q B).uniform

/-- The minimum register reserve suffices. The operation allowance and
the frame rates remain fixed independently of all runtime inputs. -/
theorem fixed_replay (X : Table.PreparedBlock 40 65 r)
    (Q : Large.Replay 65 (solvers main A))
    (B : Large.TopProgram 65 (projections main base k e)) :
    HasWindow (replayProgram 65 r X.code Q.code B.code) :=
  replay_window main A e le_rfl X Q B

end GI.Quartic.Model
