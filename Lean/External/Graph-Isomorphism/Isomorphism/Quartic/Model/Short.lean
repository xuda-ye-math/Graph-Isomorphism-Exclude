module

public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Graph
public import Isomorphism.First.Quartic.First.Replay.Compile

@[expose] public section

/-!
# Reusing an exact-frame block on the promoted input

A short call is converted to one internal request. The same compilation
works when each turn of the short computation is implemented by replaying
the visible transcript. Both programs below depend only on finite code
and the fixed table and register parameters.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary
open GI.Graph.FirstPlans.Alternative.Promoted (shortCompiler)

def promoted (m : ℕ) (body : RAM.Block) : RAM.Block :=
  body.substitute (Large.ShortBlock.call shortCompiler m)

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors) (A : Active base k) (e : ℕ)
    (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m r)

include hm

theorem promoted_window (C : Large.ShortBlock m (solvers main A))
    (R : Large.SecondBlock m (second main A e)) :
    HasWindow (program m r X.code (promoted m C.code) R.code) :=
  window main A e hm X
    (C.first e (Exact.layers (Frame.Quartic.Model.rules base k).index e)) R

theorem replay_first_window (Q : Large.Replay m (solvers main A))
    (R : Large.SecondBlock m (second main A e)) :
    HasWindow (program m r X.code (promoted m (Large.Replay.block m Q.code)) R.code) :=
  promoted_window main A e hm X Q.shortBlock R

end GI.Quartic.Model
