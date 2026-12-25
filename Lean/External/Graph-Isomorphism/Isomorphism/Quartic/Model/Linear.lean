module

public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Physical
public import Isomorphism.First.Quartic.First.Linear.Entry

@[expose] public section

/-!
# Installing the physical linear prefix

The probe runs on the initial visible frame. Its positive continuation
receives a single answer. The remaining computation sees the original
transcript only when both exits have failed.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary
open GI.Quartic.Large (Entry)
open GI.Quartic.Large.Linear (Probe Positive Residual)

variable {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : GI.CFSG.Factors) (A : Active base k)

abbrev hardRules (base : Frame.Raised.Plan) (k : ℕ) :=
  (Frame.Quartic.Model.plan base k).rules.aggregate

abbrev operation (base : Frame.Raised.Plan) (k : ℕ) :=
  (Frame.Quartic.Model.plan base k).rates.operation

def hard : Large.Linear.Family (hardRules base k) := fun d hd =>
  let C := Frame.Quartic.Model.core base k main hd
  let h := Frame.Quartic.Model.bounds base k
  Frame.Quartic.residual C h C.top (C.dispatch h (A d hd))

theorem lower_eq :
    (fun d hd => (hard main A d hd).lower (operation base k)) = solvers main A := rfl

variable (p : Probe m (hardRules base k) (operation base k) Entry)
    (a : Positive m (hardRules base k) (operation base k) Entry)
    (z : Residual m (hard main A) Entry)

def replay : Entry.Replay m (solvers main A) :=
  Large.Linear.entryReplay p a z

theorem replay_code :
    (replay main A p a z).code = Large.Linear.dispatch m p.code a.code z.code := rfl

include p a z in
theorem linear_window (e : ℕ) (hm : 65 ≤ m) (X : Table.PreparedBlock 40 m r)
    (L : RAM.QuarticProjection.Layers m (projections main base k e)) :
    HasWindow (layerProgram m r X.code (Large.Linear.dispatch m p.code a.code z.code) L.code) :=
  entry_window main A e hm X (replay main A p a z) L

end GI.Quartic.Model
