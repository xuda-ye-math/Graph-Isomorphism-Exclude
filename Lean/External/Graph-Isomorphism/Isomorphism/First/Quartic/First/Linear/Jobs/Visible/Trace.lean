module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Run
public import Isomorphism.First.Quartic.Ordinary.Layers.Script

@[expose] public section

/-!
# Actual visits and external requests of a visible auxiliary program

One script item is one call of the installed wire. The underlying
labels retain both the order of child visits and the flattened list
of external requests. No decoding of an arbitrary bit string is used.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (P : Plan R t e hd k) (f : R.ShortAnswers t.rules) (z : (extraJobs R t e hd k).Job)
    (A : Step P z)

def Trace (l : Layers.Script) : Prop :=
  let W := visibleWire R t e hd k
  ∃ xs : List (Wire.Label (family R t e hd k) (R.Request t.rules) (.inr z)),
    l = xs.map (fun b => (W.ask (.inr z) b,W.reply P f (.inr z) b)) ∧
      xs.filterMap Sum.getLeft? = A.visits f ∧
      xs.flatMap (Wire.requests P f (.inr z)) = A.body.requests f

end GI.Quartic.Large.Linear.Jobs.Visible

