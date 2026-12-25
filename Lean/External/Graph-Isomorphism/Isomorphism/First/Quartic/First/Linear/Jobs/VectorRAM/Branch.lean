module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Events

@[expose] public section

/-!
# The selected split on a live vector port

The semantic test supplies a restriction with a primitive block
system. The physical controller has to reconstruct this information
from the public vector packet. The source predicate and event list
below keep the original packet and the original callback semantics.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

variable (a : Invocation U) {z : a.X.Job} (c : Port z)

abbrev branch (r : c.job.problem.Restriction) :
    Local a z (localWork t.other a.j) (localCalls t.other a.j) :=
  splitCase (vectorInclusion a.R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments a.R t e))
    (extraInclusion a.R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments a.R t e)) U.S.models U.S.estimates
    U.h.paths c.job.frame c.job.problem c.job.bounded c.job.roots c.job.reached
    c.job.localMass (.inr z) (a.P.recall (.inr z)) c.label c.mass c.job.pair c.finish
    c.sound r.branch

def Splits (ok : Regular.Layers.Source → Prop) : Prop :=
  ∀ z : a.X.Job, a.reached z → ∀ (c : Port z) (r : c.job.problem.Restriction),
    c.job.problem.findCore = .inr r → Captures a z (branch a c r) ok

end GI.Quartic.Large.Linear.Jobs.VectorRAM

