module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Inputs
public import Isomorphism.Quartic.Model.Reduced.Scripts
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Installed

@[expose] public section

/-!
# Point order and permutation sources on all visited vector inputs

The initial linear job receives a duplicate-free order from the
live elementary window. The simultaneous induction over ordinary and
auxiliary nodes propagates that fact through the installed execution.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

theorem ordinary_order : a.OrdinaryStep (Prepared.orderedJob a.R t e hd k) :=
  fun y _ hp => (a.site y).trace_initial _
    ⟨fun _ _ ordered => ordered,fun _ => True.intro,fun _ => a.correct _⟩ hp (a.row_lifts y _)

theorem auxiliary_order (h : Prepared.KeepsOrder a.I) :
    a.AuxiliaryStep (Prepared.orderedJob a.R t e hd k) := by
  intro z _ hz
  exact h z (a.P.recall (.inr z)) a.f ⟨a.hf,fun _ => a.correct _⟩ hz

theorem reached_order (h : Prepared.KeepsOrder a.I) (z : a.X.Job) (hz : a.reached z) :
    Prepared.orderedJob a.R t e hd k z :=
  a.path_anchor (Prepared.orderedJob a.R t e hd k)
    a.ordinary_order (a.auxiliary_order h) hz

end GI.Quartic.OrdinaryRAM.Invocation

namespace GI.Quartic.Model.Reduced.Installed

open GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.Model.Installed (sources)

theorem vector_order (main : GI.CFSG.Factors) {d : ℕ} {hd : 5 ≤ d}
    (a : Invocation (installedAt main d hd)) : Prepared.KeepsOrder a.I := by
  unfold Invocation.I installedAt OrdinaryRAM.install sources
  apply Prepared.withTables_order

end GI.Quartic.Model.Reduced.Installed
