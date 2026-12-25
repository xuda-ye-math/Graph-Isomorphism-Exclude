module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Inputs
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Ordinary
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Installed

@[expose] public section

/-!
# Eligibility of every attachment reached from an installed root

The proof follows the actual mixed path. Ordinary steps cannot reach
a private attachment. Vector steps construct a certified attachment
from the table and the probe. The preliminary charts themselves can
return only to ordinary children. Hence a physical attachment handler
does not need a semantic test of table correctness.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

theorem auxiliary_meets (good : a.I.Gated) :
    a.AuxiliaryStep (Prepared.admissibleJob a.R t e hd k) := by
  intro z _ _
  exact good z (a.P.recall (.inr z)) a.f ⟨a.hf,fun w => a.correct _⟩

theorem reached_gate (good : a.I.Gated) (z : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment a.R t e)
    (hz : a.reached (.inr (.inr z))) : z.gate :=
  a.path_anchor (Prepared.admissibleJob a.R t e hd k) a.ordinary_meets
    (a.auxiliary_meets good) hz

end GI.Quartic.OrdinaryRAM.Invocation

namespace GI.Quartic.Model.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)
    {d : ℕ} {hd : 5 ≤ d}

theorem sources_gated {j : GI.Faithful.Internal d} (R : Frame j) (he : R.Exact) (hm : 0 < R.taskMass) :
    (sources base k main op d hd R he hm).Gated := by
  unfold sources
  apply Prepared.withTables_gated

variable (a : Invocation (install main (sources base k main op) d hd))

theorem attachment_gate (z : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment a.R _ _) (hz : a.reached (.inr (.inr z))) :
    z.gate :=
  a.reached_gate (sources_gated base k main op a.R a.he a.hm) z hz

end GI.Quartic.Model.Installed
