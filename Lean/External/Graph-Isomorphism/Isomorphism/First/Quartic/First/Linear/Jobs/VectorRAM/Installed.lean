module

public import GIReduce.Bound.Enumeration.Ordinary.Installed
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Select
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch

@[expose] public section

/-!
# Exposing the installed vector subroutine

The installed lookup uses the funded terminal tariff, the explicit
core walk, and the recursive split code. The equations here make the
choice of terminal procedure visible to the vector implementation.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (main : GI.CFSG.Factors)

variable {d : ℕ} {hd : 5 ≤ d}

theorem vector_rate (op : ℕ) (hd : 5 ≤ d) :
    AffineSolve.Enumeration.Uniform d (Row.Enumeration.publicFamily op d) (Row.Enumeration.base op)
      (Row.Enumeration.time op) (Row.Enumeration.count op) :=
  Row.Enumeration.uniform op hd

abbrev vectorTerminal (a : Invocation (installedAt main d hd)) :
    Prepared.Terminal a.R (plan (localPlan base 0 0 d) 0) (width (localPlan base 0 0 d) 0) :=
  Threshold.fromTables (installedAt main d hd).S (installedAt main d hd).h.paths
    (budgetGrants base 0 Relative.corePrice (Model.Installed.work 0)
      (Model.Installed.calls 0 d) (Model.Installed.rates 0) a.j)
    (Row.Enumeration.provider main 0 hd) (vector_rate 0 hd)

theorem vector_of_branches {ok : Regular.Layers.Source → Prop} (play : Visible.Plays ok)
    (terminal : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)),
      VectorRAM.Ends a (vectorTerminal main a) ok)
    (split : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)),
      VectorRAM.Splits a ok) :
    ScriptFor main .vector := by
  apply vector_of_service main play
  intro d hd a
  refine VectorRAM.serves a
    (budgetGrants base 0 Relative.corePrice (Model.Installed.work 0)
      (Model.Installed.calls 0 d) (Model.Installed.rates 0) a.j)
    (vectorTerminal main a) ?_ (terminal d hd a) (split d hd a)
  dsimp only [Invocation.I,installedAt,OrdinaryRAM.install,Model.Installed.sources,vectorTerminal,
    Prepared.inputs,Prepared.withTables,Inputs.ofVectors]

end GI.Quartic.Model.Reduced.Installed
