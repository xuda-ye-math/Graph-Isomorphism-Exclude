module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Output
public import Isomorphism.Quartic.Model.Reduced.Scripts

@[expose] public section

/-!
# A single polynomial price for the installed auxiliary traces

Only two exponents occur in either length bound. Their equality to
the degree-independent exponents follows from the plan identities.
The billing argument then supplies uniform constants for all
reachable live calls, before the degree is chosen.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width enough)
open GI.Quartic.Model.Installed (localPlan)
open GI.Quartic.Large.Linear.Jobs
open GI.Quartic.Large.Linear.Jobs.Visible

variable (main : GI.CFSG.Factors)

theorem uses_attachments {d : ℕ} {hd : 5 ≤ d} (a : Invocation (installedAt main d hd)) :
    Limits.UsesAttachments a :=
  ⟨enough (localPlan base 0 0 d) 0,rfl⟩

theorem trace_price : TracePrice main := by
  let u := vectorPower (plan base 0) (width base 0)
  let v := ChartRAM.chartPower (plan base 0)
  apply tracePrice_of_lengths main (Limits.input_poly u v) (Limits.output_poly u v)
  · intro d hd a N hn z _ _
    have h := Limits.word_bound a hn z
    rw [vectorPower_eq _ base _ 0,ChartRAM.chartPower_eq _ base _ 0] at h
    exact h
  intro d hd a N hn z
  have h := Limits.reply_bound a hn (uses_attachments main a) z
  unfold Limits.answerBound at h
  rw [vectorPower_eq _ base _ 0,ChartRAM.chartPower_eq _ base _ 0] at h
  exact h

end GI.Quartic.Model.Reduced.Installed

