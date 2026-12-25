module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Replay
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Small.Merge

@[expose] public section

/-!
# The remaining vector algorithms after the small terminal

The installed vector script now uses only the common core search,
the split transcript and the affine transcript on overflow. Point
order, threshold comparison and small-index transport are provided
by the preceding proofs.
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

open GI.Quartic.Large.Linear.Jobs.VectorRAM

theorem vector_allowed {d : ℕ} {hd : 5 ≤ d} (a : Invocation (installedAt main d hd)) :
    VectorRAM.Serves a (VectorRAM.Allowed (Endgame.actual main)) := by
  refine VectorRAM.serves a
    (budgetGrants base 0 Relative.corePrice (Model.Installed.work 0)
      (Model.Installed.calls 0 d) (Model.Installed.rates 0) a.j)
    (vectorTerminal main a) ?_ ?_ (allows_split a)
  · dsimp only [Invocation.I,installedAt,OrdinaryRAM.install,Model.Installed.sources,
      vectorTerminal,Prepared.inputs,Prepared.withTables,Inputs.ofVectors]
  intro y s h src
  exact .inl ⟨⟨d,hd,a,y,s,h,src⟩,rfl⟩

theorem vector_of_overflow (walk : VectorRAM.Core.Computes)
    (large : Endgame.Overflow main) (divide : VectorRAM.Division) :
    ScriptFor main .vector := by
  refine ⟨Ordered.Used (Endgame.actual main),
    Ordered.play walk (Endgame.choose Endgame.small_terminal large) divide,?_⟩
  intro d hd a z hz live tag
  obtain ⟨l,trace,ok⟩ := (vector_allowed main a).dispatch z hz live tag
    (a.reached_order (vector_order main a) z hz)
  exact ⟨l,trace,ok,Ordered.packet a (vector_order main a) hz tag⟩

end GI.Quartic.Model.Reduced.Installed
