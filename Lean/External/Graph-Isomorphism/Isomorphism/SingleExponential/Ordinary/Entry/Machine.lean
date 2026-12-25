module

public import GIReduce.Bound.SingleExponential.Ordinary.Charts
public import Isomorphism.SingleExponential.Ordinary.Entry.Mixed
public import Isomorphism.SingleExponential.Ordinary.Entry.Replay
public import Isomorphism.First.Quartic.Ordinary.RowSource.Entry
public import Isomorphism.Quartic.Model.Reduced.Remaining

@[expose] public section

/-!
# A single physical machine for every degree

The short timing and the structural view of the short chart are fixed
together. The root inputs use these same charts, and the mixed replay
uses exactly the semantic continuation at the public rule index.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.Model.Reduced.Installed (base installedAt Ready)
open GI.Quartic.Large.Linear.Engine (traversal)
open GI.RAM.Auxiliary.SingleExponential (Solver Physical)

variable {β : ℕ} [Cells β] (main : GI.CFSG.Factors) (aux : Solver) (physical : Physical aux)

abbrev resources (B : Components) : Prop :=
  letI := structuralCells (β := β)
  letI := Timing.chart main aux physical
  Ready main GI.RAM.First.Quartic.Inflation.Solvable.solver B

abbrev registers := GI.Enumeration.Table.reserve

abbrev operations (B : Components) :=
  letI := structuralCells (β := β)
  B.devices (traversal GI.RAM.First.Quartic.Inflation.Solvable.solver)
    registers (Invocation.exitPower (Frame.Enumeration.Model.plan base 0))

abbrev installedFamily :
    letI := structuralCells (β := β)
    Family (plan base 0 0).rules.aggregate :=
  fun _ hd => continuation main aux base 0 hd

def machine (B : Components) (h : resources main aux physical B) :
    MixedMachine registers (installedFamily main aux) := by
  let P := Regular.Layers.prepare registers
  let D := operations B
  refine ⟨P.paidCode D.kernels,P.coefficient D.kernels,65*P.exponent D.kernels,?_⟩
  intro d hd j F he entry compact hn f hf v out seen s hs hd'
  let := structuralCells (β := β)
  let := Timing.chart main aux physical
  let U := installedAt main d hd
  have ok : D.Runs U registers :=
    B.runs (traversal GI.RAM.First.Quartic.Inflation.Solvable.solver) registers
      (Invocation.exitPower (Frame.Enumeration.Model.plan base 0)) (U := U)
      (Components.exitPower_eq base 0 GI.Vector.Homogeneous.Relative.corePrice
        (GI.Quartic.Model.Installed.work 0) (GI.Quartic.Model.Installed.rates 0)
        (GI.Quartic.Model.Installed.calls 0) d) (h d hd)
  exact run_mixed U D P ok le_rfl j F he entry compact hn f hf v out seen s hs hd'

def installedReplay (B : Components) (h : resources main aux physical B) :
    GI.Quartic.Large.Entry.Replay GI.Enumeration.Table.reserve
      (fun _ hd => installed main aux base 0 hd) :=
  replay (machine main aux physical B h) GI.RAM.First.Quartic.Inflation.Solvable.solver

end GI.SingleExponential.Frames
