module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Inputs
public import Isomorphism.First.Quartic.Ordinary.Provenance.Anchor

@[expose] public section

/-!
# Relating the auxiliary visit list to mixed reachability

For a prepared input, the trace at an auxiliary node is precisely
the list obtained by running that input's action with the program's
actual recall function. The extra predicate can therefore be True.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.Faithful.Ordinary.Frame

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

theorem auxiliary_of_clear (h : a.I.Clear) : a.AuxiliaryStep (fun _ => True) :=
  fun z _ _ => h z (a.P.recall (.inr z)) a.f

end GI.Quartic.OrdinaryRAM.Invocation
