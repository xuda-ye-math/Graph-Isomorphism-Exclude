module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Provenance.Step
public import Isomorphism.First.Quartic.Ordinary.Residual.Traversal

@[expose] public section

/-!
# Closing the slot condition from auxiliary reentry

This lemma accepts an address proof at every reached auxiliary job.
The ordinary cases and the entry frame have already been handled.
The conclusion is exactly the geometric invariant needed by the
two-stage layer reader.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Components

open GI.Bound GI.Faithful.Ordinary.Frame

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)
    (find w : Monomial) (r : Tables.Rates) (c : ℕ → Monomial)
    (get : Sources (tariff base k find w r c) k)

theorem clipped_of_auxiliary
    (aux : ∀ d (hd : 5 ≤ d) (a : Invocation (install main get d hd)),
      a.AuxiliaryStep (fun _ => True)) :
    clipped base k main find w r c get :=
  fun d hd a _ hy => a.visited_pointwise (aux d hd a) hy

end GI.Quartic.OrdinaryRAM.Components
