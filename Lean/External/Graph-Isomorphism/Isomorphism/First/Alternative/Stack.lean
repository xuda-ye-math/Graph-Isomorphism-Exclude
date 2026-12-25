module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Alternative.Window
public import Isomorphism.First.Driver.Program
public import Isomorphism.First.Registered

@[expose] public section

/-!
# The registered solver with a local recursive program

The compact routine now needs proofs only for entry and resume
intervals at a single node. The verified stack program implements
recursion and the table caller runs against its actual output.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative

open GI.RAM GI.Faithful

variable {ctx inner : Interface} (M : Strategy) (e : ℕ)
    (caller : Caller ctx inner M.tables) (K : Stack inner (drivers M e))

def stack : PayloadImplementation ctx :=
  window M e caller K.program (K.A + 11) (K.k + 1 + 8 * M.params.branch)
    (K.execute (correct M e) (branches M e))

/-- The two programs are linked without an oracle or a runtime exponent. -/
theorem stack_program : (stack M e caller K).program = caller.code.link K.program := rfl

theorem stack_price :
    let t := max caller.k (K.k + 1 + 8 * M.params.branch + 1)
    let w := work M.rates (intersectionWork M e)
    let I := stack M e caller K
    I.C = (caller.A + (K.A + 11)) * 3 ^ t ∧
      I.a = (w.param + 1) * t ∧ I.b = (4 * w.size + 1) * t := ⟨rfl, rfl, rfl⟩

end GI.Graph.FirstPlans.Alternative

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans

variable (c : Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

/-- The exponent for local operations is the one used in the fixed table rates. -/
def registeredDrivers : Drivers :=
  Alternative.drivers (registeredStrategy c r h ordinary correct priced) r.operation

theorem main_of_models_and_windowStack {ctx inner : Graph.Interface}
    (controller : Graph.Controller ctx)
    (caller : Caller ctx inner (frameTables r h))
    (K : Stack inner (registeredDrivers c r h ordinary correct priced)) :
    UniformGI :=
  main_of_payload_services controller (Alternative.stack
    (registeredStrategy c r h ordinary correct priced) r.operation caller K)

end GI
