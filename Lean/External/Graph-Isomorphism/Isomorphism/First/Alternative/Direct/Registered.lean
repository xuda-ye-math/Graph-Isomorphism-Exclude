module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Alternative.Stack
public import Isomorphism.First.Alternative.Direct.Local

@[expose] public section

/-!
# Registered graph assembly with verified small entries

The remaining stack hypothesis concerns only the large local expansion.
It does not need the threshold test, a recursive implementation or
any code for a small entry. A rejected proposal inside a large
dialogue can still require a direct call.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Direct

variable {ctx : Interface} {k : ℕ} (M : Strategy) (e : ℕ)
    (caller : Caller ctx (inner k) M.tables) (K : Large k (drivers M e))

def linked : PayloadImplementation ctx :=
  Alternative.stack M e caller (stack M e K)

theorem linked_program : (linked M e caller K).program =
    caller.code.link (RAM.Driver.program registers (dispatch k K.body)) := rfl

theorem linked_price :
    let t := max caller.k (max 120 K.b + 1 + 8 * M.params.branch + 1)
    let w := work M.rates (intersectionWork M e)
    let I := linked M e caller K
    I.C = (caller.A + (206 + K.A + RAM.Window.directFactor (3+k) + 11)) * 3 ^ t ∧
      I.a = (w.param + 1) * t ∧ I.b = (4 * w.size + 1) * t :=
  Alternative.stack_price M e caller (stack M e K)

end GI.Graph.FirstPlans.Alternative.Direct

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative.Direct

variable (c : Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

theorem main_of_models_and_largeStack {ctx : Graph.Interface} {k : ℕ}
    (controller : Graph.Controller ctx)
    (caller : Caller ctx (inner k) (frameTables r h))
    (K : Large k (registeredDrivers c r h ordinary correct priced)) :
    UniformGI :=
  main_of_payload_services controller (linked (registeredStrategy c r h ordinary correct priced)
    r.operation caller K)

end GI
