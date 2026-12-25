module

public import GIReduce.Bound.Enumeration.Ordinary.Complete

@[expose] public section

/-!
# Installed ordinary solver at enumeration cost
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration.Model

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Enumeration.Exact

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)

variable {β : ℕ} [GI.Enumeration.Cells β]

def installed :
    Funding.Actions base k Relative.corePrice
      (Threshold.work (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op))
      (AffineSolve.Enumeration.rates (Row.Enumeration.base op)) (tableCalls (Row.Enumeration.publicFamily op)) :=
  tableActions base k main (Row.Enumeration.publicFamily op) (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op)
    (fun _ hd => Row.Enumeration.provider main op hd) (fun _ hd => Row.Enumeration.uniform op hd)

variable {d : ℕ} (hd : 5 ≤ d)

def ordinary : Ordinary.Exact.Solver (rules (publicPlan base k op) k) d :=
  Funding.solver base k Relative.corePrice
    (Threshold.work (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op))
    (AffineSolve.Enumeration.cap (Row.Enumeration.count op)) (AffineSolve.Enumeration.rates (Row.Enumeration.base op))
    main (tableCalls (Row.Enumeration.publicFamily op) d) hd (installed base k main op d hd)

theorem ordinary_correct : (ordinary base k main op hd).Correct :=
  Funding.solver_correct _ _ _ _ _ _ _ _ _ _

theorem ordinary_priced : GI.Enumeration.Exact.Priced (ordinary base k main op hd) :=
  Funding.solver_priced _ _ _ _ _ _ _ _ _ _ (capped op d hd)

end GI.Faithful.Ordinary.Frame.Enumeration.Model
