module

public import GIReduce.Bound.SingleExponential.Ordinary.Cells
public import GIReduce.Bound.SingleExponential.Ordinary.Execution
public import GIReduce.Bound.Enumeration.Ordinary.Installed

@[expose] public section

/-!
# One ordinary rule over all degree parameters

The public row rates are constant in the degree. Consequently all
executions can share the same aggregate call bound, with no extra
renaming of requests when installing the solver.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (base : Raised.Plan) (k op : ℕ)

variable {β : ℕ} [GI.Enumeration.Cells β]

def tariff : Raised.Plan :=
  Model.budgeted base k Relative.corePrice
    (Threshold.work (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op))
    (Model.tableCalls (Row.Enumeration.publicFamily op) 0)
    (AffineSolve.Enumeration.rates (Row.Enumeration.base op))

abbrev plan := Model.plan (tariff base k op) k
abbrev publicRules := rules (plan base k op).rules.aggregate

variable (main : GI.CFSG.Factors) {d : ℕ} (hd : 5 ≤ d)

abbrev core := Model.core (tariff base k op) k main hd
abbrev bounds := Model.bounds (tariff base k op) k

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def frameActions :
    Active (plan base k op) (Model.width (tariff base k op) k) hd k :=
  Model.tableAt base k main (Row.Enumeration.publicFamily op)
    (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op)
    (fun _ hd => Row.Enumeration.provider main op hd)
    (fun _ hd => Row.Enumeration.uniform op hd) d hd

def ordinary : Ordinary.Exact.Solver (publicRules base k op) d :=
  let S := core base k op main hd
  let h := bounds base k op
  execute S h (Core.top S) (Core.dispatch S h (frameActions base k op main hd))

theorem ordinary_correct : (ordinary base k op main hd).Correct :=
  let S := core base k op main hd
  let h := bounds base k op
  execute_correct S h (Core.top S) (Core.dispatch S h (frameActions base k op main hd))

theorem ordinary_priced :
    GI.SingleExponential.Exact.Priced (ordinary base k op main hd) :=
  let S := core base k op main hd
  let h := bounds base k op
  execute_priced S h (Core.top S) (Core.dispatch S h (frameActions base k op main hd))

end GI.SingleExponential.Frames
