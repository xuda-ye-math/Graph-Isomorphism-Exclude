module

public import GIReduce.Bound.Enumeration.Ordinary.Search
public import GIReduce.Vector.Homogeneous.Enumeration.Pack

@[expose] public section

/-!
# One visible table tariff for every permutation degree
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

def publicFamily (op _d : ℕ) := publicRates op
def base (op : ℕ) := publicRates op
def time (op : ℕ) := (publicRates op).mixed.work
def count (op : ℕ) := (publicRates op).localPrice.calls

theorem uniform (op : ℕ) {d : ℕ} (hd : 5 ≤ d) :
    AffineSolve.Enumeration.Uniform d (publicFamily op d) (base op) (time op) (count op) :=
  ⟨rfl,rfl,fun _ _ => GI.Enumeration.old_eval_le hd _ _,fun _ _ => le_rfl⟩

end GI.Vector.Homogeneous.Terminal.Row.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tables GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

namespace Model

open GI.Enumeration.Exact.Funding (Capped)

variable (rows : ℕ → Rates) (r₀ : Rates) (w₀ c₀ : Monomial)
    (price : ∀ d, 5 ≤ d → AffineSolve.Enumeration.Uniform d (rows d) r₀ w₀ c₀)

def tableCalls (d : ℕ) := AffineSolve.Enumeration.count (rows d)

include price in
theorem tableCapped :
    Capped (AffineSolve.Enumeration.cap c₀) (tableCalls rows) :=
  fun d hd _ hn => AffineSolve.Enumeration.count_le hn (price d hd)

end Model
end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration.Model

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Enumeration.Exact

variable (base : Raised.Plan) (k : ℕ) (op : ℕ)

variable {β : ℕ} [GI.Enumeration.Cells β]

theorem capped :
    Funding.Capped (AffineSolve.Enumeration.cap (Row.Enumeration.count op)) (tableCalls (Row.Enumeration.publicFamily op)) :=
  tableCapped (Row.Enumeration.publicFamily op) (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op)
    (fun _ hd => Row.Enumeration.uniform op hd)

def publicPlan :=
  Funding.fixed base k Relative.corePrice
    (Threshold.work (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op))
    (AffineSolve.Enumeration.cap (Row.Enumeration.count op)) (AffineSolve.Enumeration.rates (Row.Enumeration.base op))

end GI.Faithful.Ordinary.Frame.Enumeration.Model
