module

public import Isomorphism.LogSquared.TablePlan

@[expose] public section

/-!
# Pricing a standalone table call

The answer service is charged separately at every reached intersection.
The hypotheses on that service concern compact instances only.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Matching
open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    (H : Hint d R μ)

variable {u N : ℕ}

def localA (r : Rates) :=
  r.localPrice.work.param + (r.localPrice.calls.param + r.localPrice.bits.param * exponent r.operation)

def localB (r : Rates) (u : ℕ) :=
  u*r.localPrice.work.size +
    (u*r.localPrice.calls.size + u*r.localPrice.bits.size * exponent r.operation) + 1

theorem rate (p : Monomial) (d : ℕ) (hn : n ≤ (N+2)^u) :
    p.eval (Scales.mk d).P n ≤ LogSquaredBudget p.param (u*p.size) N d := by
  rw [LogSquaredBudget.scale,pow_mul]
  exact p.mono_size _ hn

theorem cap_rate (r : Rates) (d s : ℕ) (hn : n ≤ (N+2)^u) :
    (cap r d s n).work ≤ LogSquaredBudget (localA r) (localB r u) N d :=
  LogSquaredBudget.sum (rate r.localPrice.work d hn)
    (LogSquaredBudget.product (rate r.localPrice.calls d hn)
      (LogSquaredBudget.power (rate r.localPrice.bits d hn) (exponent r.operation)))

def totalA (r : Rates) (a : ℕ) := localA r + (r.localPrice.calls.param + a)
def totalB (r : Rates) (u b : ℕ) := localB r u + (u*r.localPrice.calls.size + b) + 1

variable (main : CFSG) (hd : 5 ≤ d) (hk : d ≤ k)
    (hv : Visible μ t) (f : Replies d) (hn : t.measure R ≤ (N+2)^u)

include hn in
theorem total {a b : ℕ} (cost : Internal d → ℕ)
    (hc : ∀ j, Reached d s j → cost j ≤ LogSquaredBudget a b N d) :
    (solve H main hd hk hv).totalCost f cost ≤
      LogSquaredBudget (totalA rates a) (totalB rates u b) N d := by
  obtain ⟨hw,hq,_⟩ := solve_price H main hd hk hv f
  refine LogSquaredBudget.sum (hw.trans (cap_rate rates d s hn))
    ((Query.map_sum_le _ _ _ ?_).trans (LogSquaredBudget.product
      (hq.trans (rate rates.localPrice.calls d hn)) (le_refl (LogSquaredBudget a b N d))))
  exact fun j hj => hc j (solve_shape H main hd hk hv f j hj)

end GI.LogSquared.Matching
end
