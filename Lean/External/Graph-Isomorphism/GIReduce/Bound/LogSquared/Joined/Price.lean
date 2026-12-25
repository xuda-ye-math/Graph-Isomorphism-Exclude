module

public import GIReduce.Bound.LogSquared.Joined.Power

@[expose] public section

/-!
# Uniform exponents for late comparisons at all addresses

The return exponent is fixed before choosing the comparison
allowance. The number of requests has no dependence on this exponent.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

variable {b m p fee : ℕ}

def rate (e b p : ℕ) := Early.exponent e (Cost.rate e b p)

theorem work_price (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (hf : fee ≤ Cost.workFee j p) (b : ℕ) :
    RowSource.joinedWork (Iteration.count F.degree (F.markCount true))
      (effort j e fee (Cost.workFee j p)) (returnCost j e b) fee ≤
        Cost.workFee j (rate e b p * 16) := by
  obtain ⟨h₁,h₂,_⟩ := Early.cover j e (Cost.rate e b p)
  have h₃ := Early.below j (rate e b p)
  have ht : Cost.rate e b p ≤ rate e b p :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hp : p ≤ rate e b p :=
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans ht
  have hw : Cost.workFee j p ≤ Cost.workFee j (rate e b p) := Cost.embed hp hp
  have he := (Cost.extra_bound j e b p).trans (Cost.embed ht ht)
  exact (charge (h₁.trans h₃) (h₂.trans h₃) ((rounds main y entry).trans (h₂.trans h₃))
    (hf.trans hw) hw he).trans (LogSquaredBudget.power le_rfl 16)

theorem call_price (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (m : ℕ) :
    RowSource.joinedCalls (Iteration.count F.degree (F.markCount true))
      (count j e (Cost.limit j m)) ≤ Cost.limit j (Early.exponent e m * 10) := by
  obtain ⟨h₁,h₂,h₃⟩ := Early.cover j e m
  unfold Cost.limit
  rw [pow_mul _ (Early.exponent e m)]
  exact requests h₁ h₂ ((rounds main y entry).trans h₂) h₃

end GI.LogSquared.Wide.Joined
end
