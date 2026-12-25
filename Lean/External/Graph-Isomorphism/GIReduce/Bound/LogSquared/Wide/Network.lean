module

public import GIReduce.Bound.LogSquared.Wide.OrdinaryCount

@[expose] public section

/-!
# One recursive program for all reached ordinary and auxiliary jobs

Only the ordinary address is needed initially. All subsequent calls
use the same type of packets and the original input's size parameters.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}
variable {y : Ticket R e} {H : Frame v}

structure Network (R : Frame j) (main : GI.CFSG) (hd : 5 ≤ d)
    (c : Rules) (w u e a b m : ℕ) where
  X : Tariff.Auxiliary.{i}
  reserve : Reserve R e c u
  enough : ShortClass.degreePower+1 ≤ e
  fee : Ticket R e → ℕ
  fees : ∀ y, fee y ≤ Cost.workFee j b
  regular : ∀ (y : Ticket R e) (go : Respond R e X c w u (Sum.inl y)),
    Pending go main hd (Cost.workFee j b) (Cost.limit j m)
  extra : ∀ (z : X.Job) (go : Respond R e X c w u (Sum.inr z)),
    Action go (Cost.workFee j (Cost.coefficient e a b)) (Cost.limit j (Cost.requests e m))

namespace Network
variable {main : GI.CFSG} {hd : 5 ≤ d} (D : Network.{i} R main hd c w u e a b m)

def actions : Actions R c w u (family R e D.X)
    (Cost.workFee j (Cost.coefficient e a b)) (Cost.limit j (Cost.requests e m))
  | .inl y,go => (D.regular y go).regularAction D.reserve D.enough a (D.fee y) (D.fees y)
  | .inr z,go => D.extra z go

def tree (he : R.Exact) (hm : 0 < R.taskMass) : Tree R c w u :=
  D.actions.tree (Sum.inl (Ticket.initial R he hm)) rfl rfl rfl (fun _ h => h)

variable (he : R.Exact) (hm : 0 < R.taskMass)

theorem correct : (D.tree he hm).program.Correct valid := D.actions.correct

theorem balanced : (D.tree he hm).program.Balanced := D.actions.balanced

theorem priced (hj : j.Compact) :
    (D.tree he hm).program.Priced (Cost.workFee j (Cost.coefficient e a b))
      ((d+2+j.degree)^(6*Cost.requests e m)) := by
  refine ⟨D.actions.priced.work,?_⟩
  intro x r f
  exact (D.actions.priced.calls x r f).trans
    (Nat.add_le_add_right (Cost.compact_calls hj (Cost.requests e m)) _)

end Network
end Track
end GI.LogSquared.Wide
end
