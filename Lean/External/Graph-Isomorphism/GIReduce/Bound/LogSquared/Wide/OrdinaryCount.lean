module

public import GIReduce.Bound.LogSquared.Wide.OrdinaryWork

@[expose] public section

/-!
# Polynomial count of packets issued at an ordinary node

Count calls in the original measure even for uncompressed input.
At a compact root convert the final estimate to a degree bound.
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
open GI.Tables
namespace Cost
variable {N n t q fee work extra : ℕ}

def requests (e m : ℕ) :=
  (max 3 (3+exponent e)+1) + (max m 1 + 1)

theorem count (main : GI.CFSG) (y : Ticket R e) :
    (7+6*y.frame.taskMass)*(((d+2)*j.measure)^m+2) ≤ ((d+2)*j.measure)^requests e m := by
  have hn := (by decide : 2 ≤ 16).trans (j.min_measure.trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)))
  have hm := (full_mass main y.reached).trans
    (Child.power_bound e d j.measure ((by decide : 2 ≤ 16).trans j.min_measure))
  exact Size.mul (visits hn hm) (Size.plus hn le_rfl (Size.one hn))

theorem compact_calls (hj : j.Compact) (t : ℕ) :
    ((d+2)*j.measure)^t ≤ (d+2+j.degree)^(6*t) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Size.mul (Size.one (Nat.le_add_right _ _))
    ((j.compressed_size hj).trans (Nat.pow_le_pow_left (by omega) 5))) _

def workFee (j : Internal d) (b : ℕ) := LogSquaredBudget b b j.measure d
def limit (j : Internal d) (m : ℕ) := ((d+2)*j.measure)^m

end Cost

variable {X : Tariff.Auxiliary.{i}} {hd : 5 ≤ d} {main : GI.CFSG}
    {go : Respond R e X c w u (Sum.inl y)}

def Pending.regularAction
    (S : Pending go main hd (Cost.workFee j b) (Cost.limit j m))
    (r : Reserve R e c u) (he : ShortClass.degreePower+1 ≤ e)
    (a fee : ℕ) (hf : fee ≤ Cost.workFee j b) :
    Action go (Cost.workFee j (Cost.coefficient e a b)) (Cost.limit j (Cost.requests e m)) :=
  (S.action r he fee a).widen go (Cost.work_bound (a := a) main y hf le_rfl)
    (Cost.count (m := m) main y)

end Track
end GI.LogSquared.Wide
end
