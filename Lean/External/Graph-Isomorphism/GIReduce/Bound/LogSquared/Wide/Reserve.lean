module

public import GIReduce.Bound.LogSquared.Wide.ChildBound
public import GIReduce.Bound.LogSquared.Wide.Adapt

@[expose] public section

/-!
# A uniform reserve for terminal descendants

The reserve depends only on the root. Its payload price uses the
squared-log scale while the degree cap uses the polynomial scale.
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

open Child
structure Reserve (R : Frame j) (e : ℕ) (c : Rules) (u : ℕ) : Prop where
  bits : (((d+2)*j.measure)^sizePower e)^packetExponent ≤ c.prices.bits.eval (scale d) j.measure
  ambient : (Raised.increase (Raised.index (power e))).eval (d+2) (Nat.clog 2 j.measure+1) ≤
    c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)
  index : Raised.index (power e) ≤ c.index
  degree : sourcePower e ≤ u

variable (main : GI.CFSG) (r : Reserve R e c u) (h : Child y H)

include main r h in
theorem space : Zero.Space R c u H where
  bits := (Nat.pow_le_pow_left (size main h) _).trans r.bits
  ambient := (ambient main h).trans (Nat.mul_le_mul_left _ r.ambient)
  index ht := by
    have hb := top_bound main h
    rw [ht,Nat.zero_add] at hb
    exact hb.trans (Nat.pow_le_pow_right (by unfold CurrentTop.parameter; omega) r.index)
  compact hj := (source main h hj).trans (Nat.pow_le_pow_right (by omega) r.degree)

def returnCost (j : Internal d) (e a : ℕ) :=
  LogSquaredBudget a (Stair.price a) (((d+2)*j.measure)^sizePower e) d

variable {X : Tariff.Auxiliary.{i}} (hd : 5 ≤ d) (a : ℕ)
    (go : Respond R e X c w u (Sum.inl y))

def restore (main : GI.CFSG) (r : Reserve R e c u) (h : Child y H)
    (hd : 5 ≤ d) (a : ℕ) :
    Fragment go v.Reply v.Good True H.taskMass 0 (returnCost j e a) 1 :=
  (Zero.choose H go (space main r h) hd a (port h X)).price
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (size main h) _) _))
    le_rfl

end Track
end GI.LogSquared.Wide
end
