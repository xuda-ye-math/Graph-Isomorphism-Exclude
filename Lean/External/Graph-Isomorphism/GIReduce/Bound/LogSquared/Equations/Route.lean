module

public import GIReduce.Bound.LogSquared.Equations.Residual

@[expose] public section

/-!
# Combining the compact and two-sided tests under the root price
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

variable (A : Affine.Irreducible d k) (ha : Affine.Priced A a b)
    (hg : g.measure ≤ Cost.extent j e ^ 10)

def exponent (e a b m : ℕ) :=
  max (rate e a b) (rate e 1 1 * 28 + m + 1)

include hg in
theorem allowance :
    units q + Cost.workFee j m ≤ Cost.workFee j (exponent e a b m) := by
  have h := (units_bound q).trans (LogSquaredBudget.power (reprice hg hd 1 1) 28)
  have hh := LogSquaredBudget.sum h (le_refl (LogSquaredBudget m m j.measure d))
  exact hh.trans (Cost.embed ((Nat.le_succ _).trans (le_max_right _ _)) (le_max_right _ _))

def route (next : Remaining go hd F k (Cost.workFee j m) calls) :
    Track.Equation go hd F (Cost.workFee j (exponent e a b m)) calls :=
  choose go A ha hg (le_max_left _ _) fun q hl =>
    ((screenResult go q hl next).charge (units q)).price (allowance q hg) le_rfl


end GI.LogSquared.Wide.Equations
end
