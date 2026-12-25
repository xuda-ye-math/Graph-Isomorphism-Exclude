module

public import GIReduce.Bound.LogSquared.Equations.Prices

@[expose] public section

/-!
# Separating the work exponent from the request exponent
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

open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w) (ht : F.Exact)
    (hg : g.measure ≤ Cost.extent j e ^ 10)
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))

def topWork (r : Tables.Rates) (w b m : ℕ) := ceiling w m (Hierarchy.exponent r w b) * 8
def topCalls (r : Tables.Rates) (w t : ℕ) := ceiling w t (Hierarchy.exponent r w 0) * 5

include hf hr hg in
theorem work_bound :
    fee + (scanBound F.degree + total (rowsBound j e) (Cost.workFee j m)
      (Cost.workFee j (Hierarchy.exponent r w b)) fee) ≤ Cost.workFee j (topWork r w b m) := by
  let a := Hierarchy.exponent r w b
  have hb : b ≤ a := (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have ht : a ≤ ceiling w m a := (le_max_right _ _).trans (le_max_right _ _)
  have hm : m ≤ ceiling w m a := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := room_at_limit j hr m a
  have h₃ := Early.below j (ceiling w m a)
  exact (work_power (h₁.trans h₃) ((degree_le_rows hg F).trans (h₂.trans h₃))
    (h₂.trans h₃) (hf.trans (Cost.embed (hb.trans ht) (hb.trans ht)))
    (Cost.embed hm hm) (Cost.embed ht ht)).trans (LogSquaredBudget.power le_rfl 8)

include hr in
theorem calls_bound (t : ℕ) :
    count (rowsBound j e) (Cost.limit j t) (Cost.limit j (Hierarchy.exponent r w 0)) ≤
      Cost.limit j (topCalls r w t) := by
  obtain ⟨h₁,h₂⟩ := room_at_limit j hr t (Hierarchy.exponent r w 0)
  conv_rhs => rw [topCalls,Cost.limit,pow_mul]
  exact calls_power h₁ h₂ (at_limit j ((le_max_left _ _).trans (le_max_right _ _)))
    (at_limit j ((le_max_right _ _).trans (le_max_right _ _)))

def pricedTop {t : ℕ}
    (pairs : Pairs F ht R (Early.rules e w A C) hd w u k (Cost.workFee j m) (Cost.limit j t)) :
    TopCases (hd := hd) go ht k (Cost.workFee j (topWork r w b m))
      (Cost.limit j (topCalls r w t)) := fun a z ho hl =>
  (together main y entry A C hw hu fee r he hf hr ht hg go pairs a z ho hl).price
    (work_bound (F := F) fee r hf hr hg) (calls_bound r hr t)


end GI.LogSquared.Wide.Equations
end
