module

public import GIReduce.Bound.LogSquared.Equations.Branches

@[expose] public section

/-!
# A common pending service with explicit linear and local obligations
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
variable {v l p t n : ℕ} (fee : ℕ) (r : Tables.Rates) (i₀ : ℕ)
    (main : GI.CFSG) (y : Track.Ticket R e) (A C : Monomial)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (hf : fee ≤ Cost.workFee j l) (hr : tablePower e ≤ w)
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))
    (hd : 5 ≤ d) (hp : 0 < e) (D : Affine.Irreducible d k) (ha : Affine.Priced D a b)

def network (hs : Hierarchy.comparisonWork r e w i₀ l ≤ p)
    (hc : Hierarchy.comparisonCalls r e w ≤ t)
    (hx : exponent e a b (branches l n) ≤ p)
    (ht : topWork r w l m ≤ n) (hv : topCalls r w v ≤ t)
    (active : LocalCases y go hd k (Cost.workFee j n) (Cost.limit j t))
    (pairs : PairCases y (Early.rules e w A C) hd w u k (Cost.workFee j m) (Cost.limit j v)) :
    Pending go main hd (Cost.workFee j p) (Cost.limit j t) :=
  pending fee r i₀ main y A C he hw hu hf go hd hp D ha hs hc hx
    (both main y A C hw hu fee r he hf hr go hd ht hv active pairs)


end GI.LogSquared.Wide.Equations
end
