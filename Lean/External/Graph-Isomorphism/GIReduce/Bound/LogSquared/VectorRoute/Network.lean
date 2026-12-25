module

public import GIReduce.Bound.LogSquared.VectorRoute.Install

@[expose] public section

/-!
# A pending solver with one homogeneous leaf and the active local branch
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)

universe i
open GI.Tasks
variable {l z h i₀ : ℕ} {X : Tariff.Auxiliary.{i}}
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))
    (hd : 5 ≤ d) (hp : 0 < e)
    (D : Affine.Irreducible d k) (ha : Affine.Priced D a l)

def install (hs : Hierarchy.comparisonWork r e w i₀ b ≤ z)
    (hc : Hierarchy.comparisonCalls r e w ≤ h)
    (hx : Equations.exponent e a l (branches b n) ≤ z)
    (ht : topWork r w b (vectorWork e r w b m) ≤ n)
    (hv : topCalls r w (topCalls r w t) ≤ h)
    (active : LocalCases y go hd k (Cost.workFee j n) (Cost.limit j h))
    (H : Leaf y (Early.rules e w A C) w u (Cost.workFee j m) (Cost.limit j t)) :
    Pending go main hd (Cost.workFee j z) (Cost.limit j h) :=
  Equations.network fee r i₀ main y A C he hw hu hf hr go hd hp D ha hs hc hx ht hv active
    (pairs main y A C hw hu fee r he hf hr hd H)


end GI.LogSquared.Wide.VectorRoute
end
