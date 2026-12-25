module

public import GIReduce.Bound.LogSquared.Equations.Route
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Copy

@[expose] public section

/-!
# One residual interface for the ordinary and duplicated frames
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
variable {v l p t : ℕ} (fee : ℕ) (r : Tables.Rates) (i₀ : ℕ)
    (main : GI.CFSG) (y : Track.Ticket R e) (A C : Monomial)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (hf : fee ≤ Cost.workFee j l)
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))
    (hd : 5 ≤ d) (hp : 0 < e) (D : Affine.Irreducible d k) (ha : Affine.Priced D a b)

abbrev Both (go : Respond R e X c w u (Sum.inl y)) (hd : 5 ≤ d) (k work calls : ℕ) :=
  ∀ {g : Internal d} (F : Frame g), Mixed.Source y.frame F → F.Exact → g.measure ≤ Cost.extent j e ^ 10 →
    Remaining go hd F k work calls

def pending (hs : Hierarchy.comparisonWork r e w i₀ l ≤ p)
    (hc : Hierarchy.comparisonCalls r e w ≤ t)
    (hr : exponent e a b m ≤ p)
    (next : Both y go hd k (Cost.workFee j m) (Cost.limit j t)) :
    Pending go main hd (Cost.workFee j p) (Cost.limit j t) := by
  apply Hierarchy.assembled fee r i₀ main y A C he hw hu hf go hd hp hs hc
  · have hg := regular main y
    have H := next y.frame (Mixed.Source.direct _) y.exact hg
    exact fun q => (route go D ha hg H q).price (Cost.embed hr hr) le_rfl
  intro z
  have hg := copied main y z
  have H := next (y.frame.originalFrame z) (Mixed.Source.copy _ z)
    (y.frame.original_top y.exact z) hg
  exact fun q => (route go D ha hg H q).price (Cost.embed hr hr) le_rfl


end GI.LogSquared.Wide.Equations
end
