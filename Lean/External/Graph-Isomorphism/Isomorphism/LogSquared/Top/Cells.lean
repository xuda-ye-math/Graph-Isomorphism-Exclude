module

public import Isomorphism.LogSquared.Top.Ready
public import GIReduce.Bound.LogSquared.Active.Install

@[expose] public section

/-!
# The ordinary dispatch from two individual local solvers
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : requirement e ≤ w)
    (hd : 5 ≤ d) (covers : CoverFacts) (polar : PolarFacts)
open scoped GI.LogSquared.Positions.Mixed.Chart

universe i
open GI.Tasks
variable {z h i₀ : ℕ} {X : Tariff.Auxiliary.{i}}
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))
    (hp : 0 < e) (B : Cyclic.Block)

def fromCells (hs : Hierarchy.comparisonWork r e w i₀ b ≤ z)
    (hc : Hierarchy.comparisonCalls r e w ≤ h)
    (hx : overhead e k B.fee b n ≤ z)
    (ht : workRate r e w b ≤ n) (hv : callRate r w ≤ h)
    (inc : (Wide.Active.packets R e hd).Inclusion X)
    (hwid : ShortClass.degreePower+1 ≤ e)
    (hwork : branches b (topWork r w b m) ≤ n) (hcalls : topCalls r w t ≤ h)
    (lin : Wide.Active.Linear y go hd k (Cost.workFee j (topWork r w b m))
      (Cost.limit j (topCalls r w t)))
    (cells : Wide.Active.LocalCells y (Early.rules e w A C) hd w u k
      (Cost.workFee j m) (Cost.limit j t)) :
    Pending go main hd (Cost.workFee j z) (Cost.limit j h) :=
  ready main y A C hw hu fee r he hf hr hd covers polar go hp B hs hc hx ht hv
    (Wide.Active.install main A C hw hu fee r he hf ((weaker e).trans hr)
      inc hwid go hwork hcalls lin cells)


end GI.LogSquared.Wide.Top
end
