module

public import Isomorphism.LogSquared.Top.Leaf

@[expose] public section

/-!
# Discharging the top-only branch without a homogeneous oracle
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

theorem weaker (e : ℕ) : tablePower e ≤ requirement e :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos rowsPower))

def workRate (r : Tables.Rates) (e w b : ℕ) :=
  topWork r w b (vectorWork e r w b (cost e r w b))

def callRate (r : Tables.Rates) (w : ℕ) :=
  topCalls r w (topCalls r w (Hierarchy.exponent r w 0))

variable {l z h i₀ : ℕ} {X : Tariff.Auxiliary.{i}}
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))
    (hp : 0 < e) (D : Affine.Irreducible d k) (ha : Affine.Priced D a l)

def install (hs : Hierarchy.comparisonWork r e w i₀ b ≤ z)
    (hc : Hierarchy.comparisonCalls r e w ≤ h)
    (hx : Equations.exponent e a l (branches b n) ≤ z)
    (ht : workRate r e w b ≤ n) (hv : callRate r w ≤ h)
    (active : LocalCases y go hd k (Cost.workFee j n) (Cost.limit j h)) :
    Pending go main hd (Cost.workFee j z) (Cost.limit j h) :=
  VectorRoute.install main y A C hw hu fee r he hf ((weaker e).trans hr) go hd hp D ha
    hs hc hx ht hv active (leaf main y A C hw hu fee r he hf hr hd covers polar)


end GI.LogSquared.Wide.Top
end
