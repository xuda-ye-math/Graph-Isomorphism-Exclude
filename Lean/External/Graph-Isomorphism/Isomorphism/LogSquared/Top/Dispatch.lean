module

public import Isomorphism.LogSquared.Top.Installed
public import Isomorphism.LogSquared.Top.RelativeRates
public import GIReduce.Bound.LogSquared.Principal.Install

@[expose] public section

/-!
# The ordinary node at fixed prices for both kinds of active requests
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

def inner (r : Rates) (e w b : ℕ) := max (workRate r e w b)
  (branches b (topWork r w b (localWork e r w b)))

def outer (r : Rates) (e w a b k f : ℕ) :=
  max b (max (Hierarchy.comparisonWork r e w a b)
    (max (overhead e k f b (inner r e w b)) (RelativeLeaf.totalWork e r w b)))

def countRate (r : Rates) (e w : ℕ) := max (Hierarchy.comparisonCalls r e w)
  (max (callRate r w) (max (topCalls r w (localCalls r w)) (RelativeLeaf.fullCalls e r w)))

def dispatch (a k : ℕ) (inc : (Wide.Active.packets R e hd).Inclusion X)
    (lin : (Wide.Principal.packets R e hd).Inclusion X) (hwid : ShortClass.degreePower+1 ≤ e) :
    Pending go main hd (Cost.workFee j (outer r e w a b k B.fee))
      (Cost.limit j (countRate r e w)) :=
  fromLinear (i₀ := a) (k := k) (n := inner r e w b)
    main y A C hw hu fee r he hf hr hd covers polar go (by omega) B
    ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) inc hwid
    (le_max_right _ _) (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (Wide.Principal.install main A C hw hu fee r he hf ((weaker e).trans hr) lin go)

end GI.LogSquared.Wide.Top
end
