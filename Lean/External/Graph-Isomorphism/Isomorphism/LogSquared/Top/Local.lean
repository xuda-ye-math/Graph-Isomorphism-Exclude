module

public import Isomorphism.LogSquared.Top.Leaf
public import GIReduce.Bound.LogSquared.OrbitCell.Leaf

@[expose] public section

/-!
# Applying refined coordinates when the whole permutation degree is local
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

def localServe (hg : GammaHat d N.G) (hl : Fintype.card P ≤ Early.letters R) :
    Equations.Service (N := N) (N.available hg) R (Early.rules e w A C) w u (capacity j e)
      (Cost.workFee j (Hierarchy.exponent r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) :=
  fun x hx => OrbitCell.localMatch main (N.available hg) hl y (Early.ready R A C hw hu)
    (Hierarchy.atOrigin fee main he r hd hf) x (hx.trans (packet j hr))

def localLeaf : OrbitCell.Leaf y (Early.rules e w A C) w u
    (Cost.workFee j (cost e r w b)) (Cost.limit j (Hierarchy.exponent r w 0)) := by
  intro p n hp P fp dp N hg hb hn hl ho D
  let Q := prepare D covers main polar hg hb hn ho
  let U := localServe (N := N) main y A C hw hu fee r he hf hr hd hg hl
  exact VectorRoute.raise (provide hg Q U fee (fun x => charged hg hb hn x (Q x)))
    (add_cost fee hf _ _) le_rfl


end GI.LogSquared.Wide.Top
end
