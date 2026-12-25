module

public import GIReduce.Bound.LogSquared.OrbitCell.Costs
public import GIReduce.Bound.LogSquared.OrbitCell.Service

@[expose] public section

/-!
# Recovering the local vector solution after chief descent
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OrbitCell
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}


open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)


variable (hd : 5 ≤ d)
    (D : OrbitCell.Leaf y (Early.rules e w A C) w u (Cost.workFee j m) (Cost.limit j t))

def linear (hg : GammaHat d N.G) (hb : N.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)
    (hl : Fintype.card P ≤ Early.letters R) (ho : Chief.FromCover N n)
    (hs : N.action.Simple) (hp : 0 < N.dimension) :
    Linear N R (Early.rules e w A C) w u (Cost.workFee j (vectorWork e r w b m))
      (Cost.limit j (topCalls r w t)) := by
  let H := OrbitCell.tables (hd := hd) (N := N) main y A C hw hu fee r he hf hr hg hn hl
  let L := GI.Vector.Affine.Frame.Chief.descend N hs hp
  exact VectorRoute.raise (OrbitCell.procedure y D hg hb hn hl ho hs hp H fee)
    (OrbitCell.charge fee r hf hr hn hb L) (OrbitCell.requests r hr hn hb)


end GI.LogSquared.Wide.OrbitCell
end
